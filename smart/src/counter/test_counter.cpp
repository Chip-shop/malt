// Tests for the discovery of counters.
//
// What it finds is compared with a plain count of every pair, and with what the
// simulated hardware really holds. The registers it writes are proved right by
// EBMC against a queue's own counter.

#include "BoundedCounterDiscovery.h"

#include "Ebmc.h"
#include "SatAutomatonLearner.h"

#include <algorithm>
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <random>
#include <set>
#include <string>

#include <unistd.h>

namespace {

namespace fs = std::filesystem;
using namespace smart::counter;
using smart::automaton::InterfaceSignal;
using smart::automaton::LearnStatus;
using smart::automaton::Step;
using smart::automaton::SvaOptions;
using smart::automaton::TraceSet;
using smart::egraph::PoolOptions;
using smart::egraph::SvaPredicatePool;
using Trace = std::vector<Step>;
using Values = std::vector<std::uint64_t>;

int failures = 0;

void check(bool condition, const std::string& what) {
    std::cout << (condition ? "ok  " : "FAIL ") << what << "\n";
    if (!condition) ++failures;
}

// std::mt19937_64 is specified bit for bit, the distributions are not.
struct Random {
    std::mt19937_64 engine;
    explicit Random(std::uint64_t seed) : engine(seed) {}
    std::uint64_t below(std::uint64_t n) { return engine() % n; }
    bool percent(std::uint64_t p) { return below(100) < p; }
};

// --- hardware ------------------------------------------------------------------

struct Run {
    std::vector<std::string> names;
    std::vector<Trace> traces;
    Values held;  // what is really in it, in every cycle of all traces
};

// A queue that may lose a word, or be flushed.
Run queue(std::uint64_t depth, int traces, int cycles, std::uint64_t seed, std::uint64_t lossPerMille = 0,
          bool flushes = false) {
    Random random(seed);
    Run run{{"push", "full", "pop", "empty"}, {}, {}};
    if (flushes) run.names.push_back("flush");
    for (int i = 0; i < traces; ++i) {
        std::uint64_t held = 0;
        Trace trace;
        for (int t = 0; t < cycles; ++t) {
            const bool push = random.percent(50), pop = random.percent(50);
            const bool full = held == depth, empty = held == 0, flush = flushes && random.percent(3);
            trace.push_back({push, full, pop, empty});
            if (flushes) trace.back().push_back(flush);
            run.held.push_back(held);
            held += static_cast<std::uint64_t>(push && !full && random.below(1000) >= lossPerMille);
            held -= static_cast<std::uint64_t>(pop && !empty);
            if (flush) held = 0;
        }
        run.traces.push_back(std::move(trace));
    }
    return run;
}

// Requests and responses, each with valid and ready, and at most `most` between.
Run inflight(std::uint64_t most, int cycles, std::uint64_t seed) {
    Random random(seed);
    Run run{{"req_v", "req_r", "rsp_v", "rsp_r"}, {{}}, {}};
    std::uint64_t held = 0;
    for (int t = 0; t < cycles; ++t) {
        const bool reqValid = random.percent(60), reqReady = held < most && random.percent(70);
        const bool rspValid = held > 0 && random.percent(60), rspReady = random.percent(70);
        run.traces[0].push_back({reqValid, reqReady, rspValid, rspReady});
        run.held.push_back(held);
        held += static_cast<std::uint64_t>(reqValid && reqReady) - static_cast<std::uint64_t>(rspValid && rspReady);
    }
    return run;
}

// The run with more signals that have nothing to do with it, in a random order.
Run amongNoise(const Run& run, std::size_t noise, std::uint64_t seed) {
    Random random(seed);
    std::vector<std::size_t> from(run.names.size() + noise);
    for (std::size_t i = 0; i < from.size(); ++i) from[i] = i;
    for (std::size_t i = from.size(); i > 1; --i) std::swap(from[i - 1], from[random.below(i)]);
    Run result{{}, {}, run.held};
    std::vector<std::uint64_t> percent;
    for (std::size_t i = 0; i < from.size(); ++i) {
        result.names.push_back("n" + std::to_string(i));
        percent.push_back(10 + random.below(81));
    }
    for (const auto& trace : run.traces) {
        Trace mixed;
        for (const auto& step : trace) {
            mixed.emplace_back();
            for (std::size_t i = 0; i < from.size(); ++i)
                mixed.back().push_back(from[i] < step.size() ? step[from[i]] : random.percent(percent[i]));
        }
        result.traces.push_back(std::move(mixed));
    }
    return result;
}

// --- discovery -----------------------------------------------------------------

TraceSet traceSet(const Run& run, const std::vector<Trace>& negative = {}) {
    std::vector<InterfaceSignal> signals;
    for (const auto& name : run.names) signals.push_back({name});
    TraceSet traces(signals);
    for (const auto& trace : run.traces) traces.add(true, trace);
    for (const auto& trace : negative) traces.add(false, trace);
    return traces;
}

// Only 1-bit signals, and no word or previous cycle: the size is that of junctions.
std::vector<Event> eventsOf(const TraceSet& traces, int size = 4) {
    PoolOptions options;
    options.junctionSize = size;
    options.previous = false;
    return events(SvaPredicatePool(traces.signals(), options), traces);
}

std::string text(const Counter& counter) {
    return "#(" + counter.up.text + ") - #(" + counter.down.text + ")" +
           (counter.clear.text.empty() ? "" : " since " + counter.clear.text) + " <= " +
           std::to_string(counter.bound);
}

// The one counter that is found, or what is wrong.
std::string only(const Discovery& discovery) {
    std::string all;
    for (const auto& counter : discovery.counters) all += (all.empty() ? "" : "; ") + text(counter);
    return all.empty() ? "none" : all;
}

void testQueue() {
    for (const std::uint64_t depth : {1, 4, 8, 16}) {
        const auto run = queue(depth, 4, 2000, depth);
        const auto traces = traceSet(run);
        const auto found = discover(traces, eventsOf(traces));
        check(found.counters.size() == 1 && found.counters[0].bound == depth &&
                  values(found.counters[0], traces) == run.held,
              "a queue of " + std::to_string(depth) + " words: " + only(found));
    }
    const auto run = queue(4, 4, 2000, 5, 0, true);
    const auto traces = traceSet(run);
    const auto offered = eventsOf(traces);
    CounterOptions options;
    const auto without = discover(traces, offered, options);
    for (const auto& event : offered)
        if (event.cost == 1) options.clears.push_back(event);
    const auto found = discover(traces, offered, options);
    check(without.counters.empty() && found.counters.size() == 1 && found.counters[0].clear.text == "flush" &&
              found.counters[0].bound == 4 && values(found.counters[0], traces) == run.held,
          "a queue that is flushed: " + only(found) + "; without clears: " + only(without));
}

void testInflight() {
    const auto run = inflight(6, 5000, 1);
    const auto found = discover(traceSet(run), eventsOf(traceSet(run)));
    check(found.counters.size() == 1 && found.counters[0].bound == 6 &&
              values(found.counters[0], traceSet(run)) == run.held,
          "requests in flight: " + only(found));
    // Other names, in another order: the same counter.
    bool same = true;
    std::string last;
    for (std::uint64_t seed = 0; seed < 10; ++seed) {
        auto renamed = amongNoise(run, 2, seed);
        for (std::size_t i = 0; i < renamed.names.size(); ++i) renamed.names[i] = std::string(1, static_cast<char>('a' + i));
        const auto traces = traceSet(renamed);
        const auto other = discover(traces, eventsOf(traces));
        last = only(other);
        same = same && other.counters.size() == 1 && other.counters[0].bound == 6 &&
               values(other.counters[0], traces) == run.held;
    }
    check(same, "ten times with the names a to f and two unrelated signals, last: " + last);
}

void testCredits() {
    constexpr std::uint64_t kCredits = 5;
    Random random(2);
    Run run{{"send", "credit_left", "give"}, {{}}, {}};
    std::uint64_t credits = kCredits;
    for (int t = 0; t < 5000; ++t) {
        const bool left = credits > 0, send = left && random.percent(60);
        const bool give = credits < kCredits && random.percent(50);
        run.traces[0].push_back({send, left, give});
        run.held.push_back(kCredits - credits);
        credits += static_cast<std::uint64_t>(give) - static_cast<std::uint64_t>(send);
    }
    const auto traces = traceSet(run);
    const auto found = discover(traces, eventsOf(traces));
    check(found.counters.size() == 1 && found.counters[0].bound == kCredits &&
              values(found.counters[0], traces) == run.held,
          "credits in use: " + only(found));
}

// Two queues in a row that share four credits: a counter for each, and one fact
// about both.
void testSharedRoom() {
    Random random(4);
    Run run{{"in", "move", "out"}, {{}}, {}};
    std::uint64_t first = 0, second = 0;
    for (int t = 0; t < 5000; ++t) {
        const bool in = first + second < 4 && random.percent(60), move = first > 0 && random.percent(50);
        const bool out = second > 0 && random.percent(50);
        run.traces[0].push_back({in, move, out});
        first += static_cast<std::uint64_t>(in) - static_cast<std::uint64_t>(move);
        second += static_cast<std::uint64_t>(move) - static_cast<std::uint64_t>(out);
    }
    const auto found = discover(traceSet(run), eventsOf(traceSet(run)));
    const auto facts = properties(found);
    check(found.counters.size() == 2 && found.sums.size() == 1 && found.sums[0].bound == 4 &&
              facts.back() == "{1'd0, ag_cnt0} + {1'd0, ag_cnt1} <= 4'd4" &&
              std::count(facts.begin(), facts.end(), "(ag_cnt0 == 3'd0) |-> !move") == 1,
          "two queues that share credits: " + only(found) + "; " + facts.back());
}

// Many signals: the queue is found, nothing else is, and soon.
void testNoise() {
    for (const std::size_t noise : {16, 32}) {
        const auto run = amongNoise(queue(4, 1, 4096, 3), noise, noise);
        const auto traces = traceSet(run);
        const auto begin = std::chrono::steady_clock::now();
        const auto offered = eventsOf(traces);
        const auto middle = std::chrono::steady_clock::now();
        double best = 1e9;  // of a few, as other work on the machine only adds to it
        Discovery found;
        for (int i = 0; i < 5; ++i) {
            const auto start = std::chrono::steady_clock::now();
            found = discover(traces, offered);
            best = std::min(best, std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - start).count());
        }
        const bool right = found.counters.size() == 1 && found.counters[0].bound == 4 &&
                           values(found.counters[0], traces) == run.held;
        const double wrong = static_cast<double>(found.surprising) / static_cast<double>(found.pairs);
        std::printf("     %zu events, %llu pairs, %llu compared, %llu conserved, %llu surprising; "
                    "events %.1f ms, discovery %.1f ms\n",
                    offered.size(), static_cast<unsigned long long>(found.pairs),
                    static_cast<unsigned long long>(found.compared), static_cast<unsigned long long>(found.conserved),
                    static_cast<unsigned long long>(found.surprising),
                    std::chrono::duration<double, std::milli>(middle - begin).count(), best);
        check(right && wrong < 1e-3, "a queue among " + std::to_string(noise) + " other signals: " + only(found));
#if defined(NDEBUG) && !defined(__SANITIZE_ADDRESS__)
        check(best < 100, "in less than 100 ms");
#endif
    }
}

void testNothing() {
    for (const std::uint64_t loss : {20, 100}) {
        const auto traces = traceSet(queue(4, 1, 20000, 7, loss));
        const auto found = discover(traces, eventsOf(traces));
        check(found.counters.empty(), "a queue that loses " + std::to_string(loss) + " of 1000 words: " + only(found));
    }
    const auto traces = traceSet(amongNoise({{}, {Trace(3000)}, {}}, 12, 8));
    const auto found = discover(traces, eventsOf(traces));
    check(found.counters.empty(), "twelve unrelated signals: " + only(found));
}

// Every pair counted plainly, with nothing left to chance.
void testAgainstPlainCount() {
    Random random(9);
    bool same = true;
    std::uint64_t all = 0;
    for (int round = 0; round < 60; ++round) {
        Run run{{"a", "b", "c"}, {}, {}};
        for (std::uint64_t i = 0, n = 1 + random.below(3); i < n; ++i) {
            run.traces.emplace_back();
            for (std::uint64_t t = 0, length = 1 + random.below(90); t < length; ++t)
                run.traces.back().push_back({random.below(2), random.below(2), random.below(2)});
        }
        const auto traces = traceSet(run, {{{1, 0, 1}, {0, 1, 1}}});
        const auto offered = eventsOf(traces);
        const auto happens = [](const Event& event, std::size_t t) { return (event.cycles[t / 64] >> (t % 64) & 1) != 0; };
        CounterOptions options;
        options.confidence = -1000;
        options.maxBound = 1 + random.below(12);
        if (round % 2 == 1) options.clears = {offered[random.below(offered.size())]};
        std::vector<const Event*> clears = {nullptr};
        for (const auto& clear : options.clears) clears.push_back(&clear);
        std::uint64_t conserved = 0;
        std::set<Values> sequences;  // over the positive traces
        for (const auto* clear : clears) {
            const auto varies = [&](std::size_t e) {
                std::set<bool> seen;
                for (std::size_t t = 0; t < traces.stepCount(); ++t)
                    if (traces.isPositive(t) && (clear == nullptr || !happens(*clear, t)))
                        seen.insert(happens(offered[e], t));
                return seen.size() == 2;
            };
            for (std::size_t p = 0; p < offered.size(); ++p) {
                for (std::size_t q = 0; q < offered.size(); ++q) {
                    if (p / 2 == q / 2 || !varies(p) || !varies(q)) continue;
                    Values sequence;
                    bool within = true, moves = false;
                    for (const auto& trace : traces.traces()) {
                        std::int64_t value = 0;
                        for (std::size_t t = trace.begin; trace.positive && t < trace.end; ++t) {
                            sequence.push_back(static_cast<std::uint64_t>(value));
                            if (clear != nullptr && happens(*clear, t)) value = 0;
                            else value += happens(offered[p], t) - happens(offered[q], t);
                            within = within && value >= 0 && value <= static_cast<std::int64_t>(options.maxBound);
                            moves = moves || value != 0;
                        }
                    }
                    if (!within || !moves) continue;
                    ++conserved;
                    sequences.insert(sequence);
                }
            }
        }
        const auto found = discover(traces, offered, options);
        same = same && 2 * found.conserved == conserved;  // each with its dual
        for (const auto& counter : found.counters) {
            auto sequence = values(counter, traces);
            sequence.resize(sequence.size() - 2);
            same = same && sequences.count(sequence) != 0;
        }
        all += found.conserved;
    }
    check(same && all > 100, "60 random trace sets: the " + std::to_string(all) + " conserved pairs are those of a plain count");
}

// From traces that must be rejected to an automaton that rejects them.
void testLearning() {
    const auto run = inflight(4, 3000, 11);
    Trace early = {{1, 1, 0, 1}, {0, 0, 1, 1}, {0, 0, 1, 1}};  // a response too many
    Trace late(6, Step{1, 1, 0, 1});                           // a request too many
    const auto traces = traceSet(run, {early, late});
    const auto found = discover(traces, eventsOf(traces));
    const bool one = found.counters.size() == 1 && found.counters[0].rejected == 2;
    const auto more = withCounters(traces, found.counters);
    smart::automaton::SatAutomatonLearner learner(more.signals());
    for (const auto& trace : more.traces()) {
        if (trace.positive) learner.addPositiveTrace(more.steps(trace));
        else learner.addNegativeTrace(more.steps(trace));
    }
    const auto learned = learner.learn();
    std::string all;
    if (learned.status == LearnStatus::Separated)
        for (const auto& property : toSva(more.signals(), learned.automaton).properties) all += "  " + property;
    check(one && learned.status == LearnStatus::Separated && learned.automaton.states == 1 &&
              all.find("ag_cnt0") != std::string::npos,
          "one state is enough with " + only(found) + ":" + all);
}

// The register is the queue's own counter, for good, and the properties hold as
// far as it takes to fill and empty the queue.
void testWithEbmc() {
    constexpr std::uint64_t kDepth = 5;
    const auto run = queue(kDepth, 4, 2000, 13, 0, true);
    const auto traces = traceSet(run);
    const auto offered = eventsOf(traces);
    CounterOptions options;
    for (const auto& event : offered)
        if (event.cost == 1) options.clears.push_back(event);
    auto found = discover(traces, offered, options);
    if (found.counters.size() != 1) return check(false, "a counter for EBMC: " + only(found));
    const SvaOptions sva{"clk", "rst"};
    auto statements = properties(found, sva);
    statements.push_back("disable iff (rst) ag_cnt0 == held");
    auto wrong = found;
    --wrong.counters[0].bound;
    statements.push_back(properties(wrong, sva)[0]);
    std::string design =
        "module top(input clk, rst, push, pop, flush);\n"
        "  reg [2:0] held = 0;\n  wire full = held == 5, empty = held == 0;\n"
        "  always @(posedge clk) if (rst || flush) held <= 0;\n"
        "    else held <= held + {2'd0, push && !full} - {2'd0, pop && !empty};\n" +
        registers(found.counters, sva);
    for (std::size_t i = 0; i < statements.size(); ++i)
        design += "  p" + std::to_string(i) + ": assert property (@(posedge clk) " + statements[i] + ");\n";
    const auto directory = fs::temp_directory_path() / ("smart-counter-" + std::to_string(static_cast<long>(::getpid())));
    fs::create_directories(directory);
    const auto path = (directory / "queue.sv").string();
    std::ofstream(path) << design << "endmodule\n";
    bool right = true;
    for (std::size_t i = 0; i < statements.size(); ++i) {
        smart::helper::EbmcOptions ebmc;
        ebmc.ebmc = smart::helper::ebmcExecutable();
        ebmc.topModule = "top";
        ebmc.timeoutSeconds = 60;
        ebmc.unbounded = i == 3;
        ebmc.bound = 2 * static_cast<int>(kDepth) + 2;
        ebmc.scratchDir = directory.string();
        const auto result = smart::helper::checkProperty(path, ebmc, "p" + std::to_string(i));
        const auto expected = i + 1 == statements.size() ? smart::helper::EbmcStatus::Refuted
                                                         : smart::helper::EbmcStatus::Verified;
        const bool ok = result.status == expected;
        std::cout << "     " << (ok ? "" : "NOT AS EXPECTED: ") << smart::helper::statusName(result.status) << "  "
                  << statements[i] << (ok ? "" : "\n" + result.detail) << "\n";
        right = right && ok;
    }
    check(right, "EBMC agrees with the registers and the properties");
    if (right) fs::remove_all(directory);
}

}  // namespace

// Usage: test_counter [test name...]; without a name, all of them.
int main(int argc, char** argv) {
    const std::set<std::string> chosen(argv + 1, argv + argc);
    const std::vector<std::pair<std::string, std::function<void()>>> tests = {
        {"queue", testQueue},
        {"inflight", testInflight},
        {"credits", testCredits},
        {"shared_room", testSharedRoom},
        {"noise", testNoise},
        {"nothing", testNothing},
        {"plain_count", testAgainstPlainCount},
        {"learning", testLearning},
        {"ebmc", testWithEbmc},
    };
    std::size_t ran = 0;
    for (const auto& [name, test] : tests) {
        if (!chosen.empty() && chosen.count(name) == 0) continue;
        test();
        ++ran;
    }
    check(ran > 0 && (chosen.empty() || ran == chosen.size()), "every test asked for exists");
    std::cout << (failures == 0 ? "all counter tests passed" : std::to_string(failures) + " counter test(s) failed") << "\n";
    return failures == 0 ? 0 : 1;
}
