// Tests for the separating-automaton learner, and with --bench its timing
// against MALT's cvc5 SyGuS on the same separation problems.
//
// The protocols below exist only here, as reference models that label traces.
// The learner sees signal names, widths and values.

#include "AutomatonToSva.h"
#include "SatAutomatonLearner.h"
#include "VcdTraceReader.h"

#include "Ebmc.h"
#include "SyGuSGenerater.h"
#include "VCDValue.hpp"

#include <algorithm>
#include <bitset>
#include <chrono>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <future>
#include <iomanip>
#include <iostream>
#include <map>
#include <memory>
#include <random>
#include <set>
#include <sstream>
#include <string>

#include <sys/wait.h>
#include <unistd.h>

namespace {

namespace fs = std::filesystem;
using namespace smart::automaton;
using Trace = std::vector<Step>;
using Signals = std::vector<InterfaceSignal>;
using Strings = std::vector<std::string>;

int failures = 0;

void check(bool condition, const std::string& what) {
    std::cout << (condition ? "ok  " : "FAIL ") << what << "\n";
    if (!condition) ++failures;
}

std::string joined(const Strings& lines) {
    std::string text;
    for (const auto& line : lines) text += (text.empty() ? "" : "; ") + line;
    return text;
}

// std::mt19937_64 is specified bit for bit, the distributions are not.
struct Random {
    std::mt19937_64 engine;
    explicit Random(std::uint64_t seed) : engine(seed) {}
    std::uint64_t below(std::uint64_t n) { return engine() % n; }
    bool chance(int percent) { return below(100) < static_cast<std::uint64_t>(percent); }
};

struct Problem {
    std::string name;
    Signals signals;
    std::vector<Trace> positives, negatives;
};

LearnResult learn(const Problem& problem, LearnerOptions options = {}) {
    SatAutomatonLearner learner(problem.signals, options);
    for (const auto& trace : problem.positives) learner.addPositiveTrace(trace);
    for (const auto& trace : problem.negatives) learner.addNegativeTrace(trace);
    return learner.learn();
}

bool rejects(const Signals& signals, const SafetyAutomaton& automaton, const Trace& trace) {
    return automaton.firstViolation(TraceSet(signals), trace).has_value();
}

SafetyAutomaton invariant(Guard rejects) {
    SafetyAutomaton automaton;
    automaton.always = std::move(rejects);
    automaton.violations.resize(1);
    automaton.edges.assign(1, std::vector<Guard>(1));
    return automaton;
}

// --- reference models -------------------------------------------------------

Problem mutex() {
    Problem p{"mutex", {{"req0"}, {"req1"}, {"gnt0"}, {"gnt1"}}, {}, {}};
    Random random(1);
    for (int i = 0; i < 24; ++i) {
        Trace trace;
        for (int t = 0; t < 12; ++t) {
            const std::uint64_t r0 = random.below(2), r1 = random.below(2), turn = random.below(2);
            const std::uint64_t g0 = r0 && (!r1 || turn), g1 = r1 && !g0;
            trace.push_back({r0, r1, g0, g1});
        }
        if (i % 3 != 0) {
            p.positives.push_back(trace);
        } else {
            trace[random.below(12)] = {1, 1, 1, 1};
            p.negatives.push_back(trace);
        }
    }
    return p;
}

// A producer that holds a stalled beat; negative traces drop it or change it,
// and end there, as a model checker's counterexample does.
Problem handshake(int dataBits, int count = 60) {
    Problem p{"handshake, " + std::to_string(dataBits) + "-bit data",
              {{"valid"}, {"ready"}, {"data", dataBits}}, {}, {}};
    Random random(2);
    const auto word = [&] { return random.engine() >> (64 - dataBits); };
    for (int i = 0; i < count; ++i) {
        Trace trace;
        const int fault = i % 3;  // 0: none, 1: valid drops, 2: data changes
        bool injected = false;
        for (int t = 0; t < 20; ++t) {
            Step step{random.below(2), random.below(2), word()};
            if (!trace.empty() && trace.back()[0] && !trace.back()[1]) {
                step[0] = 1;
                step[2] = trace.back()[2];
                if (fault != 0 && !injected && t > 5) {
                    injected = true;
                    if (fault == 1) step[0] = 0;
                    while (fault == 2 && step[2] == trace.back()[2]) step[2] = word();
                }
            }
            trace.push_back(step);
            if (injected) break;
        }
        if (fault == 0) p.positives.push_back(trace);
        else if (injected) p.negatives.push_back(trace);
    }
    return p;
}

// Only the handshake's control bits, which SyGuS can express too.
Problem handshakeControl() {
    const auto full = handshake(4);
    Problem p{"handshake, control only", {{"valid"}, {"ready"}}, {}, {}};
    const auto project = [](Trace trace) {
        for (auto& step : trace) step.pop_back();
        return trace;
    };
    for (const auto& trace : full.positives) p.positives.push_back(project(trace));
    for (const auto& trace : full.negatives)
        if (!trace.back()[0]) p.negatives.push_back(project(trace));
    return p;
}

Problem addressBelowLimit() {
    Problem p{"valid -> addr < limit", {{"valid"}, {"addr", 8}, {"limit", 8}}, {}, {}};
    Random random(3);
    for (int i = 0; i < 40; ++i) {
        Trace trace;
        for (int t = 0; t < 10; ++t) {
            Step step{random.below(2), random.below(256), random.below(256)};
            if (step[0] && step[1] >= step[2])
                step = {1, step[2], step[1] == step[2] ? step[1] + 1 : step[1]};
            trace.push_back(step);
        }
        if (i % 2 != 0) {
            const std::uint64_t limit = random.below(200);
            trace[random.below(10)] = {1, limit + random.below(3) * 20, limit};
        }
        (i % 2 == 0 ? p.positives : p.negatives).push_back(trace);
    }
    return p;
}

Problem addressBound() {
    Problem p{"valid -> addr <= 99", {{"valid"}, {"addr", 8}}, {}, {}};
    Random random(4);
    for (int i = 0; i < 40; ++i) {
        Trace trace;
        for (int t = 0; t < 10; ++t) {
            const std::uint64_t valid = random.below(2);
            trace.push_back({valid, valid ? random.below(100) : random.below(256)});
        }
        if (i == 0) trace[3] = {1, 99};
        if (i % 2 != 0) trace[random.below(10)] = {1, i == 1 ? 100 : 100 + random.below(156)};
        (i % 2 == 0 ? p.positives : p.negatives).push_back(trace);
    }
    return p;
}

Problem sumBound() {
    Problem p{"used + reserved <= 40", {{"used", 6}, {"reserved", 6}}, {}, {}};
    Random random(5);
    for (int i = 0; i < 60; ++i) {
        Trace trace;
        for (int t = 0; t < 10; ++t) {
            const std::uint64_t used = random.below(41);
            trace.push_back({used, random.below(41 - used)});
        }
        if (i == 0) trace[5] = {17, 23};
        if (i % 2 != 0) {
            const std::uint64_t used = random.below(41);
            trace[random.below(10)] = {used, 41 - used + (i == 1 ? 0 : random.below(20))};
        }
        (i % 2 == 0 ? p.positives : p.negatives).push_back(trace);
    }
    return p;
}

// Models over single bits, as a function from a state and a cycle to the next
// state, or -1 to reject. They label every word, so nothing is left to chance.
struct BitModel {
    std::string name;
    Signals signals;
    std::function<int(int, const Step&)> next;
    bool accepts(const Trace& trace) const {
        int state = 0;
        for (const auto& step : trace)
            if ((state = next(state, step)) < 0) return false;
        return true;
    }
};

// `ack` answers a request two cycles later; it is free in the other cycles.
BitModel twoCycleLatency() {
    return {"ack 2 cycles after req", {{"req"}, {"ack"}}, [](int state, const Step& s) {
                if (state == 0) return s[0] ? 1 : 0;
                return state == 1 ? 2 : (s[1] ? 0 : -1);
            }};
}

// Events in the order req, ack, release, with idle cycles anywhere.
BitModel reqAckRelease() {
    return {"req, ack, release", {{"req"}, {"ack"}, {"rel"}}, [](int state, const Step& s) {
                const auto events = s[0] + s[1] + s[2];
                if (events == 0) return state;
                return events == 1 && s[state] ? (state + 1) % 3 : -1;
            }};
}

void forEachWord(const Signals& signals, int length, const std::function<bool(const Trace&)>& visit) {
    const int bits = static_cast<int>(signals.size());
    for (std::uint64_t word = 0; word >> (bits * length) == 0; ++word) {
        Trace trace(length, Step(bits));
        for (int i = 0; i < bits * length; ++i) trace[i / bits][i % bits] = word >> i & 1;
        if (!visit(trace)) return;
    }
}

Problem allWords(const BitModel& model, int length) {
    Problem p{model.name, model.signals, {}, {}};
    forEachWord(model.signals, length, [&](const Trace& trace) {
        (model.accepts(trace) ? p.positives : p.negatives).push_back(trace);
        return true;
    });
    return p;
}

// A shortest word on which the automaton and the model disagree, or empty.
Trace disagreement(const BitModel& model, const SafetyAutomaton& automaton, int maxLength) {
    const TraceSet layout(model.signals);
    Trace found;
    for (int length = 1; length <= maxLength && found.empty(); ++length)
        forEachWord(model.signals, length, [&](const Trace& trace) {
            if (automaton.firstViolation(layout, trace).has_value() == model.accepts(trace))
                found = trace;
            return found.empty();
        });
    return found;
}

// Whether each pair of consecutive cycles in a negative trace, and each cycle,
// also occurs in a positive one. Then no property of two consecutive cycles
// holds on the positive traces and fails on a negative one.
bool negativesLookFineTwoCyclesAtATime(const Problem& p) {
    std::set<std::pair<Step, Step>> seen;
    const auto window = [](const Trace& trace, std::size_t t) {
        return std::make_pair(t == 0 ? Step{} : trace[t - 1], trace[t]);
    };
    for (const auto& trace : p.positives)
        for (std::size_t t = 0; t < trace.size(); ++t) seen.insert(window(trace, t));
    return std::any_of(p.negatives.begin(), p.negatives.end(), [&](const Trace& trace) {
        for (std::size_t t = 0; t < trace.size(); ++t)
            if (seen.count(window(trace, t)) == 0) return false;
        return true;
    });
}

// --- tests ------------------------------------------------------------------

void expect(const Problem& problem, int states, const Strings& properties) {
    const auto result = learn(problem);
    const auto sva = toSva(problem.signals, result.automaton);
    check(result.status == LearnStatus::Separated && result.automaton.states == states,
          problem.name + ": separated by " + std::to_string(states) + " state(s)");
    check(sva.properties == properties && sva.monitor.empty(),
          problem.name + ": " + joined(sva.properties));
}

void testStateless() {
    expect(mutex(), 1, {"!(gnt0 && gnt1)"});
    expect(addressBelowLimit(), 1, {"(valid) |-> (addr < limit)"});
    expect(addressBound(), 1, {"(valid) |-> (addr <= 8'd99)"});
    // More invariants than `always` has cubes for: the state's own guard helps.
    Problem three{"a, b and c stay low", {{"a"}, {"b"}, {"c"}}, {}, {}};
    for (std::uint64_t word = 0; word < 8; ++word)
        (word == 0 ? three.positives : three.negatives).push_back({{word & 1, word >> 1 & 1, word >> 2}});
    const auto result = learn(three);
    check(result.status == LearnStatus::Separated && result.automaton.states == 1 &&
              result.automaton.always.size() == 2 &&
              result.automaton.violations[0].size() == 1 && result.cost == 6,
          three.name + ": " + joined(toSva(three.signals, result.automaton).properties));
    // A second cycle in every negative trace must not tempt it to count cycles.
    for (auto& trace : three.negatives) trace.insert(trace.begin(), {0, 0, 0});
    LearnerOptions one;
    one.maxStates = 1;
    for (const auto& options : {LearnerOptions(), one}) {
        const auto later = learn(three, options);
        check(later.status == LearnStatus::Separated && later.automaton.states == 1 &&
                  later.cost == 6 && !rejects(three.signals, later.automaton, {{0, 0, 0}, {0, 0, 0}}),
              three.name + ", bad in the second cycle, up to " +
                  std::to_string(options.maxStates) + " state(s): " +
                  joined(toSva(three.signals, later.automaton).properties));
    }
    expect(sumBound(), 1, {"{1'd0, used} + {1'd0, reserved} <= 7'd40"});
}

void testHandshake() {
    expect(handshakeControl(), 2, {"(valid && !ready) |=> (valid)"});
    const auto problem = handshake(4);
    std::set<std::pair<std::uint64_t, std::uint64_t>> reached;
    for (const auto& trace : problem.positives)
        for (const auto& step : trace) reached.insert({step[0], step[1]});
    check(reached.size() == 4, "handshake: all four valid/ready states are reachable");
    expect(problem, 2,
           {"(valid && !ready) |=> (valid)", "(valid && !ready) |=> ($stable(data))"});

    LearnerOptions options;
    options.predicates.stableBits = true;
    const auto result = learn(problem, options);
    check(result.status == LearnStatus::Separated && result.automaton.states <= 2,
          "handshake: stable predicates on single bits are accepted too");
}

void testThreeStates() {
    for (const auto& model : {twoCycleLatency(), reqAckRelease()}) {
        const auto problem = allWords(model, model.signals.size() == 2 ? 5 : 4);
        check(negativesLookFineTwoCyclesAtATime(problem),
              model.name + ": some negative trace looks fine two cycles at a time");
        LearnerOptions two;
        two.maxStates = 2;
        two.cubesPerGuard = 4;
        check(learn(problem, two).status == LearnStatus::BoundExceeded,
              model.name + ": refuted for one and two states, with twice the cubes");
        const auto result = learn(problem);
        check(result.status == LearnStatus::Separated && result.automaton.states == 3,
              model.name + ": separated by three states");
        check(disagreement(model, result.automaton, model.signals.size() == 2 ? 8 : 6).empty(),
              model.name + ": the automaton is the protocol, also on longer words");
        std::cout << toModuleItems(toSva(model.signals, result.automaton));
    }
}

void testCegis() {
    for (const auto& model : {twoCycleLatency(), reqAckRelease()}) {
        SatAutomatonLearner learner(model.signals);
        Problem seen{model.name, model.signals, {}, {}};
        LearnResult result;
        int rounds = 0;
        bool sameAsFresh = true;
        for (Trace next = {Step(model.signals.size(), 0)}; !next.empty() && rounds < 200;
             ++rounds) {
            const bool positive = model.accepts(next);
            (positive ? seen.positives : seen.negatives).push_back(next);
            if (positive) learner.addPositiveTrace(next);
            else learner.addNegativeTrace(next);
            result = learner.learn();
            const auto fresh = learn(seen);
            sameAsFresh = sameAsFresh && result.status == LearnStatus::Separated &&
                          fresh.automaton.states == result.automaton.states &&
                          fresh.cost == result.cost;
            next = disagreement(model, result.automaton, 7);
        }
        check(rounds < 200 && result.automaton.states == 3,
              "CEGIS, " + model.name + ": converges to three states after " +
                  std::to_string(rounds) + " traces");
        check(sameAsFresh,
              "CEGIS, " + model.name + ": the live solver is as good as a new one every round");
    }
}

// Every counterexample brings values never seen before, and so predicates the
// live solver has to take in.
void testCegisWithNewValues() {
    const Signals signals{{"valid"}, {"addr", 8}};
    SatAutomatonLearner learner(signals);
    Problem seen{"", signals, {}, {}};
    LearnResult result;
    int rounds = 0, firstPredicates = 0;
    bool sameAsFresh = true;
    Trace next{{0, 200}, {1, 7}};
    for (; !next.empty() && rounds < 300; ++rounds) {
        const bool positive = std::none_of(next.begin(), next.end(),
                                           [](const Step& s) { return s[0] && s[1] > 99; });
        (positive ? seen.positives : seen.negatives).push_back(next);
        if (positive) learner.addPositiveTrace(next);
        else learner.addNegativeTrace(next);
        result = learner.learn();
        const auto fresh = learn(seen);
        sameAsFresh = sameAsFresh && fresh.automaton.states == result.automaton.states &&
                      fresh.cost == result.cost;
        if (rounds == 2) firstPredicates = result.predicates;
        next.clear();
        // The oracle's choice of counterexample is arbitrary: walk by 37.
        for (std::uint64_t i = 0; i < 512 && next.empty(); ++i) {
            const Step step{i / 256, i * 37 % 256};
            const bool legal = !(step[0] && step[1] > 99);
            if (rejects(signals, result.automaton, {step}) == legal) next = {step};
        }
    }
    check(joined(toSva(signals, result.automaton).properties) == "(valid) |-> (addr <= 8'd99)",
          "CEGIS with new values: finds the exact bound after " + std::to_string(rounds) +
              " traces");
    check(result.predicates > firstPredicates && sameAsFresh,
          "CEGIS with new values: predicates join the live solver, and none is lost");
}

// Exactness against brute force: all automata of up to two states with one
// cube per guard, `always` and each state's own, over two bits, on random
// labellings.
void testMinimalityByBruteForce() {
    const Signals signals{{"a"}, {"b"}};
    // A guard matters by the letters 2a+b it holds on: keep a cheapest one for
    // each such set. The atoms are those the learner has: a, b and a == b.
    const TraceSet layout(signals);
    const std::vector<Atom> atoms{{Atom::Kind::True, 0, -1, {}},
                                  {Atom::Kind::True, 1, -1, {}},
                                  {Atom::Kind::Equal, 0, 1, {}}};
    std::map<int, int> cheapest{{0, 0}};  // letters, cost
    for (int code = 0; code < 27; ++code) {
        Cube cube;
        for (int i = 0, rest = code; i < 3; ++i, rest /= 3)
            if (rest % 3 != 0) cube.push_back({atoms[i], rest % 3 == 1});
        int letters = 0;
        for (std::uint64_t letter = 0; letter < 4; ++letter)
            letters |= holds({cube}, layout, {letter >> 1, letter & 1}, nullptr) << letter;
        const int cost = 1 + static_cast<int>(cube.size());
        const auto entry = cheapest.emplace(letters, cost).first;
        entry->second = std::min(entry->second, cost);
    }
    const std::vector<std::pair<int, int>> guards(cheapest.begin(), cheapest.end());

    LearnerOptions options;
    options.maxStates = 2;
    options.cubesPerGuard = 1;
    Random random(6);
    int agreed = 0, separated = 0, twoStates = 0;
    const int rounds = 60;
    for (int round = 0; round < rounds; ++round) {
        Problem p{"", signals, {}, {}};
        std::vector<std::pair<bool, std::vector<int>>> words;
        for (int i = 0; i < 5; ++i) {
            const bool positive = i < 3;
            std::vector<int> word;
            Trace trace;
            for (int t = 0; t < 4; ++t) {
                word.push_back(static_cast<int>(random.below(4)));
                trace.push_back({static_cast<std::uint64_t>(word[t] >> 1),
                                 static_cast<std::uint64_t>(word[t] & 1)});
            }
            words.push_back({positive, word});
            (positive ? p.positives : p.negatives).push_back(trace);
        }
        std::pair<int, int> best{3, 0};  // states, cost
        const auto attempt = [&](int states, int always, const int* v, const int* e) {
            const int total = guards[always].second + guards[v[0]].second + guards[v[1]].second +
                              guards[e[0]].second + guards[e[1]].second;
            if (std::make_pair(states, total) >= best) return;
            for (const auto& [positive, word] : words) {
                int state = 0;
                bool dead = false;
                for (const int letter : word) {
                    if ((guards[always].first | guards[v[state]].first) >> letter & 1) { dead = true; break; }
                    if (guards[e[state]].first >> letter & 1) state = 1 - state;
                }
                if (dead == positive) return;
            }
            best = {states, total};
        };
        const int n = static_cast<int>(guards.size());
        for (int code = 0; code < n * n; ++code) {
            const int v[2] = {code / n, 0}, none[2] = {0, 0};
            attempt(1, code % n, v, none);
        }
        for (int code = 0; best.first > 1 && code < n * n * n * n * n; ++code) {
            const int v[2] = {code / n % n, code / (n * n) % n};
            const int e[2] = {code / (n * n * n) % n, code / (n * n * n * n)};
            attempt(2, code % n, v, e);
        }
        const auto result = learn(p, options);
        const bool found = result.status == LearnStatus::Separated;
        agreed += found ? best == std::make_pair(result.automaton.states, result.cost)
                        : best.first == 3;
        separated += found;
        twoStates += found && result.automaton.states == 2;
    }
    check(agreed == rounds && separated > 0 && separated < rounds && twoStates > 0,
          "brute force finds the same minimum on " + std::to_string(agreed) + " of " +
              std::to_string(rounds) + " random problems (" + std::to_string(separated) +
              " separable, " + std::to_string(twoStates) + " with two states)");
}

// Numbering the states in one canonical way must not lose anything: with it and
// without, random traces take as many states and the same cost, or are refuted
// alike. Tying the numbers to which of two edges wins would fail this.
void testCanonicalStates() {
    Random random(11);
    const int rounds = 600;
    int agreed = 0, sound = 0;
    std::map<int, int> refuted, separated;  // by the states allowed, by those needed
    for (int round = 0; round < rounds; ++round) {
        const int states = 2 + round % 4;
        LearnerOptions options;
        options.maxStates = states;
        options.focus = false;
        options.cubesPerGuard = 1 + static_cast<int>(random.below(2));
        options.literalsPerCube = 1 + static_cast<int>(random.below(2));
        // Labels from a random machine, at times of one state too many, or by chance.
        const std::uint64_t hidden = states + random.below(2), letters = 4;
        std::vector<int> next(hidden * letters);
        for (auto& n : next) n = random.below(5) == 0 ? -1 : static_cast<int>(random.below(hidden));
        const bool machine = random.chance(60);
        Problem p{"", {{"a"}, {"b"}}, {}, {}};
        const std::uint64_t count = machine ? 12 + random.below(24) : 4 + random.below(2 * states + 2);
        for (std::uint64_t i = 0; i < count; ++i) {
            Trace trace;
            bool positive = machine || random.chance(50);
            int state = 0;
            for (std::uint64_t left = 2 + random.below(states + 2); left > 0 && state >= 0; --left) {
                const std::uint64_t letter = random.below(letters);
                trace.push_back({letter >> 1, letter & 1});
                if (machine) state = next[state * letters + letter];
            }
            positive = positive && state >= 0;
            (positive ? p.positives : p.negatives).push_back(trace);
        }
        const auto canonical = learn(p, options);
        options.canonicalStates = false;
        const auto any = learn(p, options);
        agreed += canonical.status == any.status && canonical.cost == any.cost &&
                  canonical.automaton.states == any.automaton.states;
        if (canonical.status == LearnStatus::BoundExceeded) ++refuted[states];
        if (canonical.status != LearnStatus::Separated) { ++sound; continue; }
        ++separated[canonical.automaton.states];
        const auto wrong = [&](const Trace& trace) { return rejects(p.signals, canonical.automaton, trace); };
        sound += std::none_of(p.positives.begin(), p.positives.end(), wrong) &&
                 std::all_of(p.negatives.begin(), p.negatives.end(), wrong);
    }
    std::string counts;
    for (int k = 2; k <= 5; ++k)
        counts += (k == 2 ? "" : ", ") + std::to_string(k) + " states: " + std::to_string(separated[k]) +
                  " found, " + std::to_string(refuted[k]) + " refuted";
    check(agreed == rounds && separated[3] > 0 && separated[4] > 0 && separated[5] > 0 && refuted[5] > 0,
          "canonical states lose nothing on " + std::to_string(agreed) + " of " +
              std::to_string(rounds) + " random problems (" + counts + ")");
    check(sound == rounds, "canonical states: every automaton separates its traces");
}

// A negative trace that names the cycle in which it goes wrong.
void testBadCycle() {
    const Signals signals{{"a"}, {"b"}};
    const Trace trace{{1, 0}, {0, 1}, {1, 1}};
    for (std::size_t bad = 0; bad < 3; ++bad) {
        SatAutomatonLearner learner(signals);
        learner.addPositiveTrace({{0, 0}});
        learner.addNegativeTrace(trace, bad);
        const auto result = learner.learn();
        check(result.status == LearnStatus::Separated && result.automaton.states == 1 &&
                  result.automaton.firstViolation(TraceSet(signals), trace) == bad,
              "a trace said to go wrong in cycle " + std::to_string(bad) + " is rejected there");
    }
    // Fine until its last cycle, so no other trace can go wrong earlier.
    SatAutomatonLearner learner(signals);
    learner.addNegativeTrace(trace, 2);
    learner.addNegativeTrace({trace[0]});
    const auto result = learner.learn();
    check(result.status == LearnStatus::Indistinguishable &&
              result.conflict == std::make_pair(std::size_t{0}, std::size_t{1}),
          "a trace that goes wrong before another may is reported with that one");
    bool refused = false;
    try { learner.addNegativeTrace(trace, 3); } catch (const std::invalid_argument&) { refused = true; }
    check(refused && learner.traces().traces().size() == 2, "a cycle the trace does not have is refused");
}

// Words that mean nothing, next to a protocol of four states: a four-phase
// handshake whose data is stable from the request to the acknowledgement.
void testFocus() {
    const Signals signals{{"noise", 8}, {"req"}, {"ack"}, {"data", 8}, {"more", 8}};
    const auto broken = [](const Trace& trace) {
        int phase = 0;  // 0: idle, 1: req, 2: both, 3: ack
        for (std::size_t t = 0; t < trace.size(); ++t) {
            const bool req = trace[t][1], ack = trace[t][2];
            if ((phase == 0 && ack) || (phase == 1 && !req) || (phase == 2 && !ack) || (phase == 3 && req)) return true;
            if (phase == 1 && trace[t][3] != trace[t - 1][3]) return true;
            phase = req ? (ack ? 2 : 1) : (ack ? 3 : 0);
        }
        return false;
    };
    Random random(12);
    const auto draw = [&](bool wild) {  // a trace that keeps to it, or one that breaks it at last
        Trace trace;
        for (int t = 0; t < 24; ++t) {
            Step step{random.below(256), random.below(2), random.below(2), random.below(256), random.below(256)};
            if (t > 0 && random.chance(80)) step[3] = trace.back()[3];
            trace.push_back(step);
            if (!broken(trace)) continue;
            if (wild && t > 3) return trace;
            trace.pop_back();
            --t;
        }
        return trace;
    };
    Problem p{"", signals, {}, {}};
    while (p.positives.size() < 60) p.positives.push_back(draw(false));
    while (p.negatives.size() < 60) {
        auto trace = draw(true);
        if (broken(trace)) p.negatives.push_back(trace);
    }
    LearnerOptions options;
    options.timeoutMs = 60000;
    const auto result = learn(p, options);
    if (result.status != LearnStatus::Separated) return check(false, "among noise, an automaton is found");
    const auto wrong = [&](const Trace& trace) { return rejects(signals, result.automaton, trace); };
    check(result.focus > 0 && result.automaton.states == 4 &&
              std::none_of(p.positives.begin(), p.positives.end(), wrong) &&
              std::all_of(p.negatives.begin(), p.negatives.end(), wrong),
          "among noise, four states over " + std::to_string(result.focus) + " of " +
              std::to_string(result.predicates) + " predicates separate the traces");
    int same = 0;
    for (int i = 0; i < 400; ++i) {
        const auto trace = draw(i % 2 != 0);
        same += wrong(trace) == broken(trace);
    }
    check(same == 400, "and are right on " + std::to_string(same) + " of 400 new ones");
    options.timeoutMs = 300;
    options.focus = false;
    check(learn(p, options).status == LearnStatus::TimedOut, "without the focus, noise buries the solver");
}

// Predicates that a shortcut in choosing them once lost.
void testVocabulary() {
    LearnerOptions one;
    one.maxStates = 1;
    // Constant on all cycles that have a previous one, but not in the first.
    const Problem repeats{"x repeats", {{"x", 2}}, {{{0}}}, {{{0}, {0}}}};
    const auto stable = learn(repeats, one);
    check(stable.status == LearnStatus::Separated && stable.cost == 2,
          repeats.name + ": " + joined(toSva(repeats.signals, stable.automaton).properties));
    expect(repeats, 1, {"##1 (!$stable(x))"});
    // Also when the first later cycle arrives after a refutation.
    SatAutomatonLearner learner(repeats.signals, one);
    learner.addPositiveTrace({{0}});
    learner.learn();
    learner.addNegativeTrace({{0}, {0}});
    check(learner.learn().cost == 2, repeats.name + ": in a live solver too");

    // One of 257 bounds has to go, and it is the only one of use.
    Problem last{"x never exceeds 256", {{"x", 9}}, {{}}, {{}}};
    for (std::uint64_t x = 0; x <= 256; ++x) last.positives[0].push_back({x});
    last.negatives[0] = last.positives[0];
    last.negatives[0].back() = {257};
    expect(last, 1, {"x <= 9'd256"});
    const auto recovered = learn(last);
    check(recovered.cost == 2 && recovered.boundsDropped, last.name + ": found after a collision");
    last.negatives.push_back({last.positives[0].begin(), last.positives[0].end() - 1});
    const auto prefix = learn(last);
    check(prefix.status == LearnStatus::Indistinguishable &&
              prefix.conflict == std::make_pair(std::size_t{0}, std::size_t{2}),
          "a true prefix is still reported, and that pair");

    // The edge has to tell apart first values that occur in positive traces only.
    Problem phases{"17 up to 7, 18 above", {{"x", 5}}, {}, {{{0}, {18}}, {{16}, {17}}}};
    for (std::uint64_t x = 0; x <= 16; ++x) phases.positives.push_back({{x}, {x < 8 ? 17u : 18u}});
    const auto two = learn(phases);
    check(two.status == LearnStatus::Separated && two.automaton.states == 2 && two.cost == 6 &&
              !two.boundsDropped,
          phases.name + ": two states, cost " + std::to_string(two.cost));
    LearnerOptions sparse;
    sparse.predicates.pureBounds = false;
    const auto collided = learn(phases, sparse);
    check(collided.status == LearnStatus::Separated && collided.boundsDropped &&
              collided.automaton.states == 3,
          phases.name + ": without such bounds only with one state more");
}

// The same traces in one call and in two. The first of two learns `x == 1`,
// which 17 values are too many for.
void testBatches() {
    for (const int literals : {4, 1}) {
        LearnerOptions options;
        options.literalsPerCube = literals;
        const Signals signals{{"x", 5}};
        const auto inTwo = [&](bool rebuild) {
            options.rebuild = rebuild;
            SatAutomatonLearner learner(signals, options);
            learner.addPositiveTrace({{0}});
            learner.addPositiveTrace({{2}});
            learner.addNegativeTrace({{1}});
            learner.learn();
            for (std::uint64_t x = 3; x <= 16; ++x) learner.addPositiveTrace({{x}});
            return learner.learn();
        };
        Problem all{"", signals, {{{0}}, {{2}}}, {{{1}}}};
        for (std::uint64_t x = 3; x <= 16; ++x) all.positives.push_back({{x}});
        const auto whole = learn(all, options), rebuilt = inTwo(true), live = inTwo(false);
        const bool possible = literals > 1;  // it takes two bounds
        check(whole.status == rebuilt.status && whole.cost == rebuilt.cost &&
                  whole.predicates == rebuilt.predicates &&
                  toSva(signals, whole.automaton).properties ==
                      toSva(signals, rebuilt.automaton).properties &&
                  whole.status == (possible ? LearnStatus::Separated : LearnStatus::BoundExceeded),
              "rebuilding, two batches learn what one does, with " + std::to_string(literals) +
                  " literal(s)");
        check(live.status == LearnStatus::Separated && live.cost == 2 &&
                  live.predicates == whole.predicates + 1,
              "a live solver keeps an earlier batch's predicate, and says so");
    }
}

void testEdges() {
    const auto throws = [](const std::function<void()>& action) {
        try { action(); } catch (const std::invalid_argument&) { return true; }
        return false;
    };
    TraceSet set({{"x", 4}, {"w", 100}});
    check(throws([&] { set.add(true, {}); }) && throws([&] { set.add(true, {{1, 2}}); }) &&
              throws([&] { set.add(true, {{16, 0, 0}}); }) &&
              throws([&] { set.add(true, {{1, 0, std::uint64_t{1} << 36}}); }) &&
              throws([] { TraceSet bad({{"z", 0}}); }),
          "traces that do not fit their signals are refused");

    Problem same{"", {{"a"}}, {{{0}, {1}, {0}}}, {{{0}, {1}}}};
    const auto result = learn(same);
    check(result.status == LearnStatus::Indistinguishable &&
              result.conflict == std::make_pair(std::size_t{0}, std::size_t{1}),
          "a negative trace that starts a positive one is reported with that trace");
    Problem positives{"", {{"a"}}, {{{0}, {1}}}, {}};
    check(learn(positives).status == LearnStatus::Separated && learn(positives).cost == 0,
          "positive traces alone need no guard");

    // 100-bit words, told apart by their low or by their high limb only.
    Problem wide{"100-bit words", {{"hold"}, {"w", 100}}, {}, {}};
    Random random(8);
    for (int i = 0; i < 40; ++i) {
        Trace trace;
        for (int t = 0; t < 12; ++t) {
            Step step{random.below(2), random.below(2), random.below(2) << 35};
            const bool held = t > 0 && trace.back()[0];
            if (held && (i % 2 == 0 || t < 6)) step = {step[0], trace.back()[1], trace.back()[2]};
            const bool broken = held && !std::equal(step.begin() + 1, step.end(), trace.back().begin() + 1);
            trace.push_back(step);
            if (!broken) continue;
            wide.negatives.push_back(trace);
            break;
        }
        if (i % 2 == 0) wide.positives.push_back(trace);
    }
    const auto wideResult = learn(wide);
    check(joined(toSva(wide.signals, wideResult.automaton).properties) ==
              "(hold) |=> ($stable(w))",
          "words wider than 64 bits compare on all their limbs: " +
              joined(toSva(wide.signals, wideResult.automaton).properties));
    const auto constant = invariant({{{{Atom::Kind::AtMostConst, 1, -1, {5, 3}}, false}}});
    check(joined(toSva(wide.signals, constant).properties) == "w <= 100'h30000000000000005",
          "a wide constant is written in full");

    LearnerOptions hurried;
    hurried.timeoutMs = 5;
    const auto hard = allWords(reqAckRelease(), 5);
    SatAutomatonLearner learner(hard.signals, hurried);
    learner.addPositiveTrace({{0, 0, 0}});
    const auto easy = learner.learn();
    for (const auto& trace : hard.positives) learner.addPositiveTrace(trace);
    for (const auto& trace : hard.negatives) learner.addNegativeTrace(trace);
    check(easy.status == LearnStatus::Separated &&
              learner.learn().status == LearnStatus::TimedOut &&
              learner.learn().status == LearnStatus::TimedOut,
          "a search over its time limit says so, and can be asked again");

    // Choosing predicates alone takes far longer than this.
    Signals many;
    for (int s = 0; s < 20; ++s) many.push_back({"d" + std::to_string(s), 32});
    SatAutomatonLearner busy(many, hurried);
    Trace trace;
    for (int t = 0; t < 1000; ++t) {
        trace.emplace_back();
        for (int s = 0; s < 20; ++s) trace.back().push_back(random.below(std::uint64_t{1} << 32));
    }
    busy.addPositiveTrace(trace);
    trace.back()[0] ^= 1;
    busy.addNegativeTrace(trace);
    const auto cut = busy.learn(), again = busy.learn();
    check(cut.status == LearnStatus::TimedOut && cut.solverCalls == 0 &&
              again.status == LearnStatus::TimedOut && again.solverCalls == 0,
          "the time limit covers the work before the solver");
}

// Expressions as signals, in every place a literal puts them.
void testExpressionSignals() {
    using Kind = Atom::Kind;
    const Signals signals{{"a || b"}, {"x + y", 4}, {"u.v[i + 1]", 6}, {"s", 4, true}};
    const auto forbids = [&](const Atom& atom, bool positive = true) {
        return joined(toSva(signals, invariant({{{atom, positive}}})).properties);
    };
    const Strings printed{forbids({Kind::True, 0, -1, {}}),
                          forbids({Kind::True, 0, -1, {}}, false),
                          forbids({Kind::Stable, 1, -1, {}}, false),
                          forbids({Kind::Equal, 1, 2, {}}),
                          forbids({Kind::Less, 1, 2, {}}),
                          forbids({Kind::Less, 2, 3, {}}, false),
                          forbids({Kind::AtMostConst, 1, -1, {3}}),
                          forbids({Kind::EqualConst, 1, -1, {3}}),
                          forbids({Kind::SumAtMostConst, 1, 2, {3}})};
    check(printed == Strings{"!(a || b)", "(a || b)", "##1 ($stable({x + y}))",
                             "{x + y} != u.v[i + 1]", "{x + y} >= u.v[i + 1]",
                             "u.v[i + 1] < {s}", "{x + y} > 4'd3", "{x + y} != 4'd3",
                             "{3'd0, {x + y}} + {1'd0, u.v[i + 1]} > 7'd3"},
          "expressions are protected operands: " + joined(printed));
    expect({"a0 && a1 stays low", {{"a0 && a1"}}, {{{0}}}, {{{1}}}}, 1, {"!(a0 && a1)"});
}

void testTraceReader(const fs::path& scratch) {
    const auto write = [&](const std::string& name, const std::string& text) {
        std::ofstream(scratch / name) << text;
        return (scratch / name).string();
    };
    // As the harness dumps it: twice a cycle, before the edge and after.
    const std::string wide = "1" + std::string(35, '0') + "1" + std::string(63, '0');  // bits 99, 63
    const VcdTraceReader simulation(write("sim.vcd",
        "$timescale 1ps $end\n$scope module TOP $end\n $var wire 1 c clk $end\n"
        " $scope module top $end\n  $var wire 1 c clk $end\n  $var wire 1 r rst_n $end\n"
        "  $scope module gen[1] $end\n   $scope module u $end\n"
        "    $var wire 100 w w [99:0] $end\n    $var wire 1 v v $end\n"
        "   $upscope $end\n  $upscope $end\n $upscope $end\n$upscope $end\n$enddefinitions $end\n"
        "#0\n0c\n0r\n0v\nb1 w\n#5\n1c\n#10\n0c\n1r\n1v\nb" + wide + " w\n#15\n1c\n0v\n"
        "#20\n0c\nb101 w\n#25\n1c\nb0 w\n#30\n0c\n1v\n#35\n1c\n#40\n0c\n0r\n#45\n1c\n"));
    const std::vector<VcdSlice> slices{{"top.gen[1].u.v"}, {"top.gen[1].u.w", 100}, {"top.gen[1].u.w", 37, 63}};
    const std::uint64_t high = std::uint64_t{1} << 35, low = std::uint64_t{1} << 63;
    check(simulation.read(slices, {"top.clk", "top.rst_n"}) ==
              Trace({{1, low, high, (std::uint64_t{1} << 36) | 1}, {0, 5, 0, 0}, {1, 0, 0, 0}}),
          "a simulation is sampled before each edge, out of reset, with 100-bit words");
    check(simulation.read({{"top.clk"}}).size() == 10 && simulation.has("top.rst_n") &&
              !simulation.has("TOP.top.rst_n"),
          "without a clock every time stamp is a cycle, and the wrapper is not in a name");
    const auto throws = [&](const std::vector<VcdSlice>& bad) {
        try { simulation.read(bad); } catch (const std::runtime_error&) { return true; }
        return false;
    };
    check(throws({{"top.none"}}) && throws({{"top.gen[1].u.w", 2, 99}}),
          "a net or a bit that is not in the trace is an error");

    // As EBMC writes one: a time stamp a cycle, hierarchical identifiers.
    const VcdTraceReader counterexample(write("cex.vcd",
        "$timescale\n  1ns\n$end\n$scope module m $end\n  $var wire 1 m.rst rst $end\n"
        "  $var wire 4 m.a a [3:0] $end\n$upscope $end\n$enddefinitions $end\n"
        "#0\n1m.rst\nb0001 m.a\n#1\n0m.rst\n#2\nb1100 m.a\n#3\nb1x00 m.a\n#4\nb0000 m.a\n"));
    check(counterexample.read({{"m.a", 4}, {"m.a", 2, 2}}, {"", "m.rst", true}) ==
              Trace({{1, 0}, {12, 3}}),
          "a counterexample ends before its first unknown value");
    check(counterexample.read({{"m.a", 2}}, {"", "m.rst", true}).size() == 4,
          "an unknown bit outside the slice does not matter");
    // Indexed and numbered scopes, and packed arrays of any dimension.
    const VcdTraceReader arrays(write("arrays.vcd",
        "$scope module m $end\n$scope module 7 $end\n$upscope $end\n"
        "$scope module g[0].h[2] $end\n$var wire 12 a d [0:1][0:1][2:0] $end\n$upscope $end\n"
        "$var wire 4 b e [0:1] [1:0] $end\n$upscope $end\n$enddefinitions $end\n"
        "#0\nb110000000001 a\nb1000 b\n"));
    check(arrays.read({{"m.g[0].h[2].d", 3, 9}, {"m.e", 4}}) == Trace({{6, 8}}),
          "indexed scopes and packed arrays are read by their full names");
    std::ofstream(scratch / "bad.vcd") << "$scope module";
    bool refused = false;
    try { VcdTraceReader bad((scratch / "bad.vcd").string()); } catch (const std::runtime_error&) { refused = true; }
    check(refused, "a file that is no waveform is an error");
    refused = false;
    try { VcdTraceReader none((scratch / "none.vcd").string()); } catch (const std::runtime_error&) { refused = true; }
    check(refused, "so is one that does not exist");

    // The parser keeps nothing between files, not even one it gave up in, and
    // may read several at the same time.
    std::vector<std::future<bool>> readers;
    for (int thread = 0; thread < 8; ++thread)
        readers.push_back(std::async(std::launch::async, [&, thread] {
            const auto file = scratch / ("parallel" + std::to_string(thread) + ".vcd");
            for (int round = 0; round < 50; ++round) {
                const std::uint64_t value = static_cast<std::uint64_t>(thread * 50 + round);
                std::ofstream(file) << "$scope module m $end\n$var wire 16 a a [15:0] $end\n$upscope $end\n"
                                       "$enddefinitions $end\n#0\nb" << std::bitset<16>(value) << " a\n#1\nb"
                                    << std::bitset<16>(value + 1) << " a\n";
                try { VcdTraceReader bad((scratch / "bad.vcd").string()); return false; } catch (const std::runtime_error&) {}
                if (VcdTraceReader(file.string()).read({{"m.a", 16}}) != Trace({{value}, {value + 1}})) return false;
            }
            return true;
        }));
    bool all = true;
    for (auto& reader : readers) all = reader.get() && all;
    check(all, "waveforms are read in parallel, and after a broken one");
}

// The options that keep a learner with few counterexamples to the point.
void testRestrictions() {
    const Signals signals{{"a"}, {"b"}, {"x", 8}, {"y", 8}, {"n", 4}};
    const auto sva = [&](const LearnerOptions& options, const std::vector<Trace>& positives,
                         const std::vector<Trace>& negatives) {
        const auto result = learn({"", signals, positives, negatives}, options);
        return result.status == LearnStatus::Separated
                   ? joined(toSva(signals, result.automaton).properties)
                   : "none";
    };
    // `b` alone tells the traces apart, but `a` is the one to blame.
    LearnerOptions blamed;
    const std::vector<Trace> good{{{0, 0, 5, 5, 0}, {1, 0, 5, 5, 0}, {0, 0, 5, 5, 0}}},
        bad{{{0, 0, 5, 5, 0}, {1, 1, 5, 5, 0}}};
    const auto anyone = sva(blamed, good, bad);
    blamed.blamed = {0};
    const auto a = sva(blamed, good, bad);
    check(anyone == "!b" && a == "!(a && b)", "a rejecting cube reads a signal to blame: " + a);

    // Two first cycles that differ, and nothing else: with recurrence, no
    // automaton may tell them apart by never rejecting again.
    LearnerOptions latch;
    latch.maxStates = 2;
    const std::vector<Trace> later{{{0, 0, 5, 5, 0}, {1, 0, 5, 5, 0}, {1, 0, 5, 5, 0}}},
        first{{{1, 0, 5, 5, 0}}};
    const auto once = learn({"", signals, later, first}, latch);
    latch.recurrent = true;
    const auto always = learn({"", signals, later, first}, latch);
    const auto stops = [](const LearnResult& result) {
        const auto& automaton = result.automaton;
        return automaton.states == 2 && automaton.violations[1].empty() && automaton.edges[1][0].empty();
    };
    check(once.status == LearnStatus::Separated && stops(once) &&
              (always.status != LearnStatus::Separated || !stops(always)),
          "a recurrent automaton does not stop watching");

    // Equal words of different widths are an accident.
    LearnerOptions alike;
    const std::vector<Trace> apart{{{0, 0, 5, 9, 3}, {0, 0, 6, 7, 3}, {0, 0, 200, 90, 3}}},
        equal{{{0, 0, 3, 90, 3}}};
    const auto loose = learn({"", signals, apart, equal}, alike);
    alike.predicates.onlyLikeWords = true;
    const auto strict = learn({"", signals, apart, equal}, alike);
    check(loose.tier == 0 && loose.automaton.states == 1 && (strict.tier > 0 || strict.automaton.states > 1),
          "only words of the same width are compared");

    // `b` after `a`, or a large `x`? Both are true of the one negative trace.
    LearnerOptions weighted;
    const std::vector<Trace> small{{{0, 0, 5, 5, 0}, {0, 1, 6, 5, 0}, {1, 0, 5, 5, 0}, {0, 0, 6, 5, 0}}},
        large{{{1, 0, 5, 5, 0}, {0, 1, 20, 5, 0}}};
    const auto constant = learn({"", signals, small, large}, weighted);
    weighted.tierWeight = 1;
    const auto memory = learn({"", signals, small, large}, weighted);
    check(constant.automaton.states == 1 && constant.tier == 1 && memory.automaton.states == 2 && memory.tier == 0,
          "with a weight on tiers, one more state comes before a constant");
}

// The emitted SVA against the automaton: EBMC replays random traces, each from
// a ROM in its own module. At every bound it must refute exactly those that are
// rejected by then, so also the cycle of the first violation is compared, and
// give one verdict for each property of each trace.
void testSvaWithEbmc(const fs::path& scratch) {
    using smart::helper::ebmcExecutable;
    constexpr int kLength = 10, kTraces = 24;
    // A signal is a wire of its name, or `declarations` say how it is made from
    // the value the trace has for it, raw0, raw1, ...
    const auto run = [&](const std::string& name, const Signals& signals,
                         const SafetyAutomaton& automaton, const SvaOptions& options,
                         const std::function<Step(Random&, const Trace&)>& draw,
                         const std::string& declarations = "") {
        Random random(7);
        const TraceSet layout(signals);
        const auto sva = toSva(signals, automaton, options);
        const auto inReset = [&](int t) { return !options.reset.empty() && (t < 2 || t == 6); };
        std::ostringstream design, top;
        std::vector<int> firstViolation;  // kLength if there is none
        // The Boolean says the same: with `plain`, it stands alone in every other trace.
        const auto boolean = sva.monitor + "  assert property (@(posedge clk) " +
                             (options.reset.empty() ? "" : options.reset + " || ") + "!(" +
                             sva.rejects + "));\n";
        const auto usesBoolean = [&](int trace) { return options.plain && trace % 2 != 0; };
        std::size_t properties = 0;  // in all traces
        for (int i = 0; i < kTraces; ++i) {
            Trace trace;
            for (int t = 0; t < kLength; ++t) trace.push_back(draw(random, trace));
            // The automaton starts again after each reset.
            int first = kLength;
            for (int begin = 0, end; begin < kLength && first == kLength; begin = end + 1) {
                for (end = begin; end < kLength && !inReset(end);) ++end;
                const auto at = automaton.firstViolation(
                    layout, Trace(trace.begin() + begin, trace.begin() + end));
                if (at) first = begin + static_cast<int>(*at);
            }
            firstViolation.push_back(first);
            design << "module t" << i << "(input clk);\n  reg [3:0] t = 0;\n"
                   << "  always @(posedge clk) t <= t + 1;\n  wire rst = t < 2 || t == 6;\n";
            for (std::size_t s = 0; s < signals.size(); ++s) {
                const std::string wire = "  wire [" + std::to_string(signals[s].width - 1) + ":0] ";
                design << wire << "raw" << s << " = " << std::hex;
                for (int t = 0; t < kLength; ++t) {
                    design << "t == " << t << " ? {";
                    for (int limb = limbCount(signals[s].width) - 1; limb >= 0; --limb)
                        design << "64'h" << trace[t][layout.limbOffset(static_cast<int>(s)) + limb]
                               << (limb > 0 ? ", " : "} : ");
                }
                design << "0;\n" << std::dec;
                if (declarations.empty()) design << wire << signals[s].name << " = raw" << s << ";\n";
            }
            design << declarations << (usesBoolean(i) ? boolean : toModuleItems(sva, options))
                   << "endmodule\n";
            properties += usesBoolean(i) ? 1 : sva.properties.size();
            top << "  t" << i << " u" << i << "(clk);\n";
        }
        design << "module top(input clk);\n" << top.str() << "endmodule\n";
        const auto path = scratch / (name + ".sv");
        std::ofstream(path) << design.str();

        std::vector<FILE*> pipes;  // one run for each bound, all at once
        for (int bound = 0; bound < kLength; ++bound)
            pipes.push_back(popen(("timeout 60 '" + ebmcExecutable() + "' --top top --bound " +
                                   std::to_string(bound) + " '" + path.string() + "' 2>&1").c_str(), "r"));
        std::string wrong;
        for (int bound = 0; bound < kLength; ++bound) {
            std::vector<bool> refuted(kTraces, false), expected;
            for (const int first : firstViolation) expected.push_back(first <= bound);
            std::set<std::pair<int, int>> verdicts;  // trace, property
            const std::string proved = "PROVED up to bound " + std::to_string(bound);
            std::string line;
            FILE* pipe = pipes[bound];
            for (int c; pipe != nullptr && (c = std::fgetc(pipe)) != EOF;) {
                if (c != '\n') { line += static_cast<char>(c); continue; }
                int trace = 0, property = 0;
                if (std::sscanf(line.c_str(), "[top.u%d.assert.%d]", &trace, &property) == 2) {
                    const auto verdict = line.substr(line.rfind(": ") + 2);
                    if (trace < 0 || trace >= kTraces || !verdicts.emplace(trace, property).second ||
                        (verdict != "REFUTED" && verdict != proved))
                        wrong = "unexpected: " + line;
                    else if (verdict == "REFUTED") refuted[trace] = true;
                }
                line.clear();
            }
            const int status = pipe == nullptr ? -1 : pclose(pipe);
            const bool any = std::count(expected.begin(), expected.end(), true) > 0;
            if (!wrong.empty()) continue;
            if (!WIFEXITED(status) || WEXITSTATUS(status) != (any ? 10 : 0))
                wrong = "wait status " + std::to_string(status);
            else if (verdicts.size() != properties)
                wrong = std::to_string(verdicts.size()) + " verdicts";
            else if (refuted != expected)
                wrong = "other traces refuted";
            if (!wrong.empty()) wrong += " at bound " + std::to_string(bound);
        }
        const auto accepted = std::count(firstViolation.begin(), firstViolation.end(), kLength);
        check(wrong.empty() && !sva.properties.empty() && accepted > 0 && accepted < kTraces,
              "EBMC agrees with the automaton on every trace and cycle: " + name + " (" +
                  std::to_string(kTraces - accepted) + " of " + std::to_string(kTraces) +
                  " rejected)" + (wrong.empty() ? "" : ": " + wrong));
    };

    SvaOptions temporal, plain;
    plain.plain = true;
    SvaOptions reset = temporal, plainReset = plain;
    reset.reset = plainReset.reset = "rst";

    const auto stalls = [](Random& random, const Trace& before) {
        Step step{random.chance(70), random.below(2), random.below(4)};
        if (!before.empty() && before.back()[0] && !before.back()[1] && random.chance(85))
            step = {1, step[1], before.back()[2]};
        return step;
    };
    const auto stream = learn(handshake(2));
    // The same automaton, started in the state that remembers the stall.
    auto swapped = stream.automaton;
    std::swap(swapped.violations[0], swapped.violations[1]);
    std::swap(swapped.edges[0][1], swapped.edges[1][0]);
    const bool idle = stream.automaton.violations[0].empty();
    check(!idle || !toSva(handshake(2).signals, swapped).monitor.empty(),
          "starting in a state that rejects without history needs the monitor");
    run("handshake_swapped", handshake(2).signals, swapped, temporal, stalls);

    run("handshake", handshake(2).signals, stream.automaton, temporal, stalls);
    run("handshake_plain", handshake(2).signals, stream.automaton, plain, stalls);
    run("handshake_reset", handshake(2).signals, stream.automaton, reset, stalls);
    run("handshake_plain_reset", handshake(2).signals, stream.automaton, plainReset, stalls);

    const auto latency = twoCycleLatency();
    const auto three = learn(allWords(latency, 5));
    const auto pulses = [](Random& random, const Trace&) {
        return Step{random.chance(30), random.chance(85)};
    };
    const Signals holding{{"hold"}, {"w", 3}};
    SafetyAutomaton remembering;  // state 0: w is held, unless in a first cycle
    remembering.states = 2;
    remembering.violations = {{{{{Atom::Kind::Stable, 1, -1, {}}, false}}}, {}};
    remembering.edges = {{{}, {{{{Atom::Kind::True, 0, -1, {}}, false}}}},
                         {{{{{Atom::Kind::True, 0, -1, {}}, true}}}, {}}};
    check(joined(toSva(holding, remembering).properties) == "(hold) |=> ($stable(w))",
          "a state that rejects by history only needs no monitor to start in");
    run("started_remembering", holding, remembering, temporal, [](Random& random, const Trace& before) {
        Step step{random.below(2), random.below(8)};
        if (!before.empty() && before.back()[0] && random.chance(75)) step[1] = before.back()[1];
        return step;
    });

    run("latency", latency.signals, three.automaton, temporal, pulses);
    run("latency_reset", latency.signals, three.automaton, reset, pulses);

    const Signals pair{{"a", 3}, {"b", 3}};
    const auto numbers = [](Random& random, const Trace& before) {
        Step step{random.below(8), random.below(8)};
        if (!before.empty() && random.chance(60)) step[0] = before.back()[0];
        return step;
    };
    using Kind = Atom::Kind;
    const Literal stable{{Kind::Stable, 0, -1, {}}, true}, moved{{Kind::Stable, 0, -1, {}}, false};
    const auto sum = invariant({{{{Kind::SumAtMostConst, 0, 1, {11}}, false}}, {moved, {{Kind::Less, 0, 1, {}}, true}, {{Kind::EqualConst, 1, -1, {7}}, true}}});
    run("sum_and_history", pair, sum, temporal, numbers);
    run("sum_and_history_plain", pair, sum, plain, numbers);

    // History literals in guards read in state 0, where a first cycle has none.
    SafetyAutomaton history;
    history.states = 2;
    history.violations = {{{moved, {{Kind::AtMostConst, 1, -1, {0}}, true}}}, {{{{Kind::Equal, 0, 1, {}}, true}}}};
    history.edges = {{{}, {{stable}}}, {{{moved}}, {}}};
    run("history_in_state_0", pair, history, temporal, numbers);
    run("history_in_state_0_reset", pair, history, reset, numbers);
    history.violations[0].clear();
    check(toSva(pair, history).monitor.empty(), "a history trigger needs no monitor");
    run("history_trigger", pair, history, temporal, numbers);

    // One state that rejects by its own guard, and not by `always`.
    SafetyAutomaton single;
    single.violations = {{{{{Kind::EqualConst, 1, -1, {7}}, true}}}};
    single.edges.assign(1, std::vector<Guard>(1));
    run("own_guard", pair, single, temporal, numbers);
    run("own_guard_plain", pair, single, plain, numbers);
    single.violations = {{{{{Kind::True, 0, -1, {}}, true}}}};
    check(rejects({{"b"}}, single, {{1}}) &&
              toSva({{"b"}}, single).properties == Strings{"!b"} &&
              toSva({{"b"}}, single, plain).properties == Strings{"!b"} &&
              toSva({{"b"}}, single, plain).rejects.find("(b)") != std::string::npos,
          "one state's own guard is exported like `always`");

    // 100-bit words that differ in their high limb only.
    const Signals wide{{"hold"}, {"w", 100}};
    SafetyAutomaton held;
    held.states = 2;
    held.violations = {{}, {{{{Kind::Stable, 1, -1, {}}, false}}}};
    held.edges = {{{}, {{{{Kind::True, 0, -1, {}}, true}}}}, {{{{{Kind::True, 0, -1, {}}, false}}}, {}}};
    held.always = {{{{Kind::EqualConst, 1, -1, {7, 3}}, true}}};
    const auto words = [](Random& random, const Trace& before) {
        const bool keep = !before.empty() && random.chance(80);
        return Step{random.below(2), 7, keep ? before.back()[2] : random.below(8)};
    };
    run("wide", wide, held, temporal, words);
    run("wide_plain_reset", wide, held, plainReset, words);

    // Expressions as signals. Where a0 && a1 is false, a1 still changes.
    const Signals both{{"a0 && a1"}};
    const std::string parts = "  wire a0 = raw0, a1 = raw0 | t[0];\n";
    const auto rarely = [](Random& random, const Trace&) { return Step{random.chance(7)}; };
    const auto neverBoth = learn({"", both, {{{0}}}, {{{1}}}});
    run("conjunction", both, neverBoth.automaton, temporal, rarely, parts);
    run("conjunction_plain", both, neverBoth.automaton, plain, rarely, parts);
    // 4 bits that wrap, against 6; and signed words.
    const Signals sums{{"x + y", 4}, {"z", 6}};
    const auto nibbles = [](Random& random, const Trace&) {
        return Step{random.below(16), 8 + random.below(56)};
    };
    const std::string addends =
        "  wire [3:0] x = 4'd9, y = raw0 - 4'd9;\n  wire [5:0] z = raw1;\n";
    run("wrapping", sums, invariant({{{{Kind::Less, 1, 0, {}}, true}}, {{{Kind::SumAtMostConst, 0, 1, {12}}, true}}}),
        temporal, nibbles, addends);
    const Signals twos{{"x", 2, true}, {"y", 3, true}};
    const auto rarelyBelow = [](Random& random, const Trace&) {
        const std::uint64_t y = random.below(8);
        return Step{y > 2 || random.chance(90) ? 3 : random.below(4), random.chance(85) ? random.below(4) : y};
    };
    run("signed", twos, invariant({{{{Kind::Less, 0, 1, {}}, true}}}), temporal, rarelyBelow,
        "  wire signed [1:0] x = raw0;\n  wire signed [2:0] y = raw1;\n");

    // A signal that reads the previous cycle; its first value must not matter.
    const Signals past{{"x", 3}, {"$past(x) < x", 1, false, true}};
    const auto growing = [](Random& random, const Trace& before) {
        const std::uint64_t x = random.below(8);
        return Step{x, before.empty() ? random.below(2) : before.back()[0] < x};
    };
    const Literal grew{{Kind::Past, 1, -1, {}}, true}, fell{{Kind::Past, 1, -1, {}}, false};
    const auto ends = invariant({{grew, {{Kind::EqualConst, 0, -1, {7}}, true}},
                                 {fell, {{Kind::EqualConst, 0, -1, {0}}, true}}});
    for (const auto& [name, options] : std::map<std::string, SvaOptions>{
             {"past", temporal}, {"past_plain", plain}, {"past_reset", reset}})
        run(name, past, ends, options, growing, "  wire [2:0] x = raw0;\n");
    check(learn({"", past, {{{3, 0}, {4, 1}}, {{3, 1}, {5, 1}}}, {{{3, 0}, {2, 0}}, {{3, 1}, {3, 0}}}},
                {}).status == LearnStatus::Separated,
          "a history signal is learned from");

    // Sums that need more than 64 bits.
    const std::uint64_t most = ~std::uint64_t{0};
    const Signals limbs{{"a", 64}, {"b", 64}};
    const Literal none{{Kind::SumAtMostConst, 0, 1, {0}}, true};
    check(!rejects(limbs, invariant({{none}}), {{most, 1}}) &&
              rejects(limbs, invariant({{none}}), {{0, 0}}) &&
              !rejects(limbs, invariant({{{{Kind::SumAtMostConst, 0, 1, {0, 1}}, false}}}), {{most, 1}}) &&
              rejects(limbs, invariant({{{{Kind::SumAtMostConst, 0, 1, {0, 1}}, false}}}), {{most, 2}}),
          "a 64-bit sum does not wrap");
    const auto extremes = [most](Random& random, const Trace&) {
        return Step{random.chance(75) ? most : 0, random.below(2)};
    };
    run("carry", limbs, invariant({{none}}), temporal, extremes);
}

// Predicates come in tiers: constants are offered only once the relations
// between signals do not separate with as many states.
void testTiers() {
    LearnerOptions single;
    single.tiers = false;
    const std::vector<std::pair<Problem, int>> problems = {
        {mutex(), 0}, {addressBelowLimit(), 0}, {handshake(32), 0}, {addressBound(), 1}, {sumBound(), 2}};
    for (const auto& [problem, tier] : problems) {
        const auto tiered = learn(problem), exact = learn(problem, single);
        const auto sva = joined(toSva(problem.signals, tiered.automaton).properties);
        check(tiered.status == LearnStatus::Separated && tiered.tier == tier &&
                  tiered.automaton.states == exact.automaton.states && tiered.cost == exact.cost &&
                  sva == joined(toSva(problem.signals, exact.automaton).properties),
              "tier " + std::to_string(tiered.tier) + " finds what all predicates at once find: " + sva);
    }

    // x <= 3 separates with one state, and so does x < y in the first traces.
    // A later trace breaks the relation, and only then is the constant used.
    SatAutomatonLearner learner({{"x", 8}, {"y", 8}});
    learner.addPositiveTrace({{1, 9}, {3, 200}, {2, 7}});
    learner.addNegativeTrace({{1, 9}, {4, 3}});
    const auto before = learner.learn();
    learner.addPositiveTrace({{3, 0}, {0, 0}});
    learner.addNegativeTrace({{0, 5}, {9, 200}});
    const auto after = learner.learn();
    check(before.tier == 0 && after.tier == 1 && after.automaton.states == 1 &&
              joined(toSva({{"x", 8}, {"y", 8}}, after.automaton).properties) == "x <= 8'd3",
          "a later trace brings in the constants");
}

// --- benchmark --------------------------------------------------------------

double milliseconds(const std::function<void()>& work, int repeats) {
    std::vector<double> times;
    for (int i = 0; i < repeats; ++i) {
        const auto start = std::chrono::steady_clock::now();
        work();
        times.push_back(std::chrono::duration<double, std::milli>(
                            std::chrono::steady_clock::now() - start).count());
    }
    std::sort(times.begin(), times.end());
    return times[times.size() / 2];
}

// The same separation as MALT poses it to cvc5: one state, or two consecutive
// ones with `latency` 1. SyGuS has no notion of a trace that is wrong
// somewhere, so it is told the offending cycle, which the learner has to find.
std::string sygus(const Problem& problem, int latency, const SafetyAutomaton& automaton,
                  const fs::path& scratch, double& time) {
    std::vector<Signal> signals;
    for (const auto& s : problem.signals)
        signals.push_back({s.name, "top", s.width == 1 ? SignalType::BOOLEAN : SignalType::BITS,
                           s.width - 1, 0});
    std::vector<std::unique_ptr<Value>> owned;
    const auto columns = [&](const Trace& trace) {
        std::vector<std::vector<Value*>> values(signals.size());
        for (const auto& step : trace) {
            for (std::size_t s = 0; s < signals.size(); ++s) {
                const int width = problem.signals[s].width;
                auto* bits = new VCDBitVector;
                for (int b = width - 1; b >= 0; --b)
                    bits->push_back(step[s] >> b & 1 ? VCDBit::VCD_1 : VCDBit::VCD_0);
                VCDValue vector(bits), scalar(bits->back());
                owned.emplace_back(new Value(width == 1 ? &scalar : &vector, width));
                values[s].push_back(owned.back().get());
            }
        }
        return values;
    };
    SyGuSGenerater generator;
    generator.setSignals(&signals);
    generator.setBvPredicateMode("unsigned");
    for (const auto& trace : problem.negatives) {
        const auto at = automaton.firstViolation(TraceSet(problem.signals), trace);
        if (!at || (latency == 1 && *at == 0)) continue;
        // The generator pairs the i-th negative state with the i-th positive
        // one, so the cycle before goes in as a one-cycle positive trace.
        if (latency == 1) generator.addConstraints(columns({trace[*at - 1]}), true);
        generator.addConstraints(columns({trace[*at]}), false);
    }
    for (const auto& trace : problem.positives) generator.addConstraints(columns(trace), true);

    std::string answer, reason;
    const auto path = (scratch / "bench.sl").string();
    time = milliseconds([&] {
        reason = latency == 0 ? generator.printSysgusPath(path) : generator.printLTLSygusPath(path, latency);
        answer = reason.empty() ? generator.runCVC5Sygus(path) : "";
    }, 3);
    if (!reason.empty()) return "not expressible: " + reason;
    const auto body = answer.find(" Bool ");
    answer.erase(std::remove(answer.begin(), answer.end(), '\n'), answer.end());
    const auto begin = answer.rfind(") Bool ");
    if (body == std::string::npos || begin == std::string::npos)
        return answer.empty() ? "no answer" : answer;
    answer = answer.substr(begin + 7);
    return answer.substr(0, answer.find_last_of(')', answer.find_last_of(')') - 1));
}

void bench(const fs::path& scratch) {
    std::cout << "| problem | traces x longest | predicates (candidates) | tier | states | one tier ms | tiers ms | speedup | "
                 "learned SVA | cvc5 SyGuS ms | cvc5 SyGuS answer |\n"
                 "|---|---|---|---|---|---|---|---|---|---|---|\n"
              << std::fixed << std::setprecision(1);
    const std::vector<std::pair<Problem, int>> problems = {
        {mutex(), 0}, {addressBelowLimit(), 0}, {addressBound(), 0}, {sumBound(), 0},
        {handshakeControl(), 1}, {handshake(4), 1}, {handshake(32), 1}, {handshake(32, 300), 1},
        {allWords(twoCycleLatency(), 5), 1}, {allWords(reqAckRelease(), 4), 1}};
    for (const auto& [problem, latency] : problems) {
        LearnResult result;
        const double time = milliseconds([&, &p = problem] { result = learn(p); }, 3);
        LearnerOptions single;
        single.tiers = false;
        const double singleTime = milliseconds([&, &p = problem] { learn(p, single); }, 3);
        double sygusTime = 0;
        const auto answer = sygus(problem, latency, result.automaton, scratch, sygusTime);
        const auto sva = toSva(problem.signals, result.automaton);
        std::cout << "| " << problem.name << " | "
                  << problem.positives.size() + problem.negatives.size() << " x "
                  << problem.positives.front().size() << " | " << result.predicates << " ("
                  << result.candidates << ") | " << result.tier << " | " << result.automaton.states << " | "
                  << singleTime << " | " << time << " | " << singleTime / time << "x | `"
                  << joined(sva.properties) << (sva.monitor.empty() ? "" : "` + state register `")
                  << "` | " << sygusTime << " | `" << answer << "` |" << std::endl;
    }

    // One CEGIS run, each round solved by the live solver and by a new one.
    for (const auto& model : {twoCycleLatency(), reqAckRelease()}) {
        SatAutomatonLearner learner(model.signals);
        Problem seen{"", model.signals, {}, {}};
        double live = 0, fresh = 0;
        int rounds = 0;
        for (Trace next = {Step(model.signals.size(), 0)}; !next.empty(); ++rounds) {
            const bool positive = model.accepts(next);
            (positive ? seen.positives : seen.negatives).push_back(next);
            if (positive) learner.addPositiveTrace(next);
            else learner.addNegativeTrace(next);
            LearnResult result;
            live += milliseconds([&] { result = learner.learn(); }, 1);
            fresh += milliseconds([&] { learn(seen); }, 1);
            next = disagreement(model, result.automaton, 7);
        }
        std::cout << "\nCEGIS, " << model.name << ": " << rounds << " rounds, live solver " << live
                  << " ms in all, a new solver each round " << fresh << " ms\n";
    }
}

}  // namespace

// Usage: test_automaton [--bench | test name...]; without a name, all of them.
int main(int argc, char** argv) {
    const std::set<std::string> chosen(argv + 1, argv + argc);
    const auto scratch = fs::temp_directory_path() /
                         ("smart-automaton-" + std::to_string(static_cast<long>(::getpid())));
    fs::create_directories(scratch);
    const std::vector<std::pair<std::string, std::function<void()>>> tests = {
        {"stateless", testStateless},
        {"handshake", testHandshake},
        {"three_states", testThreeStates},
        {"cegis", testCegis},
        {"cegis_new_values", testCegisWithNewValues},
        {"brute_force", testMinimalityByBruteForce},
        {"canonical_states", testCanonicalStates},
        {"bad_cycle", testBadCycle},
        {"focus", testFocus},
        {"vocabulary", testVocabulary},
        {"batches", testBatches},
        {"tiers", testTiers},
        {"edges", testEdges},
        {"expression_signals", testExpressionSignals},
        {"restrictions", testRestrictions},
        {"trace_reader", [&] { testTraceReader(scratch); }},
        {"ebmc", [&] { testSvaWithEbmc(scratch); }},
        {"--bench", [&] { bench(scratch); }}};
    std::size_t ran = 0;
    for (const auto& [name, test] : tests) {
        if (chosen.empty() ? name == "--bench" : chosen.count(name) == 0) continue;
        test();
        ++ran;
    }
    check(ran > 0 && (chosen.empty() || ran == chosen.size()), "every test asked for exists");
    std::error_code error;
    if (failures == 0) {
        fs::remove_all(scratch, error);
        std::cout << "all automaton tests passed\n";
        return 0;
    }
    std::cout << failures << " automaton test(s) failed (kept " << scratch.string() << ")\n";
    return 1;
}
