#include "BoundedCounterDiscovery.h"

#include <algorithm>
#include <array>
#include <cmath>
#include <functional>
#include <map>
#include <stdexcept>
#include <tuple>
#include <unordered_map>
#include <unordered_set>

namespace smart {
namespace counter {
namespace {

using automaton::TraceSet;
using egraph::Plane;

bool at(const Plane& plane, std::size_t cycle) { return plane[cycle / 64] >> (cycle % 64) & 1; }
void set(Plane& plane, std::size_t cycle) { plane[cycle / 64] |= std::uint64_t{1} << (cycle % 64); }

int ones(std::uint64_t word) { return __builtin_popcountll(word); }

// Different for each cycle, and as good as random (splitmix64).
std::uint64_t weight(std::uint64_t cycle) {
    std::uint64_t x = (cycle + 1) * 0x9e3779b97f4a7c15u;
    x = (x ^ (x >> 30)) * 0xbf58476d1ce4e5b9u;
    x = (x ^ (x >> 27)) * 0x94d049bb133111ebu;
    return x ^ (x >> 31);
}

// Where a counter starts again at 0, and where it counts.
struct Epochs {
    Plane starts, counts, positive;

    Epochs(const TraceSet& traces, const Plane* clear)
        : starts((traces.stepCount() + 63) / 64), counts(starts.size()), positive(starts.size()) {
        for (std::size_t t = 0; t < traces.stepCount(); ++t) {
            if (traces.isFirst(t) || (clear != nullptr && at(*clear, t - 1))) set(starts, t);
            if (clear == nullptr || !at(*clear, t)) set(counts, t);
            if (traces.isPositive(t)) set(positive, t);
        }
    }
    // In some positive cycle that counts.
    bool happens(const Plane& event) const {
        for (std::size_t w = 0; w < event.size(); ++w)
            if ((event[w] & counts[w] & positive[w]) != 0) return true;
        return false;
    }
};

// The steps of the counter in the positive traces.
struct Course {
    std::uint64_t greatest = 0;
    std::size_t rises = 0, falls = 0;
    std::vector<std::size_t> steps;  // from each value

    // False, and nothing more, if it goes beyond `most` or below 0.
    bool follow(const Plane& up, const Plane& down, const Epochs& epochs, std::uint64_t most) {
        greatest = rises = falls = 0;
        steps.assign(most + 1, 0);
        std::uint64_t value = 0;
        for (std::size_t w = 0; w < up.size(); ++w) {
            const std::uint64_t counts = epochs.counts[w] & epochs.positive[w];
            const std::uint64_t rise = up[w] & ~down[w] & counts, fall = down[w] & ~up[w] & counts;
            for (std::uint64_t left = rise | fall | epochs.starts[w]; left != 0; left &= left - 1) {
                const std::uint64_t bit = left & -left;
                if (epochs.starts[w] & bit) value = 0;
                if (((rise | fall) & bit) == 0) continue;
                ++steps[value];
                value += rise & bit ? std::uint64_t{1} : ~std::uint64_t{0};
                if (value > most) return false;
                greatest = std::max(greatest, value);
            }
            rises += static_cast<std::size_t>(ones(rise));
            falls += static_cast<std::size_t>(ones(fall));
        }
        return true;
    }

    // How unlikely it is, in bits, that chance kept the counter in its range: each
    // step from an end of it went back, where from other values some steps go the
    // other way. Steps count, not cycles: a queue that stays full for long shows
    // nothing more by that.
    double surprise() const {
        const auto bits = [&](std::size_t others, std::size_t end) {
            const std::size_t elsewhere = rises + falls - steps[end];
            return -std::log2(1 - static_cast<double>(others) / static_cast<double>(elsewhere + 1)) *
                   static_cast<double>(steps[end]);
        };
        return std::min(bits(falls, 0), bits(rises, greatest));
    }
};

// Calls visit(cycle, value before it, rises, falls) for every cycle.
template <typename Visit>
void walk(const Plane& up, const Plane& down, const Epochs& epochs, std::size_t cycles, Visit visit) {
    std::uint64_t value = 0;
    for (std::size_t t = 0; t < cycles; ++t) {
        if (at(epochs.starts, t)) value = 0;
        const bool counts = at(epochs.counts, t), p = at(up, t), q = at(down, t);
        const bool rises = counts && p && !q, falls = counts && q && !p;
        visit(t, value, rises, falls);
        value += static_cast<std::uint64_t>(rises) - static_cast<std::uint64_t>(falls);
    }
}

// How often an event happened since the last start, at some of the positive
// cycles spread evenly: D there is the difference of two such numbers. Modulo
// 2^16 is enough, as D would first take one of the values next to its range.
constexpr std::size_t kProbes = 64;
using Counts = std::array<std::uint16_t, kProbes>;

struct Probes {
    std::vector<std::size_t> from, to;  // cycles, half-open
    std::size_t longest = 0;

    explicit Probes(const Epochs& epochs, std::size_t cycles) {
        std::vector<std::pair<std::size_t, std::size_t>> all;
        std::size_t start = 0;
        for (std::size_t t = 0; t < cycles; ++t) {
            if (at(epochs.starts, t)) start = t;
            if (at(epochs.positive, t) && at(epochs.counts, t)) all.emplace_back(start, t + 1);
        }
        for (std::size_t i = 1; i <= kProbes && !all.empty(); ++i) {
            const auto& [first, last] = all[(all.size() * i - 1) / kProbes];
            if (last - first > (from.empty() ? 0 : to[longest] - from[longest])) longest = from.size();
            from.push_back(first);
            to.push_back(last);
        }
    }

    Counts count(const Plane& event, std::vector<std::uint32_t>& before) const {
        before.assign(1, 0);
        for (const std::uint64_t word : event)
            before.push_back(before.back() + static_cast<std::uint32_t>(ones(word)));
        const auto until = [&](std::size_t cycle) {
            const std::uint64_t below = (std::uint64_t{1} << (cycle % 64)) - 1;
            return before[cycle / 64] +
                   (below == 0 ? 0u : static_cast<std::uint32_t>(ones(event[cycle / 64] & below)));
        };
        Counts counts{};
        for (std::size_t i = 0; i < from.size(); ++i)
            counts[i] = static_cast<std::uint16_t>(until(to[i]) - until(from[i]));
        return counts;
    }
};

bool withinBound(const Counts& up, const Counts& down, std::uint16_t bound) {
    constexpr std::size_t kStride = 16;
    for (std::size_t from = 0; from < kProbes; from += kStride) {
        std::uint16_t beyond = 0;
        for (std::size_t i = from; i < from + kStride; ++i)
            beyond |= static_cast<std::uint16_t>(static_cast<std::uint16_t>(up[i] - down[i]) > bound);
        if (beyond != 0) return false;
    }
    return true;
}

// A counter that was found, by the events' numbers.
struct Found {
    Counter counter;
    int up, down;
    std::uint64_t hash;  // the sum of value * weight over the positive cycles
};

// Sets what is known from all traces.
void judge(Counter& counter, const TraceSet& traces) {
    const Epochs epochs(traces, counter.clear.text.empty() ? nullptr : &counter.clear.cycles);
    // The situations: at 0, not at 0, at the bound, not at the bound, each with
    // `up`, without it, with `down`, without it; the last one is out of range.
    constexpr unsigned kOut = 16;
    std::uint32_t real = 0;
    std::vector<std::uint32_t> seen(traces.traces().size());
    std::size_t trace = 0;
    walk(counter.up.cycles, counter.down.cycles, epochs, traces.stepCount(),
         [&](std::size_t t, std::uint64_t value, bool rises, bool falls) {
             while (t >= traces.traces()[trace].end) ++trace;
             const unsigned events = (at(counter.up.cycles, t) ? 1u : 2u) |
                                     (at(counter.down.cycles, t) ? 4u : 8u);
             std::uint32_t now = events << (value == 0 ? 0 : 4) | events << (value == counter.bound ? 8 : 12);
             if ((falls && value == 0) || (rises && value == counter.bound) || value > counter.bound)
                 now |= 1u << kOut;
             (traces.traces()[trace].positive ? real : seen[trace]) |= now;
         });
    counter.downAt0 = (real & 4u) != 0;
    counter.upAtBound = (real & 1u << 8) != 0;
    counter.rejected = static_cast<std::size_t>(std::count_if(
        seen.begin(), seen.end(), [&](std::uint32_t situations) { return (situations & ~real) != 0; }));
}

std::string counterName(std::size_t index, const automaton::SvaOptions& options) {
    return options.name + "_cnt" + std::to_string(index);
}

}  // namespace

int Counter::width() const {
    int bits = 1;
    while ((std::uint64_t{1} << bits) < bound + 2) ++bits;
    return bits;
}

std::vector<Event> events(const egraph::SvaPredicatePool& pool, const TraceSet& traces) {
    egraph::Evaluator evaluate(traces);
    std::map<Plane, Event> classes;  // by the literal that is false in the first cycle
    for (const auto& predicate : pool.predicates()) {
        if (predicate.isHistory || traces.stepCount() == 0) continue;
        Event event{predicate.text, predicate.cost, evaluate.truth(predicate.term)};
        if (traces.stepCount() % 64 != 0)
            event.cycles.back() &= (std::uint64_t{1} << (traces.stepCount() % 64)) - 1;
        Plane key = event.cycles;
        if (at(key, 0))
            for (auto& word : key) word = ~word;
        const auto [known, fresh] = classes.emplace(std::move(key), event);
        if (!fresh && event < known->second) known->second = std::move(event);
    }
    std::vector<Event> result;
    for (auto& [key, event] : classes) result.push_back(std::move(event));
    std::sort(result.begin(), result.end());
    std::vector<Event> both;
    for (auto& event : result) {
        automaton::InterfaceSignal operand{event.text, 1};
        Event negation{"!" + automaton::operandText(operand), event.cost + 1, event.cycles};
        for (auto& word : negation.cycles) word = ~word;
        both.push_back(std::move(event));
        both.push_back(std::move(negation));
    }
    return both;
}

Discovery discover(const TraceSet& traces, const std::vector<Event>& events,
                   const CounterOptions& options) {
    if (options.maxBound > 32767 || events.size() % 2 != 0)
        throw std::invalid_argument("counters need a bound of 15 bits, and events in pairs");
    const std::size_t cycles = traces.stepCount();
    std::size_t longest = 0;
    for (const auto& trace : traces.traces()) longest = std::max(longest, trace.end - trace.begin);
    const auto bound = static_cast<std::uint16_t>(
        options.maxBound != 0 ? options.maxBound : std::clamp<std::size_t>(longest / 16, 32, 32767));

    // p - q is !q - !p: of the two, the cheaper one is tried.
    const auto isDual = [&](int p, int q) {
        const std::uint64_t cost = events[p].cost + events[q].cost,
                            dual = events[p ^ 1].cost + events[q ^ 1].cost;
        return dual != cost ? dual < cost : (q ^ 1) < p;
    };

    Discovery result;
    std::vector<Found> found;
    Course course;
    std::vector<Event> clears = {{}};
    clears.insert(clears.end(), options.clears.begin(), options.clears.end());
    for (const auto& clear : clears) {
        const Epochs epochs(traces, clear.text.empty() ? nullptr : &clear.cycles);
        const Probes probes(epochs, cycles);
        if (probes.from.empty()) continue;
        // Events that never happen, or always do, are no activity.
        std::vector<std::pair<Counts, int>> counts;
        std::vector<std::uint32_t> buffer;
        for (int e = 0; e < static_cast<int>(events.size()); ++e)
            if (epochs.happens(events[e].cycles) && epochs.happens(events[e ^ 1].cycles))
                counts.emplace_back(probes.count(events[e].cycles, buffer), e);
        const std::uint64_t live = counts.size() / 2, pairs = live == 0 ? 0 : 2 * live * (live - 1);
        const double threshold =
            std::log2(1.0 + static_cast<double>(pairs * clears.size())) + options.confidence;
        const auto total = [&](const Counts& count) { return count[probes.longest]; };
        std::sort(counts.begin(), counts.end(), [&](const auto& x, const auto& y) {
            return total(x.first) != total(y.first) ? total(x.first) < total(y.first) : x.second < y.second;
        });
        result.pairs += pairs;

        std::size_t from = 0;  // the first `down` that happened often enough
        std::size_t to = 0;    // past the last that did not happen too often
        for (const auto& [up, p] : counts) {
            while (total(counts[from].first) + bound < total(up)) ++from;
            while (to < counts.size() && total(counts[to].first) <= total(up)) ++to;
            for (std::size_t i = from; i < to; ++i) {
                const auto& [down, q] = counts[i];
                if (p / 2 == q / 2 || isDual(p, q)) continue;
                ++result.compared;
                if (!withinBound(up, down, bound)) continue;
                const Event &rise = events[p], &fall = events[q];
                if (!course.follow(rise.cycles, fall.cycles, epochs, bound) || course.greatest == 0) continue;
                ++result.conserved;
                const double bits = course.surprise();
                if (bits < threshold) continue;
                ++result.surprising;
                std::uint64_t hash = 0;
                walk(rise.cycles, fall.cycles, epochs, cycles, [&](std::size_t t, std::uint64_t value, bool, bool) {
                    if (at(epochs.positive, t)) hash += value * weight(t);
                });
                Counter counter{rise, fall, clear, course.greatest};
                counter.surprise = bits;
                found.push_back({std::move(counter), p, q, hash});
            }
        }
    }

    // Best first: what is counted without a clear, then what rejects more, then the
    // simplest.
    for (auto& one : found) judge(one.counter, traces);
    const auto rank = [](const Counter& c) {
        return std::make_tuple(!c.clear.text.empty(), ~c.rejected, c.up.cost + c.down.cost + c.clear.cost);
    };
    std::stable_sort(found.begin(), found.end(), [&](const Found& x, const Found& y) {
        return rank(x.counter) < rank(y.counter);
    });
    // One for each sequence of values, which the hash stands for. It is linear, so
    // that of a sum of counters is the sum. An event that some counter counts
    // without a clear needs none.
    std::unordered_map<std::uint64_t, std::size_t> index;
    std::unordered_set<std::uint64_t> seen;
    std::unordered_set<int> plain;
    std::vector<const Counter*> kept;
    std::vector<std::uint64_t> hashes;
    for (const auto& one : found) {
        const bool clears = !one.counter.clear.text.empty();
        if (!clears) plain.insert({one.up, one.down});
        if (!seen.insert(one.hash).second) continue;
        if (clears && plain.count(one.up) + plain.count(one.down) != 0) continue;
        index.emplace(one.hash, kept.size());
        kept.push_back(&one.counter);
        hashes.push_back(one.hash);
    }
    // The two that each one is the sum of, if so; else twice the same.
    std::vector<std::pair<std::size_t, std::size_t>> parts(kept.size());
    std::vector<std::size_t> number(kept.size());
    for (std::size_t i = 0; i < kept.size(); ++i) {
        for (std::size_t j = 0; !options.keepSums && j < kept.size() && parts[i].first == parts[i].second; ++j)
            if (const auto rest = index.find(hashes[i] - hashes[j]); rest != index.end() && rest->second >= j)
                parts[i] = {j, rest->second};
        if (parts[i].first != parts[i].second) continue;
        number[i] = result.counters.size();
        result.counters.push_back(*kept[i]);
    }
    const std::function<void(std::size_t, std::vector<std::size_t>&)> split =
        [&](std::size_t i, std::vector<std::size_t>& into) {
            if (parts[i].first == parts[i].second) return into.push_back(number[i]);
            split(parts[i].first, into);
            split(parts[i].second, into);
        };
    for (std::size_t i = 0; i < kept.size(); ++i) {
        if (parts[i].first == parts[i].second) continue;
        Sum sum{{}, kept[i]->bound};
        split(i, sum.parts);
        std::uint64_t room = 0;
        for (const auto part : sum.parts) room += result.counters[part].bound;
        if (sum.bound < room) result.sums.push_back(std::move(sum));
    }
    return result;
}

std::vector<std::uint64_t> values(const Counter& counter, const TraceSet& traces) {
    const Epochs epochs(traces, counter.clear.text.empty() ? nullptr : &counter.clear.cycles);
    const std::uint64_t mask = (std::uint64_t{1} << counter.width()) - 1;
    std::vector<std::uint64_t> result;
    walk(counter.up.cycles, counter.down.cycles, epochs, traces.stepCount(),
         [&](std::size_t, std::uint64_t value, bool, bool) { result.push_back(value & mask); });
    return result;
}

TraceSet withCounters(const TraceSet& traces, const std::vector<Counter>& counters,
                      const automaton::SvaOptions& options) {
    auto signals = traces.signals();
    std::vector<std::vector<std::uint64_t>> columns;
    for (std::size_t i = 0; i < counters.size(); ++i) {
        signals.push_back({counterName(i, options), counters[i].width()});
        columns.push_back(values(counters[i], traces));
    }
    TraceSet result(std::move(signals));
    for (const auto& trace : traces.traces()) {
        auto steps = traces.steps(trace);
        for (std::size_t t = 0; t < steps.size(); ++t)
            for (const auto& column : columns) steps[t].push_back(column[trace.begin + t]);
        result.add(trace.positive, steps);
    }
    return result;
}

std::string registers(const std::vector<Counter>& counters, const automaton::SvaOptions& options) {
    std::string text;
    for (std::size_t i = 0; i < counters.size(); ++i) {
        const auto& counter = counters[i];
        const auto name = counterName(i, options);
        const int width = counter.width();
        const std::string zero = std::to_string(width) + "'d0", pad = "{" + std::to_string(width - 1) + "'d0, ";
        std::string clear = options.reset;
        if (!counter.clear.text.empty())
            clear += (clear.empty() ? "" : " || ") + automaton::operandText({counter.clear.text, 1});
        text += "  logic [" + std::to_string(width - 1) + ":0] " + name + " = " + zero + ";\n" +
                "  always_ff @(posedge " + options.clock + ")\n    " +
                (clear.empty() ? "" : "if (" + clear + ") " + name + " <= " + zero + ";\n    else ") +
                name + " <= " + name + " + " + pad + automaton::operandText({counter.up.text, 1}) + "} - " +
                pad + automaton::operandText({counter.down.text, 1}) + "};\n";
    }
    return text;
}

std::vector<std::string> properties(const Discovery& discovery, const automaton::SvaOptions& options) {
    const std::string given = options.reset.empty() ? "" : "disable iff (" + options.reset + ") ";
    std::vector<std::string> result;
    for (std::size_t i = 0; i < discovery.counters.size(); ++i) {
        const auto& counter = discovery.counters[i];
        const auto name = counterName(i, options);
        const auto number = [&](std::uint64_t value) { return automaton::numberText(counter.width(), {value}); };
        const std::string up = automaton::operandText({counter.up.text, 1}),
                          down = automaton::operandText({counter.down.text, 1});
        const std::string counts =
            counter.clear.text.empty() ? "" : "!" + automaton::operandText({counter.clear.text, 1}) + " && ";
        const auto never = [&](std::uint64_t end, const std::string& event, bool meets, const std::string& other) {
            result.push_back(given + "(" + counts + name + " == " + number(end) +
                             (meets ? " && !" + other : "") + ") |-> !" + event);
        };
        result.push_back(given + name + " <= " + number(counter.bound));
        never(0, down, counter.downAt0, up);
        never(counter.bound, up, counter.upAtBound, down);
    }
    for (const auto& sum : discovery.sums) {
        std::uint64_t most = 0;  // that the registers can add up to
        for (const auto part : sum.parts) most += (std::uint64_t{1} << discovery.counters[part].width()) - 1;
        int width = 1;
        while (most >> width != 0) ++width;
        std::string text;
        for (const auto part : sum.parts)
            text += (text.empty() ? "" : " + ") + ("{" + std::to_string(width - discovery.counters[part].width())) +
                    "'d0, " + counterName(part, options) + "}";
        result.push_back(given + text + " <= " + automaton::numberText(width, {sum.bound}));
    }
    return result;
}

}  // namespace counter
}  // namespace smart
