#include "ObsEquivPredicates.h"

#include <algorithm>
#include <map>

namespace smart {
namespace automaton {
namespace {

using Limbs = std::vector<std::uint64_t>;

struct Constants {
    std::vector<Limbs> values;  // every observed value, if they are few
    std::vector<Limbs> bounds;  // observed values worth comparing with
    bool dropped = false;       // there were more than maxBounds of those
};

// `valueOf(step)` is a value's limbs, HIGH limb first, so that they order as
// numbers. The constants returned are low limb first, as Atom wants them.
template <typename ValueOf>
Constants observe(const TraceSet& traces, const PredicateOptions& options, ValueOf valueOf) {
    struct Seen { bool positive = false, negative = false; };
    std::map<Limbs, Seen> seen;
    for (std::size_t step = 0; step < traces.stepCount(); ++step) {
        auto& entry = seen[valueOf(step)];
        (traces.isPositive(step) ? entry.positive : entry.negative) = true;
    }
    const auto constant = [](const Limbs& high) { return Limbs(high.rbegin(), high.rend()); };

    Constants result;
    const bool all = seen.size() <= options.exhaustiveValues;
    for (auto it = seen.begin(); it != seen.end(); ++it) {
        if (all) result.values.push_back(constant(it->first));
        const auto next = std::next(it);
        if (next == seen.end()) break;  // everything is at most the maximum
        // Between two values seen only in positive cycles, or only in negative
        // ones, a bound separates nothing its neighbours do not.
        const Seen a = it->second, b = next->second;
        const bool pure = a.positive != a.negative && a.positive == b.positive &&
                          a.negative == b.negative;
        if (all || !pure) result.bounds.push_back(constant(it->first));
    }
    if (result.bounds.size() > options.maxBounds) {
        std::vector<Limbs> spread;
        for (std::size_t i = 0; i < options.maxBounds; ++i)
            spread.push_back(result.bounds[i * result.bounds.size() / options.maxBounds]);
        result.bounds = std::move(spread);
        result.dropped = true;
    }
    return result;
}

}  // namespace

ObsEquivPredicates::ObsEquivPredicates(const TraceSet& traces, PredicateOptions options)
    : traces_(traces), options_(options) {}

std::size_t ObsEquivPredicates::Hash::operator()(const Bits& bits) const {
    std::uint64_t hash = bits.size();
    for (const auto word : bits) {  // splitmix64's finaliser over each word
        hash = (hash ^ word) + 0x9e3779b97f4a7c15u;
        hash = (hash ^ (hash >> 30)) * 0xbf58476d1ce4e5b9u;
        hash = (hash ^ (hash >> 27)) * 0x94d049bb133111ebu;
        hash ^= hash >> 31;
    }
    return static_cast<std::size_t>(hash);
}

std::vector<Atom> ObsEquivPredicates::enumerate() {
    const auto& signals = traces_.signals();
    const int count = static_cast<int>(signals.size());
    const auto isWord = [&](int s) { return signals[s].width > 1; };
    using Kind = Atom::Kind;
    std::vector<Atom> atoms, equalConst, sums;

    for (int a = 0; a < count; ++a)
        if (!isWord(a)) atoms.push_back({Kind::True, a, -1, {}});
    for (int a = 0; a < count; ++a)
        if (isWord(a) || options_.stableBits) atoms.push_back({Kind::Stable, a, -1, {}});
    for (int a = 0; a < count; ++a)
        for (int b = a + 1; b < count; ++b)
            if (isWord(a) == isWord(b)) atoms.push_back({Kind::Equal, a, b, {}});
    for (int a = 0; a < count; ++a)
        for (int b = 0; b < count; ++b)
            if (a != b && isWord(a) && isWord(b)) atoms.push_back({Kind::Less, a, b, {}});
    for (int a = 0; a < count; ++a) {
        if (!isWord(a)) continue;
        const int low = traces_.limbOffset(a);
        const auto constants = observe(traces_, options_, [&](std::size_t step) {
            Limbs value;
            for (int limb = limbCount(signals[a].width) - 1; limb >= 0; --limb)
                value.push_back(traces_.column(low + limb)[step]);
            return value;
        });
        boundsDropped_ = boundsDropped_ || constants.dropped;
        for (const auto& bound : constants.bounds) atoms.push_back({Kind::AtMostConst, a, -1, bound});
        for (const auto& value : constants.values) equalConst.push_back({Kind::EqualConst, a, -1, value});
    }
    for (int a = 0; options_.sums && a < count; ++a) {
        for (int b = a + 1; b < count; ++b) {
            // At most 63 bits each, so that the sum fits a limb.
            if (!isWord(a) || !isWord(b) || signals[a].width > 63 || signals[b].width > 63) continue;
            const auto& x = traces_.column(traces_.limbOffset(a));
            const auto& y = traces_.column(traces_.limbOffset(b));
            const auto constants = observe(traces_, options_, [&](std::size_t step) {
                return Limbs{x[step] + y[step]};
            });
            boundsDropped_ = boundsDropped_ || constants.dropped;
            for (const auto& bound : constants.bounds)
                sums.push_back({Kind::SumAtMostConst, a, b, bound});
        }
    }
    atoms.insert(atoms.end(), equalConst.begin(), equalConst.end());
    atoms.insert(atoms.end(), sums.begin(), sums.end());
    return atoms;
}

// Column-wise twin of Atom::holds: 64 cycles to a word. A history predicate
// reads as true in a first cycle; whoever uses the bit checks isFirst.
ObsEquivPredicates::Bits ObsEquivPredicates::evaluate(const Atom& atom) const {
    const std::size_t steps = traces_.stepCount();
    const auto pack = [&](auto holds) {
        Bits bits((steps + 63) / 64);
        for (std::size_t word = 0; word < bits.size(); ++word) {
            const std::size_t end = std::min(steps, word * 64 + 64);
            std::uint64_t packed = 0;
            for (std::size_t step = word * 64; step < end; ++step)
                packed |= static_cast<std::uint64_t>(holds(step)) << (step % 64);
            bits[word] = packed;
        }
        return bits;
    };
    const auto limb = [&](int signal, int index) -> const std::uint64_t* {
        if (index >= limbCount(traces_.signals()[signal].width)) return nullptr;
        return traces_.column(traces_.limbOffset(signal) + index).data();
    };
    // Folds the limbs from the lowest up: a higher limb that differs decides.
    const auto compare = [&](auto right, int rightLimbs, bool wantLess, bool wantEqual) {
        const int limbs = std::max(limbCount(traces_.signals()[atom.a].width), rightLimbs);
        std::vector<signed char> order(steps, 0);
        for (int i = 0; i < limbs; ++i) {
            const auto* x = limb(atom.a, i);
            for (std::size_t step = 0; step < steps; ++step) {
                const std::uint64_t l = x ? x[step] : 0, r = right(i, step);
                if (l != r) order[step] = l < r ? -1 : 1;
            }
        }
        return pack([&](std::size_t step) {
            return order[step] < 0 ? wantLess : order[step] == 0 && wantEqual;
        });
    };
    const auto signalB = [&](int i, std::size_t step) {
        const auto* y = limb(atom.b, i);
        return y ? y[step] : 0;
    };
    const auto constant = [&](int i, std::size_t) {
        return i < static_cast<int>(atom.constant.size()) ? atom.constant[i] : 0;
    };
    const int constantLimbs = static_cast<int>(atom.constant.size());

    switch (atom.kind) {
        case Atom::Kind::True: {
            const auto* x = limb(atom.a, 0);
            return pack([&](std::size_t step) { return x[step] != 0; });
        }
        case Atom::Kind::Stable:
            return compare(
                [&](int i, std::size_t step) {
                    const auto* x = limb(atom.a, i);
                    return traces_.isFirst(step) ? x[step] : x[step - 1];
                },
                0, false, true);
        case Atom::Kind::Equal:
        case Atom::Kind::Less:
            return compare(signalB, limbCount(traces_.signals()[atom.b].width),
                           atom.kind == Atom::Kind::Less, atom.kind == Atom::Kind::Equal);
        case Atom::Kind::AtMostConst: return compare(constant, constantLimbs, true, true);
        case Atom::Kind::EqualConst: return compare(constant, constantLimbs, false, true);
        case Atom::Kind::SumAtMostConst: {
            const auto *x = limb(atom.a, 0), *y = limb(atom.b, 0);
            const std::uint64_t bound = atom.constant.front();
            return pack([&](std::size_t step) { return x[step] + y[step] <= bound; });
        }
    }
    return {};
}

ObsEquivPredicates::Bits ObsEquivPredicates::key(const Atom& atom, Bits bits,
                                                 std::size_t steps) const {
    const bool history = atom.isHistory();
    std::size_t lead = 0;  // the first cycle in which a literal can hold
    while (history && lead < steps && traces_.isFirst(lead)) ++lead;
    if (lead == steps) return {};
    bits.resize((steps + 63) / 64);
    if (bits[lead / 64] >> (lead % 64) & 1)
        for (auto& word : bits) word = ~word;
    if (steps % 64 != 0) bits.back() &= (std::uint64_t{1} << (steps % 64)) - 1;
    for (std::size_t step = 0; history && step < steps; ++step)
        if (traces_.isFirst(step)) bits[step / 64] &= ~(std::uint64_t{1} << (step % 64));
    if (!history && std::all_of(bits.begin(), bits.end(), [](auto word) { return word == 0; }))
        return {};
    bits.push_back(history);
    return bits;
}

bool ObsEquivPredicates::refresh() {
    const std::size_t oldSteps = steps_;
    if (traces_.stepCount() == oldSteps) return false;
    const auto oldClasses = std::move(classes_);
    steps_ = traces_.stepCount();
    classes_.clear();
    for (int i = 0; i < size(); ++i) {
        bits_[i] = evaluate(atoms_[i]);
        classes_.emplace(key(atoms_[i], bits_[i], steps_), i);
    }

    bool refinesOld = false;
    const auto atoms = enumerate();
    candidates_ = atoms.size();
    for (const auto& atom : atoms) {
        auto bits = evaluate(atom);
        auto full = key(atom, bits, steps_);
        if (full.empty() || !classes_.emplace(std::move(full), size()).second) continue;
        if (oldSteps != 0 && !refinesOld) {
            const auto before = key(atom, bits, oldSteps);
            refinesOld = !before.empty() && oldClasses.count(before) == 0;
        }
        atoms_.push_back(atom);
        bits_.push_back(std::move(bits));
    }
    return refinesOld;
}

}  // namespace automaton
}  // namespace smart
