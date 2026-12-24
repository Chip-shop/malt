#include "ObsEquivPredicates.h"

#include <algorithm>
#include <map>

namespace smart {
namespace automaton {
namespace {

using Limbs = std::vector<std::uint64_t>;

struct Constants {
    std::vector<Limbs> values;  // every observed value, if they are few
    std::vector<Limbs> bounds;  // every one but the greatest, up to maxBounds
    bool dropped = false;       // there were more than maxBounds of those
};

// An Atom's constant is low limb first.
Limbs constant(const Limbs& high) { return Limbs(high.rbegin(), high.rend()); }

template <typename ValueOf>
Constants observe(const TraceSet& traces, const PredicateOptions& options,
                  const Deadline& deadline, ValueOf valueOf) {
    struct Seen { bool positive = false, negative = false; };
    std::map<Limbs, Seen> seen;
    for (std::size_t step = 0; step < traces.stepCount(); ++step) {
        if (step % 1024 == 0) deadline.check();
        auto& entry = seen[valueOf(step)];
        (traces.isPositive(step) ? entry.positive : entry.negative) = true;
    }

    Constants result;
    std::vector<Limbs> pure;
    for (auto it = seen.begin(); it != seen.end(); ++it) {
        if (seen.size() <= options.exhaustiveValues) result.values.push_back(constant(it->first));
        const auto next = std::next(it);
        if (next == seen.end()) break;  // everything is at most the maximum
        // Between two values seen only in positive cycles, or only in negative
        // ones, no single bound has to separate the two. An edge may still
        // have to tell them apart.
        const Seen a = it->second, b = next->second;
        const bool same = a.positive != a.negative && a.positive == b.positive &&
                          a.negative == b.negative;
        (same ? pure : result.bounds).push_back(constant(it->first));
    }
    const std::size_t all = result.bounds.size() + pure.size();
    const auto thin = [](std::vector<Limbs>& bounds, std::size_t most) {
        if (bounds.size() <= most) return;
        for (std::size_t i = 0; i < most; ++i) bounds[i] = bounds[i * bounds.size() / most];
        bounds.resize(most);
    };
    thin(result.bounds, options.maxBounds);
    thin(pure, options.maxBounds - result.bounds.size());
    if (!options.pureBounds && seen.size() > options.exhaustiveValues) pure.clear();
    result.bounds.insert(result.bounds.end(), pure.begin(), pure.end());
    result.dropped = result.bounds.size() < all;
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

std::vector<ObsEquivPredicates::Quantity> ObsEquivPredicates::quantities() const {
    const auto& signals = traces_.signals();
    const int count = static_cast<int>(signals.size());
    std::vector<Quantity> result;
    for (int a = 0; options_.maxKind >= Atom::Kind::AtMostConst && a < count; ++a)
        if (signals[a].width > 1) result.push_back({Atom::Kind::AtMostConst, a, -1});
    // At most 63 bits each, so that the sum fits a limb.
    const auto summand = [&](int s) { return signals[s].width > 1 && signals[s].width <= 63; };
    const bool sums = options_.sums && options_.maxKind >= Atom::Kind::SumAtMostConst;
    for (int a = 0; sums && a < count; ++a)
        for (int b = a + 1; b < count; ++b)
            if (summand(a) && summand(b)) result.push_back({Atom::Kind::SumAtMostConst, a, b});
    return result;
}

ObsEquivPredicates::Bits ObsEquivPredicates::valueOf(const Quantity& quantity,
                                                     std::size_t step) const {
    const int low = traces_.limbOffset(quantity.a);
    if (quantity.bound == Atom::Kind::SumAtMostConst)
        return {traces_.column(low)[step] + traces_.column(traces_.limbOffset(quantity.b))[step]};
    Bits value;
    for (int limb = limbCount(traces_.signals()[quantity.a].width) - 1; limb >= 0; --limb)
        value.push_back(traces_.column(low + limb)[step]);
    return value;
}

std::vector<Atom> ObsEquivPredicates::enumerate(const Deadline& deadline) {
    const auto& signals = traces_.signals();
    const int count = static_cast<int>(signals.size());
    const auto isWord = [&](int s) { return signals[s].width > 1; };
    const auto comparable = [&](int a, int b) {
        return !options_.onlyLikeWords || (isWord(a) && signals[a].width == signals[b].width);
    };
    using Kind = Atom::Kind;
    std::vector<Atom> atoms, equalConst, sums;

    for (int a = 0; a < count; ++a)
        if (!isWord(a)) atoms.push_back({signals[a].isHistory ? Kind::Past : Kind::True, a, -1, {}});
    for (int a = 0; a < count; ++a)
        if (isWord(a) ? options_.stableWords : options_.stableBits && !signals[a].isHistory)
            atoms.push_back({Kind::Stable, a, -1, {}});
    for (int a = 0; a < count; ++a)
        for (int b = a + 1; b < count; ++b)
            if (isWord(a) == isWord(b) && comparable(a, b) && !signals[a].isHistory && !signals[b].isHistory)
                atoms.push_back({Kind::Equal, a, b, {}});
    for (int a = 0; a < count; ++a)
        for (int b = 0; b < count; ++b)
            if (a != b && isWord(a) && isWord(b) && comparable(a, b))
                atoms.push_back({Kind::Less, a, b, {}});
    for (const auto& q : quantities()) {
        const auto constants =
            observe(traces_, options_, deadline, [&](std::size_t step) { return valueOf(q, step); });
        boundsDropped_ = boundsDropped_ || constants.dropped;
        const bool sum = q.bound == Kind::SumAtMostConst;
        for (const auto& bound : constants.bounds)
            (sum ? sums : atoms).push_back({q.bound, q.a, q.b, bound});
        for (const auto& value : constants.values)
            if (!sum) equalConst.push_back({Kind::EqualConst, q.a, -1, value});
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
        case Atom::Kind::True:
        case Atom::Kind::Past: {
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

void ObsEquivPredicates::clear() {
    atoms_.clear();
    bits_.clear();
    classes_.clear();
    steps_ = candidates_ = 0;
    boundsDropped_ = false;
}

bool ObsEquivPredicates::offer(const Atom& atom) {
    ++candidates_;
    auto bits = evaluate(atom);
    auto full = key(atom, bits, steps_);
    if (full.empty() || !classes_.emplace(std::move(full), size()).second) return false;
    atoms_.push_back(atom);
    bits_.push_back(std::move(bits));
    return true;
}

bool ObsEquivPredicates::separate(const TraceSet::Trace& x, const TraceSet::Trace& y,
                                  const Deadline& deadline) {
    bool differ = false;
    for (std::size_t t = 0; x.begin + t < x.end && y.begin + t < y.end; ++t) {
        for (const auto& q : quantities()) {
            const auto u = valueOf(q, x.begin + t), v = valueOf(q, y.begin + t);
            if (u == v) continue;
            deadline.check();
            differ = true;
            offer({q.bound, q.a, q.b, constant(std::min(u, v))});
        }
    }
    return differ;
}

bool ObsEquivPredicates::refresh(const Deadline& deadline) {
    if (traces_.stepCount() == steps_) return false;
    // Built aside and swapped in when complete.
    ObsEquivPredicates next(traces_, options_);
    next.steps_ = traces_.stepCount();
    next.boundsDropped_ = boundsDropped_;
    for (const auto& atom : atoms_) {
        deadline.check();
        next.offer(atom);
    }
    next.candidates_ = 0;
    bool refinesOld = false;
    for (const auto& atom : next.enumerate(deadline)) {
        deadline.check();
        if (!next.offer(atom) || steps_ == 0 || refinesOld) continue;
        const auto before = key(atom, next.bits_.back(), steps_);
        refinesOld = !before.empty() && classes_.count(before) == 0;
    }
    std::swap(atoms_, next.atoms_);
    std::swap(bits_, next.bits_);
    std::swap(classes_, next.classes_);
    steps_ = next.steps_;
    candidates_ = next.candidates_;
    boundsDropped_ = next.boundsDropped_;
    return refinesOld;
}

}  // namespace automaton
}  // namespace smart
