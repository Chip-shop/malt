#include "SafetyAutomaton.h"

#include <algorithm>

namespace smart {
namespace automaton {
namespace {

// Unsigned comparison of two little-endian limb arrays: -1, 0 or 1.
int compare(const std::uint64_t* a, int aLimbs, const std::uint64_t* b, int bLimbs) {
    for (int i = std::max(aLimbs, bLimbs) - 1; i >= 0; --i) {
        const std::uint64_t x = i < aLimbs ? a[i] : 0;
        const std::uint64_t y = i < bLimbs ? b[i] : 0;
        if (x != y) return x < y ? -1 : 1;
    }
    return 0;
}

}  // namespace

bool Atom::holds(const TraceSet& layout, const Step& current, const Step* previous) const {
    const auto value = [&](const Step& step, int signal) {
        return step.data() + layout.limbOffset(signal);
    };
    const auto limbs = [&](int signal) { return limbCount(layout.signals()[signal].width); };
    const auto against = [&](const std::uint64_t* other, int otherLimbs) {
        return compare(value(current, a), limbs(a), other, otherLimbs);
    };
    const int constantLimbs = static_cast<int>(constant.size());
    switch (kind) {
        case Kind::True:
        case Kind::Past: return *value(current, a) != 0;
        case Kind::Stable: return against(value(*previous, a), limbs(a)) == 0;
        case Kind::Equal: return against(value(current, b), limbs(b)) == 0;
        case Kind::Less: return against(value(current, b), limbs(b)) < 0;
        case Kind::EqualConst: return against(constant.data(), constantLimbs) == 0;
        case Kind::AtMostConst: return against(constant.data(), constantLimbs) <= 0;
        case Kind::SumAtMostConst: {
            // From the lowest limb up: a higher one that differs decides. The
            // one past the end holds the last carry.
            const auto limb = [](const std::uint64_t* from, int count, int i) {
                return i < count ? from[i] : 0;
            };
            std::uint64_t carry = 0;
            bool atMost = true;
            for (int i = 0; i <= std::max({limbs(a), limbs(b), constantLimbs}); ++i) {
                const std::uint64_t x = limb(value(current, a), limbs(a), i) + carry;
                const std::uint64_t sum = x + limb(value(current, b), limbs(b), i);
                carry = x < carry || sum < x;
                const std::uint64_t bound = limb(constant.data(), constantLimbs, i);
                if (sum != bound) atMost = sum < bound;
            }
            return atMost;
        }
    }
    return false;
}

bool holds(const Guard& guard, const TraceSet& layout, const Step& current,
           const Step* previous) {
    return std::any_of(guard.begin(), guard.end(), [&](const Cube& cube) {
        return std::all_of(cube.begin(), cube.end(), [&](const Literal& literal) {
            if (literal.atom.isHistory() && previous == nullptr) return false;
            return literal.atom.holds(layout, current, previous) == literal.positive;
        });
    });
}

std::optional<std::size_t> SafetyAutomaton::firstViolation(
    const TraceSet& layout, const std::vector<Step>& trace) const {
    int state = 0;
    for (std::size_t t = 0; t < trace.size(); ++t) {
        const Step* previous = t == 0 ? nullptr : &trace[t - 1];
        if (holds(always, layout, trace[t], previous) ||
            holds(violations[state], layout, trace[t], previous))
            return t;
        for (int next = 0; next < states; ++next) {
            if (next != state && holds(edges[state][next], layout, trace[t], previous)) {
                state = next;
                break;
            }
        }
    }
    return std::nullopt;
}

}  // namespace automaton
}  // namespace smart
