// ObsEquivPredicates: the atomic predicates a guard may use, one for each
// distinct behaviour on the observed traces.
//
// Candidates come from the signals' types and observed values only. Each one
// is evaluated over every cycle into a packed bit vector, and candidates whose
// vectors agree, or are complements, are one predicate: the simplest of them.
// Neither literal of a history predicate holds in a first cycle, so one that
// is the same in all other cycles still tells those from first ones.

#ifndef SMART_AUTOMATON_OBSEQUIVPREDICATES_H
#define SMART_AUTOMATON_OBSEQUIVPREDICATES_H

#include "SafetyAutomaton.h"

#include <chrono>
#include <unordered_map>
#include <vector>

namespace smart {
namespace automaton {

// When to give up. Whatever may take long calls check() now and then.
struct Timeout {};
class Deadline {
public:
    Deadline() = default;  // never
    explicit Deadline(std::chrono::milliseconds fromNow) : at_(Clock::now() + fromNow) {}
    bool passed() const { return at_ != Clock::time_point::max() && Clock::now() >= at_; }
    void check() const {
        if (passed()) throw Timeout{};
    }

private:
    using Clock = std::chrono::steady_clock;
    Clock::time_point at_ = Clock::time_point::max();
};

struct PredicateOptions {
    // Offer the kinds of predicate up to this one, in Atom::Kind's order.
    Atom::Kind maxKind = Atom::Kind::SumAtMostConst;
    // Offer `x == previous x` for 1-bit signals too. Off by default: the
    // automaton's states can remember a bit, which reads better than stable
    // and not-stable literals. No finite state can remember a word, so wider
    // signals always have it.
    bool stableBits = false;
    // Offer it for words. Off when the caller gives the previous values as
    // signals of their own.
    bool stableWords = true;
    // Offer `a == b` and `a < b` only for words of the same width. Otherwise
    // two bits may be equal, and any two words compared.
    bool onlyLikeWords = false;
    bool sums = true;  // offer a + b <= constant
    // A signal with at most this many observed values may be compared for
    // equality with each of them. Bounds do not depend on this.
    std::size_t exhaustiveValues = 16;
    // At most this many bounds per signal or sum. Beyond it, those where
    // positive and negative cycles meet come first, then the others, each
    // evenly spread; see boundsDropped() and separate().
    std::size_t maxBounds = 256;
    // Offer bounds between two values that only cycles of one kind have, for
    // signals of more than exhaustiveValues too. Without, separate() still finds
    // those that are needed to tell two traces apart, but a smaller automaton
    // may be missed.
    bool pureBounds = true;
};

class ObsEquivPredicates {
public:
    ObsEquivPredicates(const TraceSet& traces, PredicateOptions options);

    // Take in the cycles added since the last call. A predicate keeps its index
    // for good; cycles that tell apart two candidates so far equivalent only
    // append new ones. Returns true when a new predicate also distinguishes
    // OLD cycles in a way no earlier one did, so that conclusions drawn from
    // the earlier set, such as "no automaton this small", no longer hold.
    //
    // The candidates are those of all cycles so far, but the predicates pile
    // up: one stays when a new enumeration would no longer offer it, because a
    // signal by now has too many values, or would prefer an equivalent. What
    // is learned may so depend on how the traces were split over the calls.
    // After clear(), refresh() starts from the traces alone.
    //
    // A Timeout leaves everything as it was before the call.
    bool refresh(const Deadline& deadline = {});
    void clear();

    // Offer every bound that tells the two traces apart in a cycle both have,
    // whatever maxBounds left out. False if they agree in all of those. After
    // a Timeout, some have been offered.
    bool separate(const TraceSet::Trace& x, const TraceSet::Trace& y,
                  const Deadline& deadline = {});

    int size() const { return static_cast<int>(atoms_.size()); }
    const Atom& atom(int index) const { return atoms_[index]; }
    bool value(int index, std::size_t step) const {
        return bits_[index][step / 64] >> (step % 64) & 1;
    }
    std::size_t candidates() const { return candidates_; }  // since the last refresh
    bool boundsDropped() const { return boundsDropped_; }   // at any refresh

private:
    using Bits = std::vector<std::uint64_t>;

    struct Hash { std::size_t operator()(const Bits& bits) const; };

    // A word, or the sum of two, that is compared with constants.
    struct Quantity {
        Atom::Kind bound;
        int a, b;
    };
    std::vector<Quantity> quantities() const;
    // Its limbs in one cycle, HIGH limb first, so that they order as numbers.
    Bits valueOf(const Quantity& quantity, std::size_t step) const;

    std::vector<Atom> enumerate(const Deadline& deadline);  // simplest kinds first
    // Add the atom, unless it is of no use or like an earlier one.
    bool offer(const Atom& atom);
    Bits evaluate(const Atom& atom) const;
    // The class key over the first `steps` cycles: where the atom's literals
    // hold, up to swapping the two, then whether it is a history predicate.
    // Empty if the atom is of no use: one literal always holds, or neither
    // ever does.
    Bits key(const Atom& atom, Bits bits, std::size_t steps) const;

    const TraceSet& traces_;
    PredicateOptions options_;
    std::vector<Atom> atoms_;
    std::vector<Bits> bits_;
    std::unordered_map<Bits, int, Hash> classes_;  // over the first steps_ cycles
    std::size_t steps_ = 0;
    std::size_t candidates_ = 0;
    bool boundsDropped_ = false;
};

}  // namespace automaton
}  // namespace smart

#endif  // SMART_AUTOMATON_OBSEQUIVPREDICATES_H
