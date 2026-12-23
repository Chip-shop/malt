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

#include <unordered_map>
#include <vector>

namespace smart {
namespace automaton {

struct PredicateOptions {
    // Offer `x == previous x` for 1-bit signals too. Off by default: the
    // automaton's states can remember a bit, which reads better than stable
    // and not-stable literals. No finite state can remember a word, so wider
    // signals always have it.
    bool stableBits = false;
    bool sums = true;  // offer a + b <= constant
    // A signal with at most this many observed values gets a constant at each
    // of them. One with more gets a bound only where positive and negative
    // cycles meet, which loses no single bound that separates the two.
    std::size_t exhaustiveValues = 16;
    // At most this many bounds per signal or sum, evenly spread; see
    // boundsDropped().
    std::size_t maxBounds = 256;
};

class ObsEquivPredicates {
public:
    ObsEquivPredicates(const TraceSet& traces, PredicateOptions options);

    // Take in the cycles added since the last call. A predicate keeps its index
    // for good; cycles that tell apart two candidates so far equivalent only
    // append new ones. Returns true when a new predicate also distinguishes
    // OLD cycles in a way no earlier one did, so that conclusions drawn from
    // the earlier set, such as "no automaton this small", no longer hold.
    bool refresh();

    int size() const { return static_cast<int>(atoms_.size()); }
    const Atom& atom(int index) const { return atoms_[index]; }
    bool value(int index, std::size_t step) const {
        return bits_[index][step / 64] >> (step % 64) & 1;
    }
    std::size_t candidates() const { return candidates_; }  // at the last refresh
    bool boundsDropped() const { return boundsDropped_; }   // at any refresh

private:
    using Bits = std::vector<std::uint64_t>;

    struct Hash { std::size_t operator()(const Bits& bits) const; };

    std::vector<Atom> enumerate();  // simplest kinds first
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
