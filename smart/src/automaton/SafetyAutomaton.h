// SafetyAutomaton: a deterministic symbolic safety automaton over word-level
// predicates of a few interface signals.
//
// It starts in state 0. Each cycle it either rejects, for good, or moves to
// its next state. A guard is a disjunction of cubes, a cube a conjunction of
// literals. Nothing here knows about any protocol.

#ifndef SMART_AUTOMATON_SAFETYAUTOMATON_H
#define SMART_AUTOMATON_SAFETYAUTOMATON_H

#include "TraceSet.h"

#include <optional>
#include <vector>

namespace smart {
namespace automaton {

// An atomic predicate. All comparisons are unsigned; signals of different
// widths compare as numbers. The kinds are ordered from simplest to least
// simple, which is the order in which equivalent predicates are preferred.
struct Atom {
    enum class Kind {
        True,            // a          (1-bit)
        Past,            // the same, for a signal that isHistory
        Stable,          // a equals its value in the previous cycle
        Equal,           // a == b
        Less,            // a < b
        AtMostConst,     // a <= constant
        EqualConst,      // a == constant
        SumAtMostConst,  // a + b <= constant, without overflow
    };
    Kind kind = Kind::True;
    int a = 0;
    int b = -1;
    std::vector<std::uint64_t> constant;  // limbs, low first

    // Reads the previous cycle, so it has no value in the first one.
    bool isHistory() const { return kind == Kind::Stable || kind == Kind::Past; }
    // `previous` may be null unless isHistory().
    bool holds(const TraceSet& layout, const Step& current, const Step* previous) const;
};

struct Literal {
    Atom atom;
    bool positive = true;
};
using Cube = std::vector<Literal>;  // conjunction; empty is true
using Guard = std::vector<Cube>;    // disjunction; empty is false

// In the first cycle a cube with a history literal of either sign is false:
// there is no previous cycle for it to speak about.
bool holds(const Guard& guard, const TraceSet& layout, const Step& current,
           const Step* previous);

struct SafetyAutomaton {
    int states = 1;
    Guard always;                           // rejects in every state
    std::vector<Guard> violations;          // violations[q]: rejects in state q
    std::vector<std::vector<Guard>> edges;  // edges[q][r]: q to r, r != q. The
                                            // lowest such r wins; none stays in q.

    // The cycle in which the automaton rejects, if it does. The trace need not
    // belong to `layout`, which only describes the signals.
    std::optional<std::size_t> firstViolation(const TraceSet& layout,
                                              const std::vector<Step>& trace) const;
};

}  // namespace automaton
}  // namespace smart

#endif  // SMART_AUTOMATON_SAFETYAUTOMATON_H
