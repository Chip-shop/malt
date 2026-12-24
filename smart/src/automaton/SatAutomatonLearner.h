// SatAutomatonLearner: the smallest symbolic safety automaton that accepts
// every positive trace and rejects every negative one, by incremental SAT.
//
// "Smallest" is lexicographic and exact within the guard shape LearnerOptions
// allows and the predicates offered: fewest states first, then the lowest
// predicate tier, then fewest cubes plus literals. Every smaller state count was
// refuted by the solver, not skipped. Among equals, the simplest kinds of
// predicate are preferred, as far as that is not hard to tell.
//
// The tiers are the predicates without constants, those that compare one
// signal with a constant, and those that do so with a sum. Each includes the
// ones before. Proving that no cheaper automaton exists is what takes the
// solver long, and wide data brings hundreds of constants, so the search
// starts without them. An automaton without constants is therefore preferred
// to a cheaper one, of as many states, that needs some.
//
// The solver stays alive between calls to learn(). A new trace only adds
// clauses, also when it introduces new predicates, so a CEGIS loop keeps what
// the solver has learned. Within a call the learner adds traces the same way,
// one it gets wrong at a time, and so mostly solves for a small part of them.
// The price is that predicates pile up over the calls, see
// ObsEquivPredicates::refresh(), and with them what "smallest" ranges over.
// LearnerOptions::rebuild makes the result one of the traces alone.
//
// Among many signals of no meaning, the smallest automaton is hard to find and
// likely a coincidence. A search that takes long therefore takes turns with ones
// over a few predicates, see LearnerOptions::focus.

#ifndef SMART_AUTOMATON_SATAUTOMATONLEARNER_H
#define SMART_AUTOMATON_SATAUTOMATONLEARNER_H

#include "ObsEquivPredicates.h"
#include "SafetyAutomaton.h"
#include "TraceSet.h"

#include <functional>
#include <memory>
#include <utility>
#include <vector>

namespace smart {
namespace automaton {

struct LearnerOptions {
    int maxStates = 4;
    int cubesPerGuard = 2;
    int literalsPerCube = 4;
    // From every state there must be a way to one that rejects, other than by
    // what all states reject. An automaton that may stop ruling anything out
    // only tells traces apart by how they begin.
    bool recurrent = false;
    // If not empty, every cube that rejects reads one of these signals: those
    // of the side that can be blamed.
    std::vector<int> blamed;
    int timeoutMs = 0;  // for one learn(), all of it; 0 = no limit
    // Start over when there are new traces, as a new learner given all of them
    // in the same order would. Slower, but it does not matter which of them
    // came before an earlier learn().
    bool rebuild = false;
    // False: one tier of all predicates, so that cost alone decides between
    // automata with as many states.
    bool tiers = true;
    // How many states the step to the next tier is worth. 0 puts the number of
    // states first. With 1, an automaton that remembers one more bit comes
    // before one that needs a constant: with few negative traces, a constant
    // often just picks them out.
    int tierWeight = 0;
    // Search only one of the automata that differ in the names of their states.
    // Loses nothing; off for tests that show so.
    bool canonicalStates = true;
    // When the search takes long, also search among the few predicates that best
    // tell the ends of negative traces from what positive ones do. Many signals
    // of no meaning otherwise bury the solver in ways to tell the traces apart
    // by chance. What is found that way separates all the traces, but need not be
    // smallest over all predicates; LearnResult::focus tells. Not with `worth`.
    bool focus = true;
    // For signals that are predicates: the kind of each, by which to prefer the
    // simpler ones among equals.
    std::vector<Atom::Kind> standsFor;
    PredicateOptions predicates;
};

enum class LearnStatus {
    Separated,
    // A negative trace is a prefix of a positive one, value for value, so no
    // automaton of any size separates them: the interface needs another
    // signal, or a label is wrong. `conflict` names the two traces.
    Indistinguishable,
    BoundExceeded,  // refuted for every allowed state count
    TimedOut,
};

struct LearnResult {
    LearnStatus status = LearnStatus::BoundExceeded;
    SafetyAutomaton automaton;  // valid when Separated
    int cost = 0;               // cubes plus literals of all guards
    int tier = 0;               // the predicate tier that separated the traces
    std::pair<std::size_t, std::size_t> conflict{};  // positive, negative trace

    std::size_t candidates = 0;  // predicates considered for the latest traces
    int predicates = 0;          // distinct ones on offer, with those of earlier calls
    int letters = 0;             // distinct predicate valuations of a cycle
    int solverCalls = 0;         // made by this learn()
    // If not 0, the search was cut short, see LearnerOptions::focus: the automaton
    // is a smallest one over so many of the predicates, but others were not all
    // refuted. `tier` is then only told with one state.
    int focus = 0;
    std::size_t activeTraces = 0;  // traces the solver needed to see
    // maxBounds left out some bounds, so that a smaller automaton, or one at
    // all, may exist with more of them.
    bool boundsDropped = false;
};

class SatAutomatonLearner {
public:
    explicit SatAutomatonLearner(std::vector<InterfaceSignal> signals,
                                 LearnerOptions options = {});
    ~SatAutomatonLearner();

    void addPositiveTrace(const std::vector<Step>& steps) {
        traces_.add(true, steps);
        pinned_.push_back(false);
    }
    void addNegativeTrace(const std::vector<Step>& steps) {
        traces_.add(false, steps);
        pinned_.push_back(false);
    }
    // For who knows the cycle in which the trace goes wrong: it has to be
    // rejected there, and not before. What follows is dropped.
    void addNegativeTrace(std::vector<Step> steps, std::size_t badCycle);
    const TraceSet& traces() const { return traces_; }

    // Looks only for automata with so many states in such a tier that cost at
    // most what `worth` says, if given. It is asked right before each search,
    // and 0 is for none.
    using Worth = std::function<int(int states, int tier)>;
    LearnResult learn(const Worth& worth = {});

private:
    // The search over one tier's predicates, with a solver of its own.
    class Tier;

    struct Effort {
        int solverCalls = 0;  // in this learn()
        long patience = 0;    // what is left before a search gives way to others
    };
    // A learner with these predicates for signals.
    struct Focus {
        std::vector<Atom> atoms;
        std::unique_ptr<SatAutomatonLearner> learner;
    };

    void search(const Deadline& deadline, const Worth& worth, LearnResult& result);
    bool within(long patience, const std::function<void()>& search);
    bool searchFocused(long patience, const Deadline& deadline, LearnResult& result);

    TraceSet traces_;
    std::vector<bool> pinned_;  // per trace: rejected in its last cycle, not before
    LearnerOptions options_;
    Effort effort_;
    std::vector<std::unique_ptr<Tier>> tiers_;
    std::vector<Focus> focused_;  // for the first focusedSteps_ cycles
    std::size_t focusedSteps_ = 0;
};

}  // namespace automaton
}  // namespace smart

#endif  // SMART_AUTOMATON_SATAUTOMATONLEARNER_H
