// Engine: finds a contract that proves a property of one child of a design.
//
// EBMC checks the child alone under the facts found so far. A counterexample is
// a behaviour of the environment to rule out; its causal cut says which signals
// it is about. For every choice of a few signals of the interface, the learner
// then finds the smallest automaton that separates it from the traces that must
// stay possible. No fact comes from a template.
//
// The simplest of them are first tried as lemmas: their owner has to keep them
// whatever the other side does. What the owner does instead is a trace to allow,
// and the learner tries again. A lemma is true for good and may be used by all
// later proofs. If none is found, the simplest fact becomes a conjecture, which
// only has to hold in the whole design. Conjectures are first made strong enough
// for the goal, and then for each other: up to the previous cycle each may rest
// on all of them, and within a cycle on those proved before it. So two sides may
// rest on each other.

#ifndef SMART_AG_ENGINE_H
#define SMART_AG_ENGINE_H

#include "Contract.h"
#include "ModelChecker.h"
#include "SatAutomatonLearner.h"
#include "SvaPredicatePool.h"

#include <functional>
#include <map>
#include <memory>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace smart {
namespace ag {

struct EngineOptions {
    int bound = 20;       // cycles of a first look for counterexamples
    int maxRounds = 400;  // automata learned
    int lemmaRounds = 8;  // of candidates for lemmas against one counterexample
    // After a round without a lemma: with fewer candidates, slightly larger ones as well.
    std::size_t lemmaFew = 4;
    int lemmaBatch = 32;   // candidates in one of them
    int quickSeconds = 5;  // for the proof of one, and where another try follows
    int extraSize = 4;     // of a lemma beyond the simplest fact, and of a
                           // conjecture for one more counterexample
    int jobs = 1;          // threads to learn a fact, and questions to EBMC
    int maxAlphabet = 4;  // signals in one fact
    int maxSize = 26;     // of a fact's description; see Engine::size
    bool grow = true;     // predicates from an e-graph where the learner's own do not do
    bool assumes = false;  // whether the design has assumptions of its own
    automaton::LearnerOptions learner;

    EngineOptions() {
        learner.tierWeight = 1;
        learner.recurrent = true;
        learner.predicates.onlyLikeWords = true;
        learner.predicates.stableWords = false;  // each signal comes with its past
        learner.predicates.pureBounds = false;  // random data has hundreds
        learner.timeoutMs = 50;
    }
};

struct Outcome {
    enum class Status {
        Proved,
        Refuted,  // the whole design violates the goal
        Unknown,
    } status = Status::Unknown;
    std::string reason;          // when Unknown
    std::string counterexample;  // when Refuted
    std::vector<std::string> assumed;  // by the design itself, and not proved
    std::vector<Fact> facts;  // when Proved; it fails without any one of them
    int run = 0;              // cycles for which the design's assumptions can hold
    int goalDepth = 0;        // of the goal's k-induction; 0: IC3

    int interfaceSignals = 0;
    std::vector<std::string> causal;  // the first counterexample's causal cut
    int rounds = 0;                   // automata learned
    int positives = 0, negatives = 0;  // traces, besides the simulated ones
    double learnerMs = 0;
};

class Engine {
public:
    using Log = std::function<void(const std::string&)>;

    // `foreign`: outputs of instances that neither are the child nor drive it.
    // They are cut from the environment's proofs too, as long as these pass.
    Engine(ModelChecker& checker, Interface interface, std::vector<std::string> foreign,
           EngineOptions options, Log log);

    Outcome run(const std::string& goal, std::vector<Trace> simulated);

private:
    void search();  // for a contract; the outcome is Proved or Unknown

    // A counterexample that the whole design does not have, with the signals that
    // had to be cut for it.
    struct Spurious {
        Trace trace;
        std::vector<int> freed;
    };

    // One for every choice of signals, kept from round to round. A learner is
    // only given the traces that are new to it.
    struct Learner {
        std::vector<int> alphabet;
        std::unique_ptr<automaton::SatAutomatonLearner> learner;
        std::size_t real = 0, positives = 0, negatives = 0;
        // What grown predicates gave for as many cycles of traces.
        std::size_t grownFrom = 0;
        std::optional<std::pair<int, Fact>> grown;
    };

    struct Candidate {
        Fact fact;
        int size = 0;  // more traces never allow a smaller one
        std::vector<Trace> positives;  // of its own
        std::vector<Spurious> negatives;
        std::vector<Learner> learners;
        bool lemma = false;  // or a conjecture
    };

    // What could not be proved: the goal, or the conjecture `fact` of `facts`.
    struct Open {
        std::vector<Fact> facts;
        std::optional<std::size_t> fact;
        Proof proof;
        // Provable if all the others held in the current cycle too.
        bool withinCycle = false;
    };

    std::vector<Learner> makeLearners(bool output) const;
    std::vector<Fact> facts() const;  // the lemmas, then the conjectures
    Question obligation(const std::vector<Fact>& facts, std::size_t index,
                        std::vector<std::string> cuts, const Frozen& frozen = {}) const;
    Question goal(const std::vector<Fact>& facts, std::vector<std::string> cuts,
                  const Frozen& frozen = {}) const;
    Frozen constantSignals() const;  // those that never change in the real traces
    Trace read(const std::string& waveform) const;
    bool accepts(const Fact& fact, const Trace& trace) const;

    // The size of the fact's description: its signals, states, cubes and
    // literals, and the bits of its constants. Some things count for more, as
    // they rarely are the reason: wide data, and signals of the other side,
    // which show what went wrong rather than why.
    int size(const Fact& fact) const;
    // The smallest automaton over the fact's signals that agrees with the
    // learner's traces, and its size, if that is at most `most`.
    std::optional<std::pair<int, automaton::SafetyAutomaton>> learn(
        const Fact& fact, automaton::SatAutomatonLearner& learner, int most) const;
    // The same with grown predicates, from the pool for such signals. It looks
    // for up to two states, without constants besides the pool's.
    std::optional<std::pair<int, Fact>> learnGrown(Fact fact, const Learner& own) const;
    // Pools before they have seen a trace, by the widths of the signals.
    void preparePools(const std::vector<Learner*>& learners);
    std::vector<int> widthsOf(const std::vector<int>& alphabet) const;

    // The smallest fact for each choice of signals, the simplest first, and none
    // larger than `most`. If fewer than `few` are of the smallest size, those of
    // the next one are given too.
    std::vector<Fact> learnFacts(Candidate& candidate, int most, std::size_t few = 1);
    // Gives the candidate the smallest fact that agrees with its traces.
    bool relearn(Candidate& candidate, int most = 1000);

    // Makes all conjectures agree with a trace of the whole design that breaks
    // one of them, if there is one of at most this length.
    enum class Reality { Agrees, Learned, Stuck };
    Reality askReality(int length);
    bool readsData(const Fact& fact) const;  // of 16 bits or more
    // Proves the goal, or the conjecture `fact`, from these facts.
    Proof proveFrom(std::vector<Fact> facts, std::optional<std::size_t> fact) const;
    // Proves the goal from all facts, and each conjecture from the others in some
    // order, which sets their hops. The result is the first that fails, if any.
    std::optional<Open> proveAll(std::vector<Fact>& facts);
    // Rules out a counterexample of at most this length. `group` has those that
    // the last lemmas for the same were learned from.
    bool exclude(const Open& open, std::vector<Spurious>& group, int length);
    // Adds lemmas that each reject the candidate's negative traces, of a size up
    // to `most`. The candidate has the smallest fact for them.
    bool learnLemmas(Candidate& candidate, int most);
    bool conjecture(bool output, const Spurious& negative);

    // With `foreign`, tries to cut the foreign outputs as well.
    Proof proveFact(std::vector<Fact>& facts, std::size_t index, bool foreign,
                    int seconds = 0) const;
    // Leaves only facts that the proof cannot do without.
    void shrink(const std::vector<Fact>& facts);

    ModelChecker& checker_;
    Interface interface_;
    std::vector<std::string> foreign_;
    EngineOptions options_;
    Log log_;
    std::string goal_;

    std::vector<Trace> real_;
    std::vector<Trace> alone_[2];  // of each owner with any other side
    std::vector<Fact> lemmas_;
    std::vector<Candidate> conjectures_;
    std::map<std::vector<int>, std::unique_ptr<const egraph::SvaPredicatePool>> pools_;
    std::set<std::string> open_;  // facts without a verdict, not to be tried again
    Outcome outcome_;
};

}  // namespace ag
}  // namespace smart

#endif  // SMART_AG_ENGINE_H
