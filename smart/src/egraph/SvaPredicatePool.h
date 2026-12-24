// SvaPredicatePool: predicates of a few interface signals, grown from a grammar
// of SystemVerilog operators and kept one per e-class.
//
// ObsEquivPredicates merges what agrees on the traces seen so far, so a new
// trace can split a class. Here two predicates are one only if the rules prove
// them equal, and stay one whatever traces come. The grammar knows operators
// and sizes, no protocol; bounds come from the traces' values.
//
// LazyLearner does without all of them being in the e-graph.
//
// A learner takes predicates as 1-bit signals named by their expression, and so
// prints them as they are, see learn().

#ifndef SMART_EGRAPH_SVAPREDICATEPOOL_H
#define SMART_EGRAPH_SVAPREDICATEPOOL_H

#include "SatAutomatonLearner.h"
#include "SvaRules.h"

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace smart {
namespace egraph {

struct PoolOptions {
    // An operator on two words, or on a word and one of the constants. Words
    // start from the signals of more than one bit. `~` takes no constants, and
    // Slice stands for the aligned fields of 2^n bits of each signal.
    struct Production {
        Op op;
        std::vector<std::uint64_t> constants;
    };
    std::vector<Production> words = {{AddWide, {1}}, {BitAnd, {1, 3, 7}}};
    bool bitsInWords = false;  // words start from 1-bit signals too
    // Words start from this many signals only, the first ones. The others can
    // still be guards.
    std::size_t wordSignals = static_cast<std::size_t>(-1);
    // Sizes count signals, constants and operators; a signal has depth 0. Four
    // signals added up have size 7 and depth 2, or 3 one after the other.
    int wordSize = 7, wordDepth = 3;
    // Two words compared.
    int relationSize = 6;
    int junctionSize = 4;  // of !, &&, || and != over 1-bit signals
    bool previous = true;  // the second word also as $past of it, and $past of junctions
    SaturationLimits limits;  // for each step of the growth
};

class SvaPredicatePool {
public:
    // Throws std::invalid_argument if a signal itself reads the previous cycle.
    explicit SvaPredicatePool(std::vector<automaton::InterfaceSignal> signals,
                              PoolOptions options = {});

    // Stands for its negation too: the cheaper one of the two.
    struct Predicate {
        ClassId id;  // graph().find(id) is its class for good
        TermPtr term;
        std::uint64_t cost;
        std::string text;
        bool isHistory;  // says nothing about a first cycle
    };
    // Only ever grows at the end. Two entries become one class when the rules
    // get to prove it late; then the later one is a copy of the earlier.
    const std::vector<Predicate>& predicates() const { return predicates_; }

    // Offer bounds on every word: the least and the greatest value it has in
    // positive cycles, or in those of them where some 1-bit signal is 1, or 0,
    // if a negative cycle goes beyond.
    void refresh(const automaton::TraceSet& traces);

    // Make these truth values predicates, unless they are: for each, the one it
    // is, and whether that is it or its negation. None may be a constant or look
    // back over more than one cycle.
    std::vector<std::pair<int, bool>> insert(const std::vector<TermPtr>& terms);

    // Predicates p, for some guard g, or none, such that g |-> p or g |-> !p
    // holds in every positive cycle and fails in some negative trace. A guard is
    // a 1-bit signal or a predicate `$past(...)`, or its negation; it is chosen
    // along with p.
    // Left out are those for which another one is as cheap and fails in the same
    // negative traces and more. If they are more than `most`, those that fail in
    // the most traces.
    std::vector<int> select(const automaton::TraceSet& traces, std::size_t most) const;

    // Whether the predicate holds in each cycle, 64 to a word.
    Plane values(const automaton::TraceSet& traces, int predicate) const;

    // The signals followed by the chosen predicates, and a trace over them.
    std::vector<automaton::InterfaceSignal> signalsWith(const std::vector<int>& chosen) const;
    std::vector<automaton::Step> extend(const std::vector<automaton::Step>& trace,
                                        const std::vector<int>& chosen) const;

    // How many expressions the grammar has within its sizes, written out one by
    // one, and how many classes hold them all. Bounds from traces not included.
    struct Census {
        std::uint64_t words = 0, relations = 0, junctions = 0;
        std::size_t wordClasses = 0, relationClasses = 0, junctionClasses = 0;
        // Whether the rules had nothing more to find. If not, some equal
        // expressions may be in different classes, or some left out.
        bool complete = true;
    };
    const Census& census() const { return census_; }
    const EGraph& graph() const { return graph_; }

private:
    struct Entry {
        ClassId id;
        int size, depth;
        int width;   // that of its widest signal, for `~` and `+`
        bool isSum;  // only sums are made from sums
    };
    void growWords();
    void growRelations();
    void growJunctions();  // and $past of them
    ClassId add(int op, Data data, std::vector<ClassId> children);
    bool saturate();  // false if a limit was reached
    std::size_t distinct(std::vector<ClassId> ids) const;
    void offer(const std::vector<ClassId>& ids);  // make them predicates

    std::vector<automaton::InterfaceSignal> signals_;
    PoolOptions options_;
    EGraph graph_;
    std::vector<ClassId> bits_;  // the 1-bit signals
    std::vector<std::vector<Entry>> words_;  // by size
    std::vector<std::uint64_t> written_;     // expressions, by size
    std::vector<Predicate> predicates_;
    Census census_;
};

struct PoolResult {
    std::vector<automaton::InterfaceSignal> signals;  // what the automaton is over
    automaton::LearnResult result;
};
// The smallest automaton over the signals and at most `most` of the pool's
// predicates, chosen for these traces. Refreshes the pool.
PoolResult learn(SvaPredicatePool& pool, const automaton::TraceSet& traces,
                 const automaton::LearnerOptions& options = {}, std::size_t most = 16);

struct LazyOptions {
    // As in PoolOptions, but a sum takes no constants, and any number of words.
    std::vector<PoolOptions::Production> words = {{AddWide, {}}, {BitAnd, {1, 3, 7}}};
    int junctionSize = 4;
    // Of `guard |-> predicate`: signals, constants and operators, also `|->`.
    int clauseSize = 13;
    // Comparisons of a predicate with a guard, for each size. About 20 ns each.
    std::size_t budget = 5000000;
    SaturationLimits limits{30, 5000};
};

// Learns what learn() does, but the e-graph sees only the predicates that are
// used. All others are compared by their values on the traces, 64 cycles at a
// time, and forgotten.
//
// Clauses `guard |-> predicate` that hold in the positive traces are looked at by
// size, a guard being made of 1-bit signals, of this cycle or the previous one. The
// search ends as soon as no larger clause can be part of a smaller rule. If no few
// clauses rule out all negative traces, SatAutomatonLearner looks for an automaton:
// over the 1-bit signals, then also over the words and the best clauses' parts.
//
// Constants come from the positive traces: the bounds of a word, the bits of it that
// never change, and the difference of two words that never does.
class LazyLearner {
public:
    explicit LazyLearner(std::vector<automaton::InterfaceSignal> signals, LazyOptions options = {});

    // The traces of the call before must be among these, and the options the same. A
    // rule that still separates them is then still a smallest one, and is kept.
    PoolResult learn(const automaton::TraceSet& traces, const automaton::LearnerOptions& options = {},
                     std::size_t most = 16);

    // The predicates of all rules so far, and those the automaton learner was given,
    // for good: one for each e-class, whatever traces come.
    const SvaPredicatePool& pool() const { return pool_; }

    struct Census {
        int size = 0;               // of the largest clauses looked at
        std::uint64_t compared = 0;  // predicates with guards
        std::size_t clauses = 0;    // kept: none as small rules out as much
        bool complete = true;       // whether the budget sufficed
    };
    const Census& census() const { return census_; }  // of the last search

private:
    LazyOptions options_;
    SvaPredicatePool pool_;
    std::vector<int> chosen_;  // the predicates last_ has as signals
    PoolResult last_;
    Census census_;
};

}  // namespace egraph
}  // namespace smart

#endif  // SMART_EGRAPH_SVAPREDICATEPOOL_H
