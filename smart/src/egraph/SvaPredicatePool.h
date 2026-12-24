// SvaPredicatePool: predicates of a few interface signals, grown from a grammar
// of SystemVerilog operators and kept one per e-class.
//
// ObsEquivPredicates merges what agrees on the traces seen so far, so a new
// trace can split a class. Here two predicates are one only if the rules prove
// them equal, and stay one whatever traces come. The grammar knows operators
// and sizes, no protocol; bounds come from the traces' values.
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

}  // namespace egraph
}  // namespace smart

#endif  // SMART_EGRAPH_SVAPREDICATEPOOL_H
