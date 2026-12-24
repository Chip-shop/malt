// BoundedCounterDiscovery: what is conserved at an interface, as counters found
// from traces alone.
//
// For two events p and q, let D be how much more often p happened than q since
// the start of the trace. If D never leaves [0, B] in any real behaviour, p and q
// are two ends of something that holds things: requests in flight, credits, the
// words in a queue. A finite automaton needs a state for each value of D and so
// expresses this badly; a register for D makes it a fact about a single cycle.
//
// Every pair of events on offer is tried, and nothing is known about protocols or
// names. Unrelated events fail soon: D is then a random walk. So that a pair that
// was only lucky does not count, both ends of [0, B] must have stopped D more
// often than chance explains among so many pairs.
//
// The traces only suggest a counter. What it counts is defined by its register,
// and what is claimed about it is left to a proof.

#ifndef SMART_COUNTER_BOUNDEDCOUNTERDISCOVERY_H
#define SMART_COUNTER_BOUNDEDCOUNTERDISCOVERY_H

#include "AutomatonToSva.h"
#include "SvaPredicatePool.h"

#include <cstdint>
#include <string>
#include <vector>

namespace smart {
namespace counter {

struct Event {
    std::string text;  // in SystemVerilog, 1 bit
    std::uint64_t cost = 0;
    egraph::Plane cycles;  // in which it happens

    bool operator<(const Event& other) const {
        return cost != other.cost ? cost < other.cost : text < other.text;
    }
};

// The pool's predicates about a single cycle, and their negations: 2i and 2i + 1
// are each other's. Those that agree in all cycles are one, the cheapest.
std::vector<Event> events(const egraph::SvaPredicatePool& pool, const automaton::TraceSet& traces);

struct CounterOptions {
    // At most 32767. 0: as much as can be crossed from end to end 16 times in the
    // longest trace, but at least 32. Longer traces find deeper queues.
    std::uint64_t maxBound = 0;
    // By chance alone, some pair passes with a probability of about 2^-confidence.
    double confidence = 10;
    // Each of these may be what sets a counter to 0, whatever else happens in
    // the cycle. The start of a trace always does.
    std::vector<Event> clears;
    // List counters that are the sum of two others too, instead of Discovery::sums.
    // laws() then says that they are, and a proof can speak of them as registers.
    bool keepSums = false;
};

struct Counter {
    Event up, down;
    Event clear;  // no text: only a reset does
    std::uint64_t bound = 0;  // the greatest value in positive traces
    // Whether `down` happens at 0 in a positive trace, which takes `up` in the same
    // cycle, and `up` at the bound.
    bool downAt0 = false, upAtBound = false;
    // How unlikely it is, in bits, that chance kept the counter from going below
    // 0, or beyond the bound: the lower one of the two.
    double surprise = 0;
    // Negative traces in which it leaves [0, bound], or in which `up` or `down`,
    // or its absence, meets an end of the range as it never does in positive ones.
    std::size_t rejected = 0;

    // Such that one step beyond either end is no value within.
    int width() const;
};

// A counter that is the sum of others, and so not listed itself, but stays below
// the sum of their bounds: what they count shares some room.
struct Sum {
    std::vector<std::size_t> parts;  // numbers in Discovery::counters
    std::uint64_t bound = 0;
};

struct Discovery {
    // Different in some positive cycle, none the sum of two others there unless
    // keepSums. Those without a clear come first, then those that reject the most
    // negative traces, then the simplest. Of several that are the same, the first
    // is kept.
    std::vector<Counter> counters;
    std::vector<Sum> sums;
    std::uint64_t pairs = 0;      // of events that are not the same counter by definition
    std::uint64_t compared = 0;   // of those, not ruled out by the total counts alone
    std::uint64_t conserved = 0;  // stay within [0, maxBound]
    std::uint64_t surprising = 0;  // of those, not by chance
};
Discovery discover(const automaton::TraceSet& traces, const std::vector<Event>& events,
                   const CounterOptions& options = {});

// The counter's register in each cycle, before the cycle counts.
std::vector<std::uint64_t> values(const Counter& counter, const automaton::TraceSet& traces);

// The same traces with one more signal for each counter, named as in registers(),
// for a learner or another pool.
automaton::TraceSet withCounters(const automaton::TraceSet& traces,
                                 const std::vector<Counter>& counters,
                                 const automaton::SvaOptions& options = {});

// The counters as module items: registers <name>_cnt0, <name>_cnt1, ...
std::string registers(const std::vector<Counter>& counters,
                      const automaton::SvaOptions& options = {});
// What the traces suggest about the counters, like Sva::properties: each and each
// sum stays within its range, and what never happens at an end of it.
std::vector<std::string> properties(const Discovery& discovery,
                                    const automaton::SvaOptions& options = {});

}  // namespace counter
}  // namespace smart

#endif  // SMART_COUNTER_BOUNDEDCOUNTERDISCOVERY_H
