// LinearLaws: exact linear laws between counters and words, found from traces.
//
// What enters one module and leaves another is counted by several counters, and
// what they count adds up: a + b == c. All such laws together are the null space
// of the matrix with a row for each cycle and a column for each signal, and one
// for the constant 1. A basis of it is computed exactly, so there is no list of
// shapes, and no limit on how many signals a law relates.
//
// The traces only suggest a law, or a fact below; a proof decides.

#ifndef SMART_COUNTER_LINEARLAWS_H
#define SMART_COUNTER_LINEARLAWS_H

#include "TraceSet.h"

#include <cstdint>
#include <string>
#include <utility>
#include <vector>

namespace smart {
namespace counter {

// The sum of factor * signal is `constant` in every positive cycle.
struct Law {
    std::vector<std::pair<std::size_t, std::int64_t>> terms;  // signal, factor
    std::int64_t constant = 0;
};

// Laws that all others follow from. A signal that is the same as a later one is
// only said to be so; each of the rest is given by later ones, if it can be. So
// put last what the others should be told in, as withCounters() does. Signals of
// more than 64 bits are left out, and laws that need fractions beyond 2^39 / 2^20.
std::vector<Law> laws(const automaton::TraceSet& traces);

// In SystemVerilog, wide enough to be about integers.
std::string text(const Law& law, const std::vector<automaton::InterfaceSignal>& signals);

// What a word's least and greatest value in positive traces say about the 1-bit
// signals: `word == end |-> bit`, or `word != end |-> bit`, or !bit. Of words that
// are the same, only the last is used. Chance passes with a probability of about
// 2^-confidence for all of them together, and visits to the end count, not cycles.
std::vector<std::string> factsAtEnds(const automaton::TraceSet& traces, double confidence = 10);

}  // namespace counter
}  // namespace smart

#endif  // SMART_COUNTER_LINEARLAWS_H
