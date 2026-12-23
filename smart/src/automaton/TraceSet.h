// TraceSet: the finite word-level traces a separating automaton is learned from.
//
// A trace is a sequence of clock cycles; a cycle holds one value for each
// interface signal. Positive traces are behaviours the upstream logic really
// has, negative ones are behaviours to rule out. Traces are only ever added,
// so a cycle's index, counted over all traces, never changes.

#ifndef SMART_AUTOMATON_TRACESET_H
#define SMART_AUTOMATON_TRACESET_H

#include <cstddef>
#include <cstdint>
#include <string>
#include <vector>

namespace smart {
namespace automaton {

struct InterfaceSignal {
    std::string name;  // any SVA expression, e.g. "u0.valid" or "a && b"
    int width = 1;     // the bits the expression has by itself
    // Whether SystemVerilog takes the expression as signed. The values here
    // never are; toSva then makes the comparison unsigned too.
    bool isSigned = false;
    // Whether the expression reads the previous cycle, e.g. "a == $past(b)". Only
    // for 1-bit ones. Its value in the first cycle of a trace does not count.
    bool isHistory = false;
};

// The values of one cycle: for each signal, in order, its 64-bit limbs, low
// limb first. A signal of at most 64 bits is therefore a single entry.
using Step = std::vector<std::uint64_t>;

inline int limbCount(int width) { return (width + 63) / 64; }

class TraceSet {
public:
    // Throws std::invalid_argument on a non-positive width.
    explicit TraceSet(std::vector<InterfaceSignal> signals);

    // Throws std::invalid_argument when a trace is empty or a cycle does not
    // fit the signals.
    void add(bool positive, const std::vector<Step>& steps);

    const std::vector<InterfaceSignal>& signals() const { return signals_; }
    // Index of the signal's low limb within a Step.
    int limbOffset(int signal) const { return offsets_[signal]; }

    struct Trace {
        bool positive;
        std::size_t begin, end;  // cycle indices, half-open
    };
    const std::vector<Trace>& traces() const { return traces_; }

    std::size_t stepCount() const { return first_.size(); }
    // One limb of a signal in every cycle, contiguous.
    const std::vector<std::uint64_t>& column(int limb) const { return columns_[limb]; }
    std::vector<Step> steps(const Trace& trace) const;
    // Whether the cycle opens its trace, i.e. has no previous cycle.
    bool isFirst(std::size_t index) const { return first_[index]; }
    bool isPositive(std::size_t index) const { return positive_[index]; }

private:
    std::vector<InterfaceSignal> signals_;
    std::vector<int> offsets_;
    std::vector<Trace> traces_;
    std::vector<std::vector<std::uint64_t>> columns_;
    std::vector<bool> first_, positive_;
};

}  // namespace automaton
}  // namespace smart

#endif  // SMART_AUTOMATON_TRACESET_H
