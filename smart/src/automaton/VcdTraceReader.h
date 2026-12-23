// VcdTraceReader: chosen nets of a waveform as the cycles of a word-level
// trace, for the automaton learner.
//
// It reads both kinds of trace the learner needs with the same meaning of a
// cycle, the values SVA samples: the Verilator harness's waveforms just before
// each rising clock edge, and EBMC's counterexamples at every time stamp.

#ifndef SMART_AUTOMATON_VCDTRACEREADER_H
#define SMART_AUTOMATON_VCDTRACEREADER_H

#include "TraceSet.h"

#include <memory>
#include <string>
#include <vector>

class VCDFile;

namespace smart {
namespace automaton {

// `width` bits of a net from bit `lsb` up, counted from its low end.
struct VcdSlice {
    std::string net;  // full path below the simulator's wrapper, "top.u0.data"
    int width = 1;
    int lsb = 0;
};

struct VcdSampling {
    // Sample just before each rising edge of this net (SamplePoint::PreEdge).
    // Empty: every time stamp is a cycle, as in EBMC's traces.
    std::string clock;
    // Cycles in reset are not part of the trace: it starts after the reset and
    // ends if the reset returns. Empty: no reset.
    std::string reset;
    bool resetActiveHigh = false;
};

class VcdTraceReader {
public:
    // Throws std::runtime_error when the file cannot be parsed.
    explicit VcdTraceReader(const std::string& path);
    ~VcdTraceReader();

    bool has(const std::string& net) const;

    // The trace ends before the first cycle with an unknown bit in a slice, so
    // it may be empty. Throws std::runtime_error naming a net that the file
    // does not have, and for a slice that reaches beyond its net.
    std::vector<Step> read(const std::vector<VcdSlice>& slices,
                           const VcdSampling& sampling = {}) const;

private:
    struct Net;
    const Net& find(const std::string& net) const;

    std::unique_ptr<VCDFile> file_;
    std::vector<Net> nets_;  // by name
};

}  // namespace automaton
}  // namespace smart

#endif  // SMART_AUTOMATON_VCDTRACEREADER_H
