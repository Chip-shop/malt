// AutomatonToSva: a learned automaton as SystemVerilog assertions to read,
// prove, or assume.
//
// One state gives invariants. Two states whose second one only remembers that
// a condition held in the previous cycle give `condition |=> property`.
// Anything else gets a small state register and one implication per state.

#ifndef SMART_AUTOMATON_AUTOMATONTOSVA_H
#define SMART_AUTOMATON_AUTOMATONTOSVA_H

#include "SafetyAutomaton.h"

#include <string>
#include <vector>

namespace smart {
namespace automaton {

struct SvaOptions {
    std::string clock = "clk";
    // True while in reset, e.g. "!rst_n". The automaton restarts after it.
    // Empty: it starts in the first cycle and never restarts.
    std::string reset;
    std::string name = "ag";  // prefix of the monitor's names
    // Use no |=> or ##1, only a state register and |->. EBMC's k-induction
    // needs this unless it runs with --buechi.
    bool plain = false;
};

struct Sva {
    std::string monitor;  // module items the properties refer to; often empty
    // Each one the X of `assert property (@(posedge <clock>) X);`. Together
    // they fail on a trace exactly when the automaton rejects it.
    std::vector<std::string> properties;
};

Sva toSva(const std::vector<InterfaceSignal>& signals, const SafetyAutomaton& automaton,
          const SvaOptions& options = {});

// The whole of it as module items, for the end of the module.
std::string toModuleItems(const Sva& sva, const SvaOptions& options = {});

}  // namespace automaton
}  // namespace smart

#endif  // SMART_AUTOMATON_AUTOMATONTOSVA_H
