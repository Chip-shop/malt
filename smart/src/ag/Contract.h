// Contract: what one child of a design and the rest of the design promise each
// other about the child's ports, as a conjunction of learned automata.
//
// A fact about the inputs is owed by the environment, one about the outputs by
// the child. Each is proved with the other side cut away, given the others, by
// McMillan's rule for circular assumptions: up to the previous cycle every fact
// may be used, in the current one only facts of a larger hop. A fact therefore
// never rests on itself.

#ifndef SMART_AG_CONTRACT_H
#define SMART_AG_CONTRACT_H

#include "ModelChecker.h"
#include "SafetyAutomaton.h"
#include "SvaExpr.h"
#include "TraceSet.h"

#include <string>
#include <utility>
#include <vector>

namespace smart {
namespace ag {

// A port of the child, or a part of one that has a type of its own.
struct Signal {
    std::string port;   // "data_i"
    std::string name;   // "data_i[1].last"
    int width = 1;
    int lsb = 0;
    bool output = false;
    bool isSigned = false;  // as the port declares it; the values here never are
};

struct Interface {
    std::string child;  // "top.u0.fifo"
    std::vector<Signal> signals;

    std::string net(const Signal& signal) const { return child + "." + signal.port; }
    // The nets of the ports on one side, each once.
    std::vector<std::string> nets(bool output) const;
};

// An automaton over some signals and their values in the previous cycle: with n
// signals, the automaton's signal i + n is the previous value of its signal i.
// In the first cycle after a reset that is 0. After those come the truth values
// of some expressions over them.
struct Fact {
    bool output = false;  // whether the child owes it
    int hop = 0;
    std::vector<int> alphabet;  // indices of signals, increasing
    std::vector<egraph::TermPtr> predicates;  // that do not look back themselves
    automaton::SafetyAutomaton automaton;
    std::vector<std::string> cuts;  // of the proof
    int depth = 0;                  // of its k-induction; 0: IC3
};

// What the automaton of a fact over these signals and predicates reads.
std::vector<automaton::InterfaceSignal> automatonSignals(
    const Interface& interface, const std::vector<int>& alphabet,
    const std::vector<egraph::TermPtr>& predicates = {});

using Trace = std::vector<automaton::Step>;  // over all signals of the interface

// The part of a trace that a fact over these signals and predicates sees.
std::vector<automaton::Step> project(const Interface& interface, const Trace& trace,
                                     const std::vector<int>& alphabet,
                                     const std::vector<egraph::TermPtr>& predicates = {});

// Names below the top, for the module this file writes.
extern const char* const kMonitorInstance;
std::string obligationName(std::size_t fact);  // "fact0"
extern const char* const kContractName;        // all facts, now

std::string probeName(std::size_t signal);     // "s0": the signal's value

// A module bound into the top that evaluates the facts from the child's ports,
// with one assertion for each fact's obligation and one for the contract. With
// `assume`, the contract is an assumption instead and the obligations are left
// out: the file for checking the goal. `frozen` signals are assumed to have the
// given value, which is for choosing counterexamples, not for proofs.
using Frozen = std::vector<std::pair<int, automaton::Step>>;
std::string monitorSource(const Design& design, const Interface& interface,
                          const std::vector<Fact>& facts, bool assume, const Frozen& frozen = {});

// The fact as SVA properties over the child's own port names. $past(x) stands
// for the previous value.
std::vector<std::string> readable(const Interface& interface, const Fact& fact, bool resets,
                                  std::string* monitor = nullptr);

// A Crisp task that proves the goal from the facts, without this program.
// `depth` is the goal's proof: k-induction, or IC3 if 0.
std::string certificate(const Design& design, const Interface& interface,
                        const std::vector<Fact>& facts, const std::string& monitorFile,
                        const std::string& goal, int depth);

}  // namespace ag
}  // namespace smart

#endif  // SMART_AG_CONTRACT_H
