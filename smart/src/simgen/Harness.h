// Harness: generate VCD traces with Verilator by default, with Icarus Verilog
// available as an optional backend (WP3). This is the native C++ replacement
// for the old cocotb-driven flow.
//
// Stimulus semantics are a port of gen_bench.render_sim_py — the frozen
// behavioural spec — not of its code: seed the RNG, draw each `(* anyconst *)`
// register once, hold reset for `reset.cycles`, then per cycle draw every
// driven input and every `(* anyseq *)` register and advance one clock.

#ifndef SMART_SIMGEN_HARNESS_H
#define SMART_SIMGEN_HARNESS_H

#include <map>
#include <optional>
#include <stdexcept>
#include <string>
#include <vector>

#include "SVModule.h"

namespace smart {
namespace simgen {

// Per-signal stimulus override, mirroring gen_bench's `_spec_for`.
// Precedence: values > const > max > full width range.
struct SignalSpec {
    std::optional<long long> constant;
    std::vector<long long> values;
    std::optional<long long> maxValue;
};

// Which simulator generates the traces.
//
// Verilator is the default and what the published results were produced with.
// It is cycle-based and 2-state, which matters more than it sounds: Icarus
// Verilog's event-driven 4-state semantics put x and z into the traces (where
// they then disqualify constraints), and let a design with zero-delay feedback
// spin forever at a single timestamp — s382 and s444, gate-level netlists
// whose CK is driven randomly, hang under Icarus and do not under Verilator.
//
// Icarus stays available: it needs no C++ compile per design and drives
// internal free registers by plain hierarchical assignment.
enum class Simulator { Verilator, Icarus };

// How the stimulus is chosen. Random draws every input independently every
// cycle; Fuzz searches for sequences that reach more states, at the same trace
// count and depth. See Fuzz.h for why depth is not the lever.
enum class TracePolicy { Random, Fuzz };

// A signal the fuzzer scores state diversity over. Ports are read off the
// model; anything else through the generated driver module (see renderDriver).
struct StateSignal {
    std::string name;
    bool isPort = false;
    int width = 1;
};

// A free register that lives inside an instance rather than in the top
// module. `(* anyseq *)` means "drive this like an input" wherever it is
// written; the driver module reaches it by hierarchical reference.
struct HierarchicalFreeReg {
    std::string kind;       // "anyseq" | "anyconst"
    int width = 1;
    std::string reference;  // SV reference below the top: `\lane [0].\u .\r `
    std::string name;       // local name, for looking up an input spec
};

struct FuzzOutcome {
    bool ran = false;
    int iterations = 0;
    int statesSelected = 0;
    int statesSeen = 0;
    int statesRandom = 0;
    int maxValidCycles = 0;
};

struct HarnessOptions {
    Simulator simulator = Simulator::Verilator;
    int cycles = 10;          // trace depth (--cycles)
    int traces = 3;           // number of VCDs (--traces)
    unsigned seed = 42;       // trace i uses seed + i (--seed)
    int firstIndex = 0;       // VCDs are named sim<firstIndex + i>.vcd

    // Overrides keyed by signal name (config `inputs` section).
    std::map<std::string, SignalSpec> inputs;

    // Explicit clock / reset, otherwise guessed from the ModuleInfo.
    std::string clock;
    std::optional<frontend::ResetInfo> reset;

    // Tools; resolved on PATH when left empty.
    std::string iverilog = "iverilog";
    std::string vvp = "vvp";
    std::string verilator = "verilator";

    // --define and --include-dir, passed to the simulator's compile.
    std::vector<std::string> defines;
    std::vector<std::string> includeDirs;

    // What to hash when measuring state diversity. Empty means the top's own
    // variables (ModuleInfo::variables) under the fuzz policy, and outputs and
    // free registers otherwise, where nothing reads the hash.
    std::vector<StateSignal> stateSignals;

    // Free registers inside instances; the top's own are in ModuleInfo.
    std::vector<HierarchicalFreeReg> hierFreeRegs;

    // Elaborated child instances (moduleName, SV reference below top) so
    // runSimulations can aggregate submodule __smart_assume_ok monitors.
    std::vector<std::pair<std::string, std::string>> hierInstances;

    // M2 immediate-assume shadow monitoring: enabled by default in simulation.
    bool monitorImmediateAssumes = true;

    // Hierarchical references below top to `__smart_assume_ok` wires (e.g.
    // "__smart_assume_ok" for top, "u0.__smart_assume_ok" for a child).
    // Populated automatically by runSimulations from SimPrepResult.
    std::vector<std::string> assumeMonitorRefs;

    // Appended to the Verilator driver's names (module, instance, signals and
    // DPI functions) so that none of them occurs in the design; runSimulations
    // picks it with driverTagFor from the design as Verilator preprocesses it. Empty gives smart_harness_drive, smart_drive,
    // smart_frN and smart_stN.
    std::string driverTag;

    TracePolicy policy = TracePolicy::Random;
    int fuzzIterations = 500;

    // A simulation that does not terminate must not hang the run: stimulus
    // that drives a design into a zero-delay loop otherwise spins at 100% CPU
    // forever. 0 disables the limit.
    int simulationTimeoutSeconds = 300;
};

// Render the testbench source. Pure function of (info, options) — no I/O —
// so it can be unit-tested and diffed.
//
// The DUT instance is named after the top module ON PURPOSE: the VCD scope
// name is the instance name, and the trace loader matches signals with
// `scope->name == <top>` (Trace::createSignal / Module::getAllSignals).
std::string renderTestbench(const frontend::ModuleInfo& info,
                            const HarnessOptions& options);

// The Verilator equivalent: a C++ testbench driving the model directly.
// Free registers and internal state go through the driver module below; the
// harness touches only the top's ports and the driver's own signals.
std::string renderVerilatorHarness(const frontend::ModuleInfo& info,
                                   const HarnessOptions& options);

// The SystemVerilog module SMART binds into the top for Verilator: one
// `smart_frN` per free register (top-level first, then hierarchical, the
// order the harness drives them in), copied to the register by hierarchical
// reference in the exported DPI function of its kind: `smart_drive_anyconst`,
// which the harness calls once before the first eval(), and
// `smart_drive_anyseq`, which it calls each cycle before the clock edge,
// where it used to write the registers directly; and one 64-bit
// `smart_stN` per internal state signal. Verilator resolves the references,
// so SMART never spells Verilator's flattened member names beyond
// `<top>__DOT__smart_drive`. Names carry options.driverTag. Empty when there
// is nothing to drive or read.
std::string renderDriver(const frontend::ModuleInfo& info,
                         const HarnessOptions& options);

// The first driver tag ("", "1", "2", ...) whose driver names occur nowhere
// in the given source texts.
std::string driverTagFor(const std::vector<std::string>& sources);

// Bit widths of the values the generated harness consumes, in the order it
// reads them: anyconst registers once, then per cycle the driven ports
// followed by the anyseq registers. The fuzzer needs this to build stimulus
// the harness will accept.
struct DrivenWidths {
    std::vector<int> constant;
    std::vector<int> perCycle;
};
DrivenWidths drivenWidths(const frontend::ModuleInfo& info,
                          const HarnessOptions& options);

struct SimResult {
    std::vector<std::string> vcdPaths;  // one per trace, in seed order
    std::string command;                // last command run, for diagnostics
    FuzzOutcome fuzz;                   // empty unless the fuzz policy ran
    std::size_t monitoredImmediateAssumes = 0;
    std::vector<std::string> unmonitoredAssumes;
};

// Thrown when a tool the harness needs is not on PATH — distinct from a
// simulation that ran and failed, because the two want different answers from
// the user (install something vs. look at your design).
struct MissingToolError : std::runtime_error {
    explicit MissingToolError(const std::string& tool)
        : std::runtime_error(tool + " is not on PATH"), tool(tool) {}
    std::string tool;
};

// Compile and run `options.traces` simulations into
// `<outputDir>/sim<i>.vcd`. Verilator is the default and uses the generated
// C++ harness; Simulator::Icarus instead compiles tb.sv with iverilog/vvp.
// `workDir` holds the generated harness and compiled simulation.
// Throws MissingToolError when a tool is absent, std::runtime_error with the
// tool output when one runs and fails.
SimResult runSimulations(const frontend::ModuleInfo& info,
                         const std::vector<std::string>& designFiles,
                         const std::string& workDir,
                         const std::string& outputDir,
                         const HarnessOptions& options);

}  // namespace simgen
}  // namespace smart

#endif  // SMART_SIMGEN_HARNESS_H
