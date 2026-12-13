#ifndef SMART_SIMGEN_SIMPREP_H
#define SMART_SIMGEN_SIMPREP_H

#include <cstddef>
#include <set>
#include <string>
#include <vector>

namespace smart {
namespace simgen {

enum class SimPrepBackend { Verilator, Icarus };

// Policy when an assertion/assumption/cover has a non-empty action block
// (pass or else statement) or calls a potentially side-effecting function /
// mutates state inside its expression.
enum class SideEffectPolicy {
    Error,        // Fail closed with file:line diagnostic (default).
    WarnAndStrip  // Record diagnostic warning and still strip.
};

struct SimPrepOptions {
    SimPrepBackend backend = SimPrepBackend::Verilator;
    std::string toolPath;  // "verilator" or "iverilog"
    std::vector<std::string> defines;
    std::vector<std::string> includeDirs;
    SideEffectPolicy sideEffectPolicy = SideEffectPolicy::Error;
    // M2: instrument pure, non-deferred immediate `assume (expr)` statements
    // into a 4-state `__smart_assume_ok` shadow monitor wire instead of
    // stripping them. Defaults to false for direct strip-only callers;
    // HarnessOptions enables it by default for simulation.
    bool monitorImmediateAssumes = false;
    // Top module name for elaborating the prepared simulation design to
    // discover exact hierarchical `__smart_assume_ok` monitor instance paths.
    std::string topModule;
};

struct SimPrepResult {
    std::string text;                             // Flat, assertion-stripped/monitored SV text
    std::size_t strippedImmediate = 0;            // Immediate assert/assume/cover stripped
    std::size_t strippedConcurrent = 0;           // Concurrent assert/assume/cover/restrict stripped
    std::size_t monitoredImmediateAssumes = 0;    // Immediate assumes instrumented into __smart_assume_ok
    std::vector<std::string> monitoredModules;    // Modules containing an instrumented __smart_assume_ok
    std::vector<std::string> monitorInstancePaths; // Exact SV hierarchical refs below topModule to __smart_assume_ok
    std::set<std::string> declaredSignals;         // Dotted relative paths of all declared RTL signals below topModule
    std::vector<std::string> unmonitoredAssumes;   // Coverage-gap diagnostics (file:line)
    std::vector<std::string> warnings;            // Non-fatal diagnostics (if any)
    std::string preprocessCommand;                // Native -E command run (empty for CST-only)
};

// Strip side-effect-free assertions/assumptions/covers from SystemVerilog text
// using slang's CST (SyntaxTree + SyntaxRewriter + SyntaxPrinter).
// When `monitorImmediateAssumes` is true, pure non-deferred immediate `assume`
// statements in supported non-generate procedural blocks are instrumented into
// a 4-state `__smart_assume_ok` monitor wire (`1'b1` iff every bit of `expr` is
// known and non-zero; 4-state X/Z detection applies on 4-state simulators such
// as Icarus, while Verilator is 2-state), while unsupported/deferred/generate/
// concurrent assumes are stripped and reported in `unmonitoredAssumes`.
// Rejects syntax errors / parse recovery cleanly (fail-closed with file:line),
// reparses emitted SV to verify validity, and enforces `sideEffectPolicy`.
// Throws std::runtime_error on parse error, reparse error, or rejected side effect.
SimPrepResult stripAssertionsCST(const std::string& svText,
                                 const std::string& virtualName = "sim_input.sv",
                                 SideEffectPolicy sideEffectPolicy = SideEffectPolicy::Error,
                                 bool monitorImmediateAssumes = false,
                                 const std::string& topModule = "");

// Full M1a simulation preparation:
// 1. Preprocess with the target simulator's native `-E` and relative-include
//    flags (`verilator -E -Wno-fatal --relative-includes` or
//    `iverilog -E -g2012 -grelative-include`), preserving tool-specific defines
//    (`VERILATOR` / `__ICARUS__`), user `-D`/`-I`, source order, and
//    compilation-unit boundaries.
// 2. Parse with slang CST, reject parse errors/recovery, strip side-effect-free
//    assertions/assumptions/covers, reparse to verify, and return flat SV text.
// `scratchDir` holds temporary preprocessor outputs (never /tmp).
// Throws std::runtime_error on preprocessor failure, parse error, or side-effect error.
SimPrepResult prepareSimulationDesign(const std::vector<std::string>& designFiles,
                                      const std::string& scratchDir,
                                      const SimPrepOptions& options);

}  // namespace simgen
}  // namespace smart

#endif  // SMART_SIMGEN_SIMPREP_H
