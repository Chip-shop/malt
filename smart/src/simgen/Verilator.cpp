// The Verilator side of simgen: generate a C++ testbench, build it, run it.
//
// Verilator is the default simulator because it is cycle-based and 2-state.
// Both properties matter here beyond speed: no x/z leaks into the traces to
// disqualify constraints, and a design driven into a zero-delay feedback loop
// settles instead of spinning forever at one timestamp.
//
// The stimulus is the same as the Icarus path's — the semantics are the spec
// (gen_bench.render_sim_py), not the language it is written in.

#include "Harness.h"

#include <algorithm>
#include <sstream>
#include <utility>

namespace smart {
namespace simgen {
namespace {

int effectiveWidth(int width) { return width > 0 ? width : 1; }

// A draw of `width` random bits, as a C++ expression.
std::string randomDraw(int width) {
    const int w = effectiveWidth(width);
    if (w >= 64) return "randomWord()";
    if (w >= 32) return "(randomWord() & ((QData{1} << " + std::to_string(w) + ") - 1))";
    // ::random() yields 31 usable bits; masking below that is exact.
    return "(::random() & ((1u << " + std::to_string(w) + ") - 1u))";
}

// The bound driver's names. Only these are SMART's own; the design's are left
// to Verilator. options.driverTag keeps them apart from the design's names.
std::string driverModule(const HarnessOptions& options) {
    return "smart_harness_drive" + options.driverTag;
}
std::string driverInstance(const HarnessOptions& options) {
    return "smart_drive" + options.driverTag;
}
// The exported DPI functions that copy the driver's signals into the
// design's free registers of one kind: anyconst once, anyseq every cycle.
std::string driverApply(const HarnessOptions& options, const std::string& kind) {
    return driverInstance(options) + "_" + kind;
}
std::string freeRegSignal(const HarnessOptions& options, std::size_t index) {
    return "smart" + options.driverTag + "_fr" + std::to_string(index);
}
std::string stateSignal(const HarnessOptions& options, std::size_t index) {
    return "smart" + options.driverTag + "_st" + std::to_string(index);
}
std::string assumeOkSignal(const HarnessOptions& options) {
    return "smart" + options.driverTag + "_assume_ok";
}
// A driver signal as C++ on the model's root.
std::string driverRef(const std::string& top, const HarnessOptions& options,
                      const std::string& signal) {
    return "top->rootp->" + top + "__DOT__" + driverInstance(options) + "__DOT__" + signal;
}

// The state vector the harness hashes, in order. Explicit signals win; the
// fuzz policy uses the top's own variables, because one output port is far
// too coarse to steer a search. Otherwise nothing reads the hash, and outputs
// plus the free registers' driven values keep it cheap.
bool hashesOutputsOnly(const frontend::ModuleInfo& info, const HarnessOptions& options) {
    return options.stateSignals.empty() &&
           !(options.policy == TracePolicy::Fuzz && !info.variables.empty());
}

std::vector<StateSignal> hashedState(const frontend::ModuleInfo& info,
                                     const HarnessOptions& options) {
    if (!options.stateSignals.empty()) return options.stateSignals;
    std::vector<StateSignal> state;
    if (!hashesOutputsOnly(info, options)) {
        for (const auto& variable : info.variables)
            state.push_back({variable.name, variable.isPort, variable.width});
        return state;
    }
    for (const auto& port : info.ports)
        if (port.dir == "output" && port.width <= 64)
            state.push_back({port.name, true, port.width});
    return state;
}

// Internal (non-port) signals of the hashed state; each gets a smart_stN.
std::vector<StateSignal> internalState(const frontend::ModuleInfo& info,
                                       const HarnessOptions& options) {
    std::vector<StateSignal> internal;
    for (const auto& signal : hashedState(info, options))
        if (!signal.isPort) internal.push_back(signal);
    return internal;
}

// Wrap a drive in "use the scripted value if the stimulus file still has one".
// Falling back to the draw means a short file degrades to random rather than
// silently driving zeros for the rest of the trace.
std::string scripted(const std::string& target, const std::string& randomForm,
                     const std::string& indent) {
    std::ostringstream os;
    os << indent << "{\n"
       << indent << "  bool ok = false;\n"
       << indent << "  const long long v = nextStim(&ok);\n"
       << indent << "  if (ok) " << target << " = v;\n"
       << indent << "  else {\n"
       << randomForm
       << indent << "  }\n"
       << indent << "}\n";
    return os.str();
}

std::string driveLine(const std::string& target, int width,
                      const SignalSpec* spec, const std::string& indent) {
    if (spec != nullptr && !spec->values.empty()) {
        std::ostringstream os;
        os << indent << "{\n"
           << indent << "  static const long long choices[] = {";
        for (std::size_t i = 0; i < spec->values.size(); ++i)
            os << (i ? ", " : "") << spec->values[i];
        os << "};\n"
           << indent << "  " << target << " = choices[::random() % "
           << spec->values.size() << "];\n"
           << indent << "}\n";
        return os.str();
    }
    if (spec != nullptr && spec->constant.has_value())
        return indent + target + " = " + std::to_string(*spec->constant) + ";\n";
    if (spec != nullptr && spec->maxValue.has_value())
        return indent + target + " = ::random() % " +
               std::to_string(*spec->maxValue + 1) + ";\n";
    return indent + target + " = " + randomDraw(width) + ";\n";
}

// Verilator holds a signal wider than 64 bits as VlWide, an array of 32-bit
// words with no assignment from an integer. It is driven word by word, low word
// first, and each word is one stimulus entry (see drivenWidths). A configured
// value is a long long: sign-extended, as an assignment to a narrower signal is.
std::string driveWide(const std::string& target, int width,
                      const SignalSpec* spec, const std::string& indent) {
    std::string value;
    if (spec != nullptr && !spec->values.empty()) {
        value = "std::vector<long long>{";
        for (std::size_t i = 0; i < spec->values.size(); ++i)
            value += (i ? ", " : "") + std::to_string(spec->values[i]);
        value += "}[::random() % " + std::to_string(spec->values.size()) + "]";
    } else if (spec != nullptr && spec->constant.has_value()) {
        value = std::to_string(*spec->constant);
    } else if (spec != nullptr && spec->maxValue.has_value()) {
        value = "::random() % " + std::to_string(*spec->maxValue + 1);
    }
    const int words = (width + 31) / 32;
    std::ostringstream os;
    os << indent << "{\n";
    if (!value.empty()) os << indent << "  const long long value = " << value << ";\n";
    os << indent << "  for (int w = 0; w < " << words << "; ++w) {\n"
       << indent << "    bool ok = false;\n"
       << indent << "    const long long v = nextStim(&ok);\n"
       << indent << "    " << target << "[w] = static_cast<EData>(ok ? v : "
       << (value.empty() ? "static_cast<long long>(randomWord())"
                         : "value >> (w < 2 ? 32 * w : 63)")
       << ");\n"
       << indent << "  }\n";
    if (width % 32 != 0)
        os << indent << "  " << target << "[" << words - 1 << "] &= "
           << ((1u << (width % 32)) - 1u) << "u;\n";
    os << indent << "}\n";
    return os.str();
}

// The code that gives `target` its next value: scripted, configured or random.
std::string drive(const std::string& target, int width, const SignalSpec* spec,
                  const std::string& indent) {
    if (width > 64) return driveWide(target, width, spec, indent);
    return scripted(target, driveLine(target, width, spec, indent + "  "), indent);
}

// One entry per value the harness reads for a signal of this width.
void appendStimulusWidths(std::vector<int>& widths, int width) {
    width = effectiveWidth(width);
    if (width > 64)
        for (; width > 32; width -= 32) widths.push_back(32);
    widths.push_back(width);
}

const SignalSpec* specFor(const HarnessOptions& options, const std::string& name) {
    auto it = options.inputs.find(name);
    return it == options.inputs.end() ? nullptr : &it->second;
}

}  // namespace

DrivenWidths drivenWidths(const frontend::ModuleInfo& info,
                          const HarnessOptions& options) {
    DrivenWidths widths;
    const auto clock = options.clock.empty()
                           ? frontend::guessClock(info)
                           : std::optional<std::string>(options.clock);
    const auto reset = clock ? (options.reset ? options.reset
                                              : frontend::guessReset(info, clock))
                             : std::optional<frontend::ResetInfo>();

    for (const auto& reg : info.freeRegs)
        if (reg.kind == "anyconst") appendStimulusWidths(widths.constant, reg.width);
    for (const auto& reg : options.hierFreeRegs)
        if (reg.kind == "anyconst") appendStimulusWidths(widths.constant, reg.width);

    for (const auto& port : info.inputs()) {
        if (clock && port.name == *clock) continue;
        if (reset && port.name == reset->signal) continue;
        appendStimulusWidths(widths.perCycle, port.width);
    }
    for (const auto& reg : info.freeRegs)
        if (reg.kind == "anyseq") appendStimulusWidths(widths.perCycle, reg.width);
    for (const auto& reg : options.hierFreeRegs)
        if (reg.kind == "anyseq") appendStimulusWidths(widths.perCycle, reg.width);

    return widths;
}

std::string renderDriver(const frontend::ModuleInfo& info,
                         const HarnessOptions& options) {
    struct Reg { std::string reference, kind; int width; };
    std::vector<Reg> regs;
    for (const auto& reg : info.freeRegs)
        regs.push_back({frontend::escapedIdentifier(reg.name), reg.kind, effectiveWidth(reg.width)});
    for (const auto& reg : options.hierFreeRegs)
        regs.push_back({reg.reference, reg.kind, effectiveWidth(reg.width)});
    const auto internal = internalState(info, options);
    const bool hasAssumeMonitor = !options.assumeMonitorRefs.empty();
    if (regs.empty() && internal.empty() && !hasAssumeMonitor) return {};

    // Bound into the top, the driver names the top's scope by the top's own
    // name: IEEE 1800-2017 23.8 resolves `top.x` upwards from the bound
    // instance. It is excluded from the trace, so the VCD is the design's.
    //
    // The harness writes the driver's signals and then calls the exported
    // function of that kind, before eval(), at the points where it used to
    // write the registers themselves: anyconst once, before the design's
    // initial blocks run; anyseq every cycle. A register is written only then,
    // as before, so a design's own initializer is not overwritten later.
    const auto top = frontend::escapedIdentifier(info.top);
    std::ostringstream os;
    os << "// Auto-generated by SMART (simgen/Verilator.cpp) - do not edit.\n"
       << "// Drives free registers and exposes state for the C++ harness.\n"
       << "/*verilator tracing_off*/\n"
       << "module " << driverModule(options) << ";\n";
    for (std::size_t i = 0; i < regs.size(); ++i)
        os << "  logic [" << regs[i].width - 1 << ":0] " << freeRegSignal(options, i)
           << " /*verilator public_flat_rw*/;\n";
    for (std::size_t i = 0; i < internal.size(); ++i)
        os << "  logic [63:0] " << stateSignal(options, i) << " /*verilator public_flat_rw*/;\n";
    if (hasAssumeMonitor)
        os << "  logic " << assumeOkSignal(options) << " /*verilator public_flat_rw*/;\n";
    for (const std::string kind : {"anyconst", "anyseq"}) {
        if (std::none_of(regs.begin(), regs.end(),
                         [&](const Reg& reg) { return reg.kind == kind; }))
            continue;
        const auto function = driverApply(options, kind);
        os << "  export \"DPI-C\" function " << function << ";\n"
           << "  function void " << function << "();\n";
        for (std::size_t i = 0; i < regs.size(); ++i)
            if (regs[i].kind == kind)
                os << "    " << top << "." << regs[i].reference << " = "
                   << freeRegSignal(options, i) << ";\n";
        os << "  endfunction\n";
    }
    for (std::size_t i = 0; i < internal.size(); ++i)
        os << "  assign " << stateSignal(options, i) << " = 64'(" << top << "."
           << frontend::escapedIdentifier(internal[i].name) << ");\n";
    if (hasAssumeMonitor) {
        os << "  assign " << assumeOkSignal(options) << " = (";
        for (std::size_t i = 0; i < options.assumeMonitorRefs.size(); ++i) {
            if (i > 0) os << " && ";
            os << "(" << top << "." << options.assumeMonitorRefs[i] << " === 1'b1)";
        }
        os << ");\n";
    }
    os << "endmodule\n"
       << "/*verilator tracing_on*/\n"
       << "bind " << top << " " << driverModule(options) << " " << driverInstance(options)
       << " ();\n";
    return os.str();
}

std::string driverTagFor(const std::vector<std::string>& sources) {
    for (int n = 0;; ++n) {
        HarnessOptions candidate;
        candidate.driverTag = n == 0 ? "" : std::to_string(n);
        // Prefixes of every driver name: module, instance (and the DPI
        // functions, which extend it), and the signals.
        const std::vector<std::string> names{driverModule(candidate), driverInstance(candidate),
                                             "smart" + candidate.driverTag + "_fr",
                                             "smart" + candidate.driverTag + "_st",
                                             assumeOkSignal(candidate)};
        const bool used = std::any_of(sources.begin(), sources.end(), [&](const auto& text) {
            return std::any_of(names.begin(), names.end(), [&](const auto& name) {
                return text.find(name) != std::string::npos;
            });
        });
        if (!used) return candidate.driverTag;
    }
}

std::string renderVerilatorHarness(const frontend::ModuleInfo& info,
                                   const HarnessOptions& options) {
    const auto clock = options.clock.empty()
                           ? frontend::guessClock(info)
                           : std::optional<std::string>(options.clock);
    const auto reset = clock ? (options.reset ? options.reset
                                              : frontend::guessReset(info, clock))
                             : std::optional<frontend::ResetInfo>();

    const std::string model = "V" + info.top;
    // The root header makes the driver's members a complete type.
    const bool hasDriver = !renderDriver(info, options).empty();
    // Free register i is driven through the driver's smart_fr<i>.
    const auto freeRegTarget = [&](std::size_t index) {
        return driverRef(info.top, options, freeRegSignal(options, index));
    };
    const bool hasFreeRegs = !info.freeRegs.empty() || !options.hierFreeRegs.empty();
    const auto hasKind = [&](const char* kind) {
        const auto of = [&](const auto& reg) { return reg.kind == kind; };
        return std::any_of(info.freeRegs.begin(), info.freeRegs.end(), of) ||
               std::any_of(options.hierFreeRegs.begin(), options.hierFreeRegs.end(), of);
    };
    const bool hasConst = hasKind("anyconst"), hasSeq = hasKind("anyseq");
    const std::size_t hierBase = info.freeRegs.size();

    std::ostringstream os;
    os << "// Auto-generated by SMART (simgen/Verilator.cpp) — do not edit.\n"
       << "// Design: " << info.top
       << "  clock: " << (clock ? *clock : "none (combinational)")
       << "  reset: " << (reset ? reset->signal : "none") << "\n"
       << "#include <verilated.h>\n"
       << "#include <verilated_vcd_c.h>\n"
       << "#include \"" << model << ".h\"\n";
    if (hasDriver) os << "#include \"" << model << "___024root.h\"\n";
    if (hasFreeRegs) os << "#include \"" << model << "__Dpi.h\"\n";
    os << "#include <cstdlib>\n"
       << "#include <fstream>\n"
       << "#include <set>\n"
       << "#include <sstream>\n"
       << "#include <string>\n"
       << "#include <vector>\n\n"
       << "int main(int argc, char** argv) {\n"
       << "    unsigned seed = " << options.seed << ";\n"
       << "    std::string vcdPath = \"dump.vcd\";\n"
       << "    std::string stimPath, statesPath;\n"
       << "    bool dump = true;\n"
       << "    for (int i = 1; i < argc; ++i) {\n"
       << "        const std::string arg = argv[i];\n"
       << "        if (arg.rfind(\"+seed=\", 0) == 0) seed = std::stoul(arg.substr(6));\n"
       << "        else if (arg.rfind(\"+vcd=\", 0) == 0) vcdPath = arg.substr(5);\n"
       << "        else if (arg.rfind(\"+stim=\", 0) == 0) stimPath = arg.substr(6);\n"
       << "        else if (arg.rfind(\"+states=\", 0) == 0) statesPath = arg.substr(8);\n"
       << "        else if (arg == \"+nodump\") dump = false;\n"
       << "    }\n\n"
       // A fuzzing round runs this thousands of times and throws the waveform
       // away; writing one costs more than the simulation. +nodump skips it.
       << "    std::vector<long long> stim;\n"
       << "    std::size_t stimAt = 0;\n"
       << "    if (!stimPath.empty()) {\n"
       << "        std::ifstream in(stimPath);\n"
       << "        std::string line;\n"
       << "        while (std::getline(in, line)) {\n"
       << "            if (line.empty() || line[0] == '#') continue;\n"
       << "            std::istringstream fields(line);\n"
       << "            long long v;\n"
       << "            while (fields >> v) stim.push_back(v);\n"
       << "        }\n"
       << "    }\n"
       // Runs out of stimulus -> fall back to the RNG, so a short or truncated
       // file degrades to the old behaviour instead of driving zeros.
       << "    auto nextStim = [&](bool* ok) -> long long {\n"
       << "        if (stimAt < stim.size()) { *ok = true; return stim[stimAt++]; }\n"
       << "        *ok = false; return 0;\n"
       << "    };\n\n"
       << "    std::set<std::string> statesSeen;\n\n"
       << "    if (dump) Verilated::traceEverOn(true);\n"
       << "    " << model << "* top = new " << model << ";\n"
       << "    VerilatedVcdC* trace = new VerilatedVcdC;\n"
       << "    if (dump) { top->trace(trace, 99); trace->open(vcdPath.c_str()); }\n"
       << "    ::srandom(seed);\n\n";
    if (hasFreeRegs)
        os << "    // The driver's exported functions run in the driver's scope.\n"
           << "    svSetScope(svGetScopeFromName(\"TOP." << info.top << "."
           << driverInstance(options) << "\"));\n\n";
    os
       << "    auto randomWord = [] {\n"
       << "        const auto lo = static_cast<QData>(::random());\n"
       << "        const auto mid = static_cast<QData>(::random());\n"
       << "        return lo | (mid << 31) | (static_cast<QData>(::random() & 3) << 62);\n"
       << "    };\n\n"
       << "    vluint64_t now = 0;\n"
       << "    bool assumeStillOk = true;\n"
       << "    int validCycles = 0;\n";
    if (!options.assumeMonitorRefs.empty()) {
        os << "    auto assumeOkNow = [&]() -> bool {\n"
           << "        return (" << driverRef(info.top, options, assumeOkSignal(options))
           << " == 1);\n"
           << "    };\n";
    } else {
        os << "    auto assumeOkNow = [&]() -> bool { return true; };\n";
    }

    // anyconst: drawn once, before anything runs. These consume the first
    // entries of the stimulus file, so a fuzzer writes them ahead of cycle 0.
    for (std::size_t i = 0; i < info.freeRegs.size(); ++i) {
        const auto& reg = info.freeRegs[i];
        if (reg.kind != "anyconst") continue;
        const auto target = freeRegTarget(i);
        os << drive(target, reg.width, specFor(options, reg.name), "    ");
    }
    for (std::size_t i = 0; i < options.hierFreeRegs.size(); ++i) {
        const auto& reg = options.hierFreeRegs[i];
        if (reg.kind != "anyconst") continue;
        const auto target = freeRegTarget(hierBase + i);
        os << drive(target, reg.width, specFor(options, reg.name), "    ");
    }

    if (hasConst) os << "    " << driverApply(options, "anyconst") << "();\n";

    std::vector<frontend::Port> driven;
    for (const auto& port : info.inputs()) {
        if (clock && port.name == *clock) continue;
        if (reset && port.name == reset->signal) continue;
        driven.push_back(port);
    }

    if (clock) {
        // Settle the model at clock 0 before the first rising edge. Without
        // an evaluated low value, Verilator 5.037 takes the first
        // `clock = 1` eval for no edge and never clocks cycle 0 in, while
        // 5.047 (and the iverilog testbench) count it as a posedge.
        //
        // A cycle is dumped twice: settled with the clock low, which is what
        // SVA samples at the coming edge (this cycle's inputs with the state
        // before the edge), and settled after the edge. Trace picks one of
        // the two; see SamplePoint.
        os << "\n    top->" << *clock << " = 0; top->eval();\n";
        if (reset) {
            os << "    top->" << reset->signal << " = " << reset->active << ";\n"
               << "    for (int i = 0; i < " << reset->cycles << "; ++i) {\n"
               << "        top->eval();\n"
               << "        if (dump) trace->dump(now); now += 5;\n"
               << "        top->" << *clock << " = 1; top->eval();\n"
               << "        if (dump) trace->dump(now); now += 5;\n"
               << "        if (assumeStillOk && !assumeOkNow()) assumeStillOk = false;\n"
               << "        if (assumeStillOk) ++validCycles;\n"
               << "        top->" << *clock << " = 0; top->eval();\n"
               << "    }\n"
               << "    top->" << reset->signal << " = " << (1 - reset->active) << ";\n";
        }
    }

    os << "\n    for (int cycle = 0; cycle < " << options.cycles << "; ++cycle) {\n";
    // Per cycle, in this order: driven ports, then anyseq free registers.
    // The stimulus file is read flat, so this order is its format.
    for (const auto& port : driven)
        os << drive("top->" + port.name, port.width, specFor(options, port.name), "        ");
    for (std::size_t i = 0; i < info.freeRegs.size(); ++i) {
        const auto& reg = info.freeRegs[i];
        if (reg.kind != "anyseq") continue;
        const auto target = freeRegTarget(i);
        os << drive(target, reg.width, specFor(options, reg.name), "        ");
    }
    for (std::size_t i = 0; i < options.hierFreeRegs.size(); ++i) {
        const auto& reg = options.hierFreeRegs[i];
        if (reg.kind != "anyseq") continue;
        const auto target = freeRegTarget(hierBase + i);
        os << drive(target, reg.width, specFor(options, reg.name), "        ");
    }

    if (hasSeq) os << "        " << driverApply(options, "anyseq") << "();\n";

    if (clock) {
        // Sample the M2 assume monitor and fuzz state hash ONLY at the settled
        // rising-edge cycle tick (clk = 1), never on clk = 0. Both clock phases
        // are dumped to VCD so the clock edge toggles (preventing VerilatedVcdC
        // from eliding idle cycles), while Trace::readVCDFile() filters VCDs
        // to the exact same cycle ticks.
        os << "        top->eval();\n"
           << "        if (dump) trace->dump(now);\n"
           << "        now += 5;\n"
           << "        top->" << *clock << " = 1; top->eval();\n"
           << "        if (dump) trace->dump(now);\n"
           << "        now += 5;\n";
    } else {
        os << "        top->eval();\n"
           << "        if (dump) trace->dump(now);\n"
           << "        now += 10;\n";
    }

    os << "        if (assumeStillOk && !assumeOkNow()) assumeStillOk = false;\n"
       << "        if (assumeStillOk) {\n"
       << "            ++validCycles;\n";

    // What the fuzzer scores a sequence by: how many distinct states the run
    // visits within the valid prefix (before the first assume violation).
    // See hashedState for what the vector holds.
    {
        std::vector<std::string> observed;
        std::size_t internal = 0;
        for (const auto& signal : hashedState(info, options))
            observed.push_back(signal.isPort ? "top->" + signal.name
                                             : driverRef(info.top, options,
                                                         stateSignal(options, internal++)));
        if (hashesOutputsOnly(info, options))
            for (std::size_t i = 0; i < info.freeRegs.size(); ++i)
                if (info.freeRegs[i].width <= 64) observed.push_back(freeRegTarget(i));

        if (!observed.empty()) {
            os << "            std::ostringstream state;\n";
            for (std::size_t i = 0; i < observed.size(); ++i)
                os << "            state << " << (i ? "',' << " : "")
                   << "static_cast<long long>(" << observed[i] << ");\n";
            os << "            statesSeen.insert(state.str());\n";
        }
    }

    os << "        }\n";
    if (clock) {
        os << "        top->" << *clock << " = 0; top->eval();\n";
    }

    os << "    }\n\n"
       << "    if (!statesPath.empty()) {\n"
       << "        std::ofstream out(statesPath);\n"
       << "        out << \"valid_cycles \" << validCycles << \"\\n\";\n"
       << "        out << statesSeen.size() << \"\\n\";\n"
       << "        for (const auto& s : statesSeen) out << s << \"\\n\";\n"
       << "    }\n"
       << "    if (dump) trace->close();\n"
       << "    top->final();\n"
       << "    delete top;\n"
       << "    delete trace;\n"
       << "    return 0;\n"
       << "}\n";

    return os.str();
}

}  // namespace simgen
}  // namespace smart
