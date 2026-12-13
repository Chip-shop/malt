// Unit and integration tests for MALT Step 3:
//   Part A: Temporal sampling contract (settled clock-edge VCD sampling +
//           per-trace boundaries in SyGuSGenerater).
//   Part B: M2 immediate-assume shadow monitor (__smart_assume_ok) +
//           unified valid-prefix cutoff across Trace, Fuzz, and SyGuS.

#include "Blocks.h"
#include "Fuzz.h"
#include "Harness.h"
#include "Module.h"
#include "SimPrep.h"
#include "SlangFrontend.h"
#include "SyGuSGenerater.h"
#include "Trace.h"

#include <algorithm>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <memory>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

#include <unistd.h>

namespace {

namespace fs = std::filesystem;
using smart::simgen::FuzzInput;
using smart::simgen::HarnessOptions;
using smart::simgen::SideEffectPolicy;
using smart::simgen::Simulator;
using smart::simgen::TracePolicy;

int failures = 0;

void check(bool condition, const std::string& what) {
    if (condition) {
        std::cout << "ok  " << what << "\n";
    } else {
        std::cout << "FAIL " << what << "\n";
        ++failures;
    }
}

bool contains(const std::string& text, const std::string& part) {
    return text.find(part) != std::string::npos;
}

bool onPath(const std::string& tool) {
    return std::system(("command -v " + tool + " >/dev/null 2>&1").c_str()) == 0;
}

void writeFile(const fs::path& path, const std::string& content) {
    fs::create_directories(path.parent_path());
    std::ofstream out(path);
    if (!out) throw std::runtime_error("cannot write " + path.string());
    out << content;
}

std::string readFile(const fs::path& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot read " + path.string());
    std::ostringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

std::size_t countOccurrences(const std::string& text, const std::string& needle) {
    std::size_t count = 0;
    for (std::size_t pos = text.find(needle); pos != std::string::npos;
         pos = text.find(needle, pos + needle.size())) {
        ++count;
    }
    return count;
}

Value* makeBoolValue(bool v) {
    VCDValue vcd(v ? VCDBit::VCD_1 : VCDBit::VCD_0);
    return new Value(&vcd, 1);
}

// ---------------------------------------------------------------------------
// Part A.1: Per-trace boundaries in SyGuSGenerater
// ---------------------------------------------------------------------------
void testCrossTraceBoundary(const fs::path& root) {
    // Two independent traces:
    //   Trace 0: cycle 0: (a=0, b=0), cycle 1: (a=1, b=0)
    //   Trace 1: cycle 0: (a=0, b=1), cycle 1: (a=0, b=0)
    // Within each trace, a=1 is NEVER followed by b=1.
    // Before Step 3, flat concatenation paired Trace 0 cycle 1 (a=1, b=0) with
    // Trace 1 cycle 0 (a=0, b=1), creating a spurious `(inv true false false true)`
    // positive constraint!
    Signal sigA{"top", "a", SignalType::BOOLEAN, 0, 0};
    Signal sigB{"top", "b", SignalType::BOOLEAN, 0, 0};
    std::vector<Signal> sigs{sigA, sigB};

    std::vector<std::unique_ptr<Value>> owned;
    auto own = [&](bool v) {
        owned.emplace_back(makeBoolValue(v));
        return owned.back().get();
    };

    SyGuSGenerater gen;
    gen.setSignals(&sigs);
    // Trace 0
    gen.addConstraints({{own(false), own(true)}, {own(false), own(false)}}, true);
    // Trace 1
    gen.addConstraints({{own(false), own(false)}, {own(true), own(false)}}, true);

    const auto slPath = root / "cross_trace.sl";
    (void)gen.printLTLSygusPath(slPath.string(), 1);
    const std::string sl = readFile(slPath);

    // Exactly 2 within-trace ##1 transitions:
    //   Trace 0 (0->1): (inv false false true false)
    //   Trace 1 (0->1): (inv false true false false)
    // And ZERO cross-trace transition (inv true false false true)!
    check(contains(sl, "(constraint (=(inv false false true false ) true))"),
          "LTL ##1 keeps within-trace transition for trace 0");
    check(contains(sl, "(constraint (=(inv false true false false ) true))"),
          "LTL ##1 keeps within-trace transition for trace 1");
    check(!contains(sl, "(constraint (=(inv true false false true ) true))"),
          "LTL ##1 never synthesizes a cross-trace constraint from trace 0 end to trace 1 start");
    check(countOccurrences(sl, ") true))") == 2,
          "two 2-cycle traces emit exactly 2 LTL ##1 positive constraints, not 3");

    // v2-P2b: Nonempty trace whose endpoints are all X/undefined has ZERO
    // usable positive examples at latency 1 (must not reach cvc5).
    {
        SyGuSGenerater xGen;
        xGen.setSignals(&sigs);
        std::unique_ptr<Value> xA0(Value::makeXValue(SignalType::BOOLEAN, 1));
        std::unique_ptr<Value> xA1(Value::makeXValue(SignalType::BOOLEAN, 1));
        std::unique_ptr<Value> xB0(Value::makeXValue(SignalType::BOOLEAN, 1));
        std::unique_ptr<Value> xB1(Value::makeXValue(SignalType::BOOLEAN, 1));
        xGen.addConstraints({{xA0.get(), xA1.get()}, {xB0.get(), xB1.get()}}, true);
        check(!xGen.hasUsablePositiveExamples(1),
              "v2-P2b nonempty all-X trace reports hasUsablePositiveExamples(1) == false");
    }
}

// ---------------------------------------------------------------------------
// Part A.2: Dual-edge VCD sampling & clk=0 glitch immunity in Trace
// ---------------------------------------------------------------------------
void testDualEdgeVcdAndGlitchImmunity(const fs::path& root) {
    // Icarus-shaped dual-edge VCD:
    //   #0: clk=0, x=0, __smart_assume_ok=0  (pre-posedge low + glitch -> SKIP)
    //   #1: clk=1, x=1, __smart_assume_ok=1  (cycle 0 posedge -> KEEP)
    //   #2: clk=0, x=0, __smart_assume_ok=0  (falling-edge glitch -> SKIP)
    //   #3: clk=1, x=0, __smart_assume_ok=1  (cycle 1 posedge -> KEEP)
    //   #4: clk=0, x=1, __smart_assume_ok=0  (falling-edge glitch -> SKIP)
    //   #5: clk=1, x=1, __smart_assume_ok=1  (cycle 2 posedge -> KEEP)
    const char* kDualEdgeVcd = R"(
$timescale 1ns $end
$scope module tb $end
 $scope module top $end
  $var wire 1 ! clk $end
  $var wire 1 " x $end
  $var wire 1 # __smart_assume_ok $end
  $var reg  1 $ __smart_assume_site_0 $end
 $upscope $end
$upscope $end
$enddefinitions $end
#0
0!
0"
0#
0$
#1
1!
1"
1#
1$
#2
0!
0"
0#
0$
#3
1!
0"
1#
1$
#4
0!
1"
0#
0$
#5
1!
1"
1#
1$
)";
    const auto vcdPath = root / "dual_edge.vcd";
    writeFile(vcdPath, kDualEdgeVcd);

    Trace tr(TraceType::SIM, vcdPath.string(), "", "", "clk");
    check(tr.getTotalCycles() == 3, "dual-edge VCD samples exactly 3 rising-edge cycle ticks");
    check(tr.getValidCycles() == 3 && !tr.hadAssumeViolation(),
          "clk=0 __smart_assume_ok=0 glitches do NOT falsely truncate valid cycles");

    auto* sigs = tr.getAllSignals("top");
    std::vector<std::string> names;
    for (const auto& s : *sigs) names.push_back(s.name);
    std::sort(names.begin(), names.end());
    check(names == std::vector<std::string>({"clk", "x"}),
          "monitor signals __smart_assume_ok and __smart_assume_site_0 are excluded from Trace signals");

    auto sigXIt = std::find_if(sigs->begin(), sigs->end(),
                               [](const Signal& s) { return s.name == "x"; });
    check(sigXIt != sigs->end(), "signal x is present in Trace");
    if (sigXIt != sigs->end()) {
        auto* xVals = tr.getSignalValue(*sigXIt);
        check(xVals->size() == 3 &&
                  (*xVals)[0]->toSyGusString() == "true" &&
                  (*xVals)[1]->toSyGusString() == "false" &&
                  (*xVals)[2]->toSyGusString() == "true",
              "Trace records exact settled posedge values (1, 0, 1) skipping clk=0 deltas");
    }
    delete sigs;
}

// ---------------------------------------------------------------------------
// Part B.1: SimPrep M2 CST instrumentation unit tests
// ---------------------------------------------------------------------------
void testSimPrepM2CST() {
    const std::string src = R"sv(
module m(input logic clk, input logic en, input logic a, input logic b, output logic y);
  // Concurrent assume -> stripped + reported as unmonitored coverage gap
  p_conc: assume property (@(posedge clk) a |-> b);

  initial begin
    assume (a);
  end

  always_comb assume (a || b);

  always @(*) if (en) assume (b);

  always_ff @(posedge clk) begin
    if (en) lbl_seq: assume (a == b); else y <= a;
    assume #0 (a);
    assume ($past(a));
  end
endmodule
)sv";

    const auto res = smart::simgen::stripAssertionsCST(src, "m2.sv", SideEffectPolicy::Error,
                                                       /*monitorImmediateAssumes=*/true);
    check(res.monitoredImmediateAssumes == 4,
          "M2 instruments all 4 pure non-deferred immediate assumes (initial, 2 comb, 1 seq)");
    check(res.monitoredModules == std::vector<std::string>({"m"}),
          "M2 records module 'm' in monitoredModules");
    check(res.unmonitoredAssumes.size() == 3,
          "M2 reports 3 unmonitored coverage gaps (concurrent, deferred #0, formal-only $past)");
    check(contains(res.text, "wire __smart_assume_ok =") &&
              contains(res.text, "=== 1'b1") &&
              contains(res.text, "!== 1'bx"),
          "M2 emits 4-state __smart_assume_ok shadow monitor wire");
    check(contains(res.text, "lbl_seq: begin if"),
          "M2 preserves statement labels on instrumented assumes");

    // Collision fail-closed check (with assume)
    const std::string colliding = R"sv(
module bad(input logic a);
  wire __smart_assume_ok = 1'b1;
  always_comb assume (a);
endmodule
)sv";
    bool threw = false;
    try {
        (void)smart::simgen::stripAssertionsCST(colliding, "collide.sv",
                                                SideEffectPolicy::Error, true);
    } catch (const std::exception& e) {
        threw = contains(e.what(), "__smart_assume_");
    }
    check(threw, "M2 fails closed if design already defines reserved __smart_assume_* name");

    // P2-4: Unconditional reserved-name collision check even with ZERO assumes
    const std::string collidingNoAssume = R"sv(
module bad_no_assume(input logic a, output logic y);
  wire __smart_assume_ok = 1'b0;
  assign y = a & __smart_assume_ok;
endmodule
)sv";
    bool threwNoAssume = false;
    try {
        (void)smart::simgen::stripAssertionsCST(collidingNoAssume, "collide_zero.sv",
                                                SideEffectPolicy::Error, true);
    } catch (const std::exception& e) {
        threwNoAssume = contains(e.what(), "__smart_assume_ok");
    }
    check(threwNoAssume,
          "P2-4 M2 fails closed unconditionally on reserved __smart_assume_ok even with 0 assumes");

    // P1-3: Assumes inside generate blocks (if-generate and for-generate) are
    // stripped and reported as unmonitoredAssumes rather than allocated a
    // module-scope flag.
    const std::string genSrc = R"sv(
module gen_mod(input logic [1:0] a, output logic y);
  if (0) begin : g_off
    always_comb assume (1'b0);
  end
  for (genvar i = 0; i < 2; i = i + 1) begin : g_loop
    always_comb assume (a[i]);
  end
  assign y = &a;
endmodule
)sv";
    const auto genRes = smart::simgen::stripAssertionsCST(genSrc, "gen.sv",
                                                          SideEffectPolicy::Error, true);
    check(genRes.monitoredImmediateAssumes == 0 && genRes.monitoredModules.empty() &&
              genRes.unmonitoredAssumes.size() == 2 &&
              !contains(genRes.text, "__smart_assume_ok"),
          "P1-3 generates: if(0) and generate-for assumes reported as unmonitoredAssumes");
}

// ---------------------------------------------------------------------------
// P2-4: Verilator internal __V* exclusion in Trace
// ---------------------------------------------------------------------------
void testVerilatorInternalSignalExclusion(const fs::path& root) {
    const char* kVcdWithInternals = R"(
$timescale 1ps $end
$scope module TOP $end
 $scope module top $end
  $var wire 1 ! clk $end
  $var wire 1 " a $end
  $var wire 1 # __Vcellinp__top__a $end
  $var wire 1 $ __Vclklast__TOP__clk $end
  $var wire 1 % __smart_assume_ok $end
  $var wire 1 & __VALUE $end
 $upscope $end
$upscope $end
$enddefinitions $end
#0
1!
1"
1#
0$
1%
1&
#5
0!
)";
    const auto vcdPath = root / "verilator_internals.vcd";
    writeFile(vcdPath, kVcdWithInternals);
    Trace tr(TraceType::SIM, vcdPath.string(), "", "", "clk", "top");
    auto* sigs = tr.getAllSignals("top");
    std::vector<std::string> names;
    for (const auto& s : *sigs) names.push_back(s.name);
    std::sort(names.begin(), names.end());
    check(names == std::vector<std::string>({"__VALUE", "a", "clk"}),
          "v2-P2a Trace preserves user RTL __VALUE while excluding __Vclklast/__Vcellinp and __smart_assume_ok");
    delete sigs;

    // v3-P2: Lowercase user RTL signal `__Vvalid` alongside Verilator internal
    // `__Vclklast__TOP__clk` exercised through BOTH Module (SIM with
    // declaredSignals) and TraceType::SMT (which must never drop `__V*`).
    const char* kLowercaseUserVcd = R"(
$timescale 1ps $end
$scope module TOP $end
 $scope module top $end
  $var wire 1 ! clk $end
  $var wire 1 " __Vvalid $end
  $var wire 1 # __Vclklast__TOP__clk $end
  $var wire 1 $ __smart_assume_ok $end
 $upscope $end
$upscope $end
$enddefinitions $end
#0
1!
1"
0#
1$
#5
0!
)";
    const auto lcVcd = root / "lowercase_user_v.vcd";
    writeFile(lcVcd, kLowercaseUserVcd);

    Module simMod("top", false);
    simMod.setClock("clk");
    simMod.setTopScope("top");
    simMod.setDeclaredSignals({"clk", "__Vvalid"});
    simMod.addTrace(TraceType::SIM, lcVcd.string());
    auto* simSigs = simMod.getAllSignals();
    std::vector<std::string> simNames;
    for (const auto& s : *simSigs) simNames.push_back(s.name);
    std::sort(simNames.begin(), simNames.end());
    check(simNames == std::vector<std::string>({"__Vvalid", "clk"}),
          "v3-P2 Module (SIM) with declaredSignals preserves lowercase __Vvalid and excludes __Vclklast");
    delete simSigs;

    Module smtMod("top", false);
    smtMod.setTopScope("top");
    smtMod.addTrace(TraceType::SMT, lcVcd.string());
    auto* smtSigs = smtMod.getAllSignals();
    std::vector<std::string> smtNames;
    for (const auto& s : *smtSigs) smtNames.push_back(s.name);
    std::sort(smtNames.begin(), smtNames.end());
    check(std::find(smtNames.begin(), smtNames.end(), "__Vvalid") != smtNames.end() &&
              std::find(smtNames.begin(), smtNames.end(), "__smart_assume_ok") == smtNames.end(),
          "v3-P2 Module (SMT) never drops __V* user signals while still excluding __smart_assume_ok");
    delete smtSigs;

    // v5-P2: Prepared-design declaredSignals from SimPrep (including active
    // named generate blocks) wired into Blocks::candidateVariables with exact
    // qualified matching: distinct top (`__Vtop`), child (`u0.__Vchild`), and
    // active named generate block (`g.__Vgen`) all survive, while Verilator
    // internals (`__Vclklast__TOP__clk`, `u0.__Vclklast__TOP__clk`) and an
    // undeclared `u0.__Vtop` (testing exact qualified matching!) are excluded.
    const auto v5Dir = root / "v5_p2_blocks";
    const std::string v5Sv = R"sv(
module vvalid_child(input logic clk, input logic a, output logic q);
  logic __Vchild;
  always @(posedge clk) begin
    __Vchild <= a;
    q <= __Vchild;
  end
endmodule
module vvalid_top(input logic clk, input logic a, output logic y);
  logic __Vtop;
  always @(posedge clk) __Vtop <= a;
  if (1) begin : g
    wire __Vgen = a;
  end
  vvalid_child u0(.clk(clk), .a(__Vtop), .q(y));
endmodule
)sv";
    const auto prepRes = smart::simgen::stripAssertionsCST(
        v5Sv, "vvalid_hier.sv", SideEffectPolicy::Error, true, "vvalid_top");
    std::set<std::string> flatDeclared;
    for (const auto& sig : prepRes.declaredSignals) {
        if (sig.find('.') == std::string::npos) flatDeclared.insert(sig);
    }

    const char* kHierLowerVcd = R"(
$timescale 1ps $end
$scope module TOP $end
 $scope module vvalid_top $end
  $var wire 1 ! clk $end
  $var wire 1 " a $end
  $var wire 1 # y $end
  $var wire 1 $ __Vtop $end
  $var wire 1 % __Vclklast__TOP__clk $end
  $var wire 1 & __smart_assume_ok $end
  $scope module g $end
   $var wire 1 ' __Vgen $end
  $upscope $end
  $scope module u0 $end
   $var wire 1 ( clk $end
   $var wire 1 ) a $end
   $var wire 1 * q $end
   $var wire 1 + __Vchild $end
   $var wire 1 , __Vtop $end
   $var wire 1 - __Vclklast__TOP__clk $end
  $upscope $end
 $upscope $end
$upscope $end
$enddefinitions $end
#0
1!
1"
0#
1$
0%
1&
1'
1(
1)
0*
1+
0,
0-
#5
0!
0(
)";
    const auto simDir = v5Dir / "sim_results";
    writeFile(simDir / "sim1.vcd", kHierLowerVcd);

    const auto flatCand =
        smart::pipeline::candidateVariables("vvalid_top", simDir.string(), false, flatDeclared);
    check(std::find(flatCand.names.begin(), flatCand.names.end(), "__Vtop") !=
                  flatCand.names.end() &&
              std::find(flatCand.names.begin(), flatCand.names.end(), "__Vclklast__TOP__clk") ==
                  flatCand.names.end(),
          "v5-P2 flat Blocks::candidateVariables preserves prepared-design __Vtop and excludes __Vclklast");

    const auto hierCand = smart::pipeline::candidateVariables(
        "vvalid_top", simDir.string(), true, prepRes.declaredSignals);
    check(std::find(hierCand.names.begin(), hierCand.names.end(), "__Vtop") !=
                  hierCand.names.end() &&
              std::find(hierCand.names.begin(), hierCand.names.end(), "u0.__Vchild") !=
                  hierCand.names.end() &&
              std::find(hierCand.names.begin(), hierCand.names.end(), "g.__Vgen") !=
                  hierCand.names.end() &&
              std::find(hierCand.names.begin(), hierCand.names.end(), "u0.__Vtop") ==
                  hierCand.names.end() &&
              std::find(hierCand.names.begin(), hierCand.names.end(), "__Vclklast__TOP__clk") ==
                  hierCand.names.end() &&
              std::find(hierCand.names.begin(), hierCand.names.end(),
                        "u0.__Vclklast__TOP__clk") == hierCand.names.end(),
          "v5-P2 hierarchical Blocks::candidateVariables preserves __Vtop, u0.__Vchild, g.__Vgen and excludes undeclared u0.__Vtop and __Vclklast");
}

// ---------------------------------------------------------------------------
// Part B.2–B.6: Live Verilator + Icarus end-to-end M2 tests
// ---------------------------------------------------------------------------
void testLiveVerilatorM2Suite(const fs::path& root) {
    // (B2) Passing immediate assume -> full trace preserved, single-edge VCD
    {
        const auto dir = root / "m2_pass";
        const auto srcPath = dir / "pass_top.sv";
        writeFile(srcPath, R"sv(
module pass_top(input logic clk, input logic a, output logic [3:0] cnt);
  initial cnt = 4'd0;
  always @(posedge clk) begin
    assume (a == 1'b1);
    cnt <= cnt + 4'd1;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "pass_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 4, "cnt"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.cycles = 5;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        check(sim.monitoredImmediateAssumes == 1 && sim.vcdPaths.size() == 1,
              "B2 passing assume simulates under Verilator");
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk");
        check(tr.getTotalCycles() == 5 && tr.getValidCycles() == 5 && !tr.hadAssumeViolation(),
              "B2 passing assume preserves all 5 single-edge cycle ticks");
    }

    // (B3) Mid-trace immediate assume violation -> exact same cutoff (validCycles == 3)
    // across Trace, Fuzz (+states=), and SyGuSGenerater!
    {
        const auto dir = root / "m2_mid";
        const auto srcPath = dir / "mid_top.sv";
        // cnt starts at 0.
        // Cycle 0 posedge: cnt==0 (<3 ok), cnt <= 1
        // Cycle 1 posedge: cnt==1 (<3 ok), cnt <= 2
        // Cycle 2 posedge: cnt==2 (<3 ok), cnt <= 3
        // Cycle 3 posedge: cnt==3 (VIOLATION -> __smart_assume_site_0 <= 0), cnt <= 4
        // Cycle 4 posedge: cnt==4 (still violated)
        writeFile(srcPath, R"sv(
module mid_top(input logic clk, input logic din, output logic [3:0] cnt);
  initial cnt = 4'd0;
  always @(posedge clk) begin
    assume (cnt < 4'd3);
    cnt <= cnt + 4'd1;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "mid_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "din"}, {"output", 4, "cnt"}};
        info.variables = {{"cnt", 4, true}};

        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.policy = TracePolicy::Fuzz;
        opts.fuzzIterations = 6;
        opts.cycles = 6;
        opts.traces = 1;
        opts.clock = "clk";
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        check(sim.vcdPaths.size() == 1 && sim.fuzz.ran,
              "B3 mid-trace assume violation simulates with Verilator + Fuzz");
        check(sim.fuzz.maxValidCycles == 3 && sim.fuzz.statesSelected == 3,
              "B3 Fuzz scores ONLY the 3 valid-prefix cycles (valid_cycles=3, states=3)");

        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk");
        check(tr.getTotalCycles() == 6 && tr.getValidCycles() == 3 && tr.hadAssumeViolation(),
              "B3 Trace truncates to exact same valid prefix (validCycles=3 of 6)");

        // Feed Trace into SyGuSGenerater and verify SyGuS trains ONLY on the 3 valid cycles.
        auto* sigs = tr.getAllSignals("mid_top");
        std::sort(sigs->begin(), sigs->end());
        auto* c = tr.getConstraints(sigs);
        SyGuSGenerater gen;
        gen.setSignals(sigs);
        gen.addConstraints(*c, true);
        const auto sl0 = dir / "mid_lat0.sl";
        const auto sl1 = dir / "mid_lat1.sl";
        (void)gen.printSysgusPath(sl0.string());
        (void)gen.printLTLSygusPath(sl1.string(), 1);
        check(countOccurrences(readFile(sl0), ") true))") == 3,
              "B3 SyGuS (latency 0) trains on exact 3 valid-prefix cycles");
        check(countOccurrences(readFile(sl1), ") true))") == 2,
              "B3 SyGuS (latency 1) trains on exact 2 valid-prefix transitions");
        delete c;
        delete sigs;
    }

    // (B4) Cycle-0 immediate assume violation -> clean 0 valid cycles, zero crash
    {
        const auto dir = root / "m2_cycle0";
        const auto srcPath = dir / "zero_top.sv";
        writeFile(srcPath, R"sv(
module zero_top(input logic clk, input logic a, output logic y);
  initial assume (1'b0);
  always_comb begin
    y = a;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "zero_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 1, "y"}};
        info.variables = {{"y", 1, true}};

        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.policy = TracePolicy::Fuzz;
        opts.fuzzIterations = 4;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 0;  // Violates assume(a == 1'b1) on cycle 0!
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        check(sim.vcdPaths.size() == 1, "B4 cycle-0 assume violation simulates cleanly");
        check(sim.fuzz.maxValidCycles == 0 && sim.fuzz.statesSelected == 0,
              "B4 Fuzz reports 0 valid cycles and 0 states on cycle-0 violation");

        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk");
        check(tr.getValidCycles() == 0 && tr.hadAssumeViolation(),
              "B4 Trace reports 0 valid cycles on cycle-0 violation");

        auto* sigs = tr.getAllSignals("zero_top");
        check(sigs->size() == 3, "B4 Trace::getAllSignals still returns all 3 design signals");
        auto* c = tr.getConstraints(sigs);
        SyGuSGenerater gen;
        gen.setSignals(sigs);
        gen.addConstraints(*c, true);
        // Add a negative state to ensure printLTLSygusPath handles 0 positive + 1 negative cleanly.
        std::vector<std::unique_ptr<Value>> negOwned;
        std::vector<std::vector<Value*>> negC;
        for (std::size_t i = 0; i < sigs->size(); ++i) {
            negOwned.emplace_back(makeBoolValue(false));
            negC.push_back({negOwned.back().get()});
        }
        gen.addConstraints(negC, false);
        const auto sl0 = dir / "zero_lat0.sl";
        const auto sl1 = dir / "zero_lat1.sl";
        (void)gen.printSysgusPath(sl0.string());
        (void)gen.printLTLSygusPath(sl1.string(), 1);
        check(countOccurrences(readFile(sl0), ") true))") == 0 &&
                  countOccurrences(readFile(sl1), ") true))") == 0,
              "B4 SyGuS handles 0 valid cycles cleanly for latency 0 and latency 1 without crashing");
        delete c;
        delete sigs;
    }

    // (B6) Half-cycle combinational glitch during clk=0 under Verilator
    {
        const auto dir = root / "m2_glitch_verilator";
        const auto srcPath = dir / "glitch_top.sv";
        writeFile(srcPath, R"sv(
module glitch_top(input logic clk, input logic a, output logic y);
  wire glitchy = clk ? 1'b1 : 1'b0;
  always_comb begin
    assume (glitchy == 1'b1);
    y = a;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "glitch_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 1, "y"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk");
        check(tr.getTotalCycles() == 4 && tr.getValidCycles() == 4 && !tr.hadAssumeViolation(),
              "B6 Verilator half-cycle clk=0 combinational glitch does NOT falsely truncate");
    }

    // P1-1a: Child mining with inverted clock `.clk_i(~clk)` — Trace must
    // sample top's rising edges (`sim_clock = "clk"`), NOT child's `clk_i`
    // rising edges (which are top's falling edges!).
    {
        const auto dir = root / "p1_inverted_child_clk";
        const auto srcPath = dir / "inv_clk.sv";
        writeFile(srcPath, R"sv(
module child_inv(input logic clk_i, input logic d, output logic q);
  assign q = d ^ clk_i;
endmodule
module inv_top(input logic clk, input logic d, output logic y);
  child_inv u0(.clk_i(~clk), .d(d), .q(y));
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "inv_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "d"}, {"output", 1, "y"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["d"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "inv_top.u0", "clk", "inv_top");
        check(tr.getTotalCycles() == 4 && tr.getValidCycles() == 4,
              "P1-1a inverted child clock: Trace samples all 4 top rising edges");
        auto* sigs = tr.getAllSignals("inv_top.u0");
        auto clkIIt = std::find_if(sigs->begin(), sigs->end(),
                                   [](const Signal& s) { return s.name == "clk_i"; });
        check(clkIIt != sigs->end(), "P1-1a child signal clk_i present");
        if (clkIIt != sigs->end()) {
            auto* vals = tr.getSignalValue(*clkIIt);
            bool allLow = (vals->size() == 4);
            for (auto* v : *vals) {
                if (v->toSyGusString() != "false") allLow = false;
            }
            check(allLow,
                  "P1-1a inverted child clock: u0.clk_i is 0 on every sampled top rising edge");
        }
        delete sigs;
    }

    // P1-1b: Combinational top with unrelated internal `wire clk = 1'b0;`
    // With sim_clock = "" (combinational top), zero samples may be lost!
    {
        const auto dir = root / "p1_comb_internal_clk";
        const auto srcPath = dir / "comb_top.sv";
        writeFile(srcPath, R"sv(
module comb_top(input logic [2:0] a, output logic [2:0] y);
  wire clk = 1'b0;
  assign y = a ^ {3{clk}};
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "comb_top";
        info.ports = {{"input", 3, "a"}, {"output", 3, "y"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.cycles = 5;
        opts.traces = 1;
        opts.clock = "";
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "", "comb_top");
        check(tr.getTotalCycles() >= 1 && tr.getValidCycles() == tr.getTotalCycles() &&
                  tr.getValidCycles() > 0,
              "P1-1b combinational top with internal wire clk=0 loses zero samples");
    }

    // P1-3 live: Inactive conditional generate + generate-for compile & run cleanly
    {
        const auto dir = root / "p1_gen_live";
        const auto srcPath = dir / "gen_live.sv";
        writeFile(srcPath, R"sv(
module gen_live(input logic clk, input logic [1:0] a, output logic [2:0] cnt);
  initial cnt = 3'd0;
  always @(posedge clk) cnt <= cnt + 3'd1;
  if (0) begin : g_inactive
    always_comb assume (1'b0);
  end
  for (genvar i = 0; i < 2; i = i + 1) begin : g_for
    always_comb assume (a[i]);
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "gen_live";
        info.ports = {{"input", 1, "clk"}, {"input", 2, "a"}, {"output", 3, "cnt"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 0;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        check(sim.monitoredImmediateAssumes == 0 && sim.unmonitoredAssumes.size() == 2,
              "P1-3 live: generate assumes reported in unmonitoredAssumes");
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk", "gen_live");
        check(tr.getTotalCycles() == 4 && tr.getValidCycles() == 4 && !tr.hadAssumeViolation(),
              "P1-3 live: inactive if(0) generate does NOT kill cycle 0; full 4-cycle trace preserved");
    }

    // P1-2 (Verilator): Top failing immediate assume + unmonitored selected child
    // AND sibling mid-trace failing assume -> Fuzz and Trace agree on exact cutoff!
    {
        const auto dir = root / "p1_top_child_verilator";
        const auto srcPath = dir / "hier_top.sv";
        writeFile(srcPath, R"sv(
module unmon_child(input logic clk, input logic d, output logic [2:0] q);
  initial q = 3'd0;
  always @(posedge clk) q <= q + {2'b0, d};
endmodule
module hier_top(input logic clk, input logic d, output logic [2:0] y);
  initial assume (1'b0);
  unmon_child u0(.clk(clk), .d(d), .q(y));
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "hier_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "d"}, {"output", 3, "y"}};
        info.variables = {{"y", 3, true}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.policy = TracePolicy::Fuzz;
        opts.fuzzIterations = 4;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "hier_top.u0", "clk", "hier_top");
        check(sim.fuzz.maxValidCycles == 0 && tr.getValidCycles() == 0 && tr.hadAssumeViolation(),
              "P1-2 Verilator: failing top assume + unmonitored selected child -> Fuzz & Trace agree on 0 valid cycles");
    }

    {
        const auto dir = root / "p1_sibling_verilator";
        const auto srcPath = dir / "sib_top.sv";
        writeFile(srcPath, R"sv(
module unmon_child(input logic clk, input logic d, output logic [2:0] q);
  initial q = 3'd0;
  always @(posedge clk) q <= q + 3'd1;
endmodule
module failing_sib(input logic clk);
  reg [2:0] c;
  initial c = 3'd0;
  always @(posedge clk) begin
    assume (c < 3'd2);
    c <= c + 3'd1;
  end
endmodule
module sib_top(input logic clk, input logic d, output logic [2:0] y);
  unmon_child u0(.clk(clk), .d(d), .q(y));
  failing_sib u1(.clk(clk));
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "sib_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "d"}, {"output", 3, "y"}};
        info.variables = {{"y", 3, true}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.policy = TracePolicy::Fuzz;
        opts.fuzzIterations = 4;
        opts.cycles = 5;
        opts.traces = 1;
        opts.clock = "clk";
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "sib_top.u0", "clk", "sib_top");
        check(sim.fuzz.maxValidCycles == 2 && tr.getValidCycles() == 2 && tr.hadAssumeViolation(),
              "P1-2 Verilator: failing sibling assume + selected child u0 -> Fuzz & Trace agree on 2 valid cycles");
    }

    // v2-P1: Child monitor instantiated ONLY behind `ifdef VERILATOR` (both
    // without a top monitor and with a passing top monitor). Because SimPrep
    // elaborates the exact prepared simulation design, both Fuzz and Trace
    // discover the `ifdef VERILATOR` child monitor and agree on 0 valid cycles!
    for (bool withTopMonitor : {false, true}) {
        const auto dir = root / (withTopMonitor ? "v2_p1_ifdef_verilator_with_top"
                                                : "v2_p1_ifdef_verilator_no_top");
        const auto srcPath = dir / "verilator_only_child.sv";
        std::string sv = R"sv(
module ver_only_child(input logic clk);
  initial assume (1'b0);
endmodule
module ver_if_top(input logic clk, input logic d, output logic [2:0] y);
  initial y = 3'd0;
  always @(posedge clk) begin
)sv";
        if (withTopMonitor) sv += "    assume (1'b1);\n";
        sv += R"sv(    y <= y + {2'b0, d};
  end
`ifdef VERILATOR
  ver_only_child u_ver(.clk(clk));
`endif
endmodule
)sv";
        writeFile(srcPath, sv);
        smart::frontend::ModuleInfo info;
        info.top = "ver_if_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "d"}, {"output", 3, "y"}};
        info.variables = {{"y", 3, true}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.policy = TracePolicy::Fuzz;
        opts.fuzzIterations = 4;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk", "ver_if_top");
        check(sim.fuzz.maxValidCycles == 0 && tr.getValidCycles() == 0 && tr.hadAssumeViolation(),
              std::string("v2-P1 `ifdef VERILATOR child monitor (") +
                  (withTopMonitor ? "with passing top monitor" : "without top monitor") +
                  "): Fuzz & Trace both agree on 0 valid cycles");
    }

    // v3-P1: Monitored child with an escaped keyword instance name (`\wire `)
    // must use `frontend::escapedIdentifier` in XMRs so Verilator compiles and
    // Fuzz + Trace both observe the monitor cleanly.
    {
        const auto dir = root / "v3_p1_escaped_kw_inst";
        const auto srcPath = dir / "escaped_kw.sv";
        writeFile(srcPath, R"sv(
module kw_child(input logic clk);
  initial assume (1'b0);
endmodule
module kw_top(input logic clk, input logic d, output logic [2:0] y);
  initial y = 3'd0;
  always @(posedge clk) y <= y + {2'b0, d};
  kw_child \wire (.clk(clk));
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "kw_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "d"}, {"output", 3, "y"}};
        info.variables = {{"y", 3, true}};
        HarnessOptions opts;
        opts.simulator = Simulator::Verilator;
        opts.policy = TracePolicy::Fuzz;
        opts.fuzzIterations = 4;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk", "kw_top");
        check(sim.fuzz.maxValidCycles == 0 && tr.getValidCycles() == 0 && tr.hadAssumeViolation(),
              "v3-P1 escaped keyword instance name (\\wire ): Verilator compiles and Fuzz & Trace agree on 0 valid cycles");
    }

    // P2-5: End-to-end cycle-0 violation through `smart` binary -> clean
    // no-candidate handling (no crash, warning logged, zero bogus assertions).
#ifdef SMART_BIN_PATH
    if (fs::exists(SMART_BIN_PATH)) {
        const auto dir = root / "p2_e2e_cycle0";
        const auto srcPath = dir / "e2e_zero.sv";
        const auto workDir = dir / "work";
        const auto logPath = dir / "smart_e2e.log";
        writeFile(srcPath, R"sv(
module e2e_zero(input logic clk, input logic a, output logic y);
  initial assume (1'b0);
  always @(posedge clk) y <= a;
endmodule
)sv");
        std::ostringstream cmd;
        cmd << "\"" << SMART_BIN_PATH << "\" \"" << srcPath.string()
            << "\" --workdir \"" << workDir.string()
            << "\" --traces 1 --cycles 4 --jobs 1 --core-timeout 30 --keep-work > \""
            << logPath.string() << "\" 2>&1";
        const int rc = std::system(cmd.str().c_str());
        const std::string out = readFile(logPath);
        check(rc != -1 && contains(out, "0 assume-valid cycles"),
              "P2-5 end-to-end smart logs clear 0 assume-valid cycles warning on cycle-0 violation");
        const auto outSv = workDir / "output" / "e2e_zero.sv";
        check(!fs::exists(outSv) || !contains(readFile(outSv), "assert property"),
              "P2-5 end-to-end smart emits zero bogus assertions on cycle-0 violation");
    }
#endif
}

void testLiveIcarusM2Suite(const fs::path& root) {
    // (B5a) 4-state X immediate assume under Icarus -> treated as violation at cycle 2
    {
        const auto dir = root / "m2_icarus_x";
        const auto srcPath = dir / "x_top.sv";
        writeFile(srcPath, R"sv(
module x_top(input wire clk, input wire a, output reg [2:0] cnt);
  reg cond;
  initial begin
    cnt = 3'd0;
    cond = 1'b1;
  end
  always @(posedge clk) begin
    assume (cond);
    cnt <= cnt + 3'd1;
    if (cnt == 3'd1) cond <= 1'bx;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "x_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 3, "cnt"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Icarus;
        opts.cycles = 5;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk");
        // Cycle 0: cnt=0, cond=1 (valid), cnt<=1
        // Cycle 1: cnt=1, cond=1 (valid), cnt<=2, cond<=1'bx
        // Cycle 2: cnt=2, cond=1'bx -> VIOLATION! validCycles == 2
        check(tr.getTotalCycles() == 5 && tr.getValidCycles() == 2 && tr.hadAssumeViolation(),
              "B5 Icarus 4-state 1'bx immediate assume treated as violation -> truncated at cycle 2");
    }

    // (B5b) 4-state Z immediate assume under Icarus -> treated as violation at cycle 1
    {
        const auto dir = root / "m2_icarus_z";
        const auto srcPath = dir / "z_top.sv";
        writeFile(srcPath, R"sv(
module z_top(input wire clk, input wire a, output reg [2:0] cnt);
  reg cond;
  initial begin
    cnt = 3'd0;
    cond = 1'b1;
  end
  always @(posedge clk) begin
    assume (cond);
    cnt <= cnt + 3'd1;
    if (cnt == 3'd0) cond <= 1'bz;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "z_top";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 3, "cnt"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Icarus;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk");
        check(tr.getTotalCycles() == 4 && tr.getValidCycles() == 1 && tr.hadAssumeViolation(),
              "B5 Icarus 4-state 1'bz immediate assume treated as violation -> truncated at cycle 1");
    }

    // (B6b) Half-cycle combinational glitch during clk=0 under Icarus
    {
        const auto dir = root / "m2_glitch_icarus";
        const auto srcPath = dir / "glitch_ic.sv";
        writeFile(srcPath, R"sv(
module glitch_ic(input wire clk, input wire a, output reg y);
  wire glitchy = clk ? 1'b1 : 1'b0;
  always @(*) begin
    assume (glitchy == 1'b1);
    y = a;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "glitch_ic";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 1, "y"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Icarus;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk");
        check(tr.getTotalCycles() == 4 && tr.getValidCycles() == 4 && !tr.hadAssumeViolation(),
              "B6 Icarus half-cycle clk=0 combinational glitch does NOT falsely truncate");
    }

    // P2-5: Multi-bit partial-X (`2'b1x`) and partial-Z (`2'b1z`) under Icarus
    // must fail the strict known-and-nonzero policy!
    {
        const auto dir = root / "p2_icarus_2b1x";
        const auto srcPath = dir / "partial_x.sv";
        writeFile(srcPath, R"sv(
module partial_x(input wire clk, input wire a, output reg [2:0] cnt);
  reg [1:0] cond;
  initial begin
    cnt = 3'd0;
    cond = 2'b10;
  end
  always @(posedge clk) begin
    assume (cond);
    cnt <= cnt + 3'd1;
    if (cnt == 3'd1) cond <= 2'b1x;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "partial_x";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 3, "cnt"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Icarus;
        opts.cycles = 5;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk", "partial_x");
        check(tr.getTotalCycles() == 5 && tr.getValidCycles() == 2 && tr.hadAssumeViolation(),
              "P2-5 Icarus multi-bit 2'b1x fails strict known-and-nonzero policy at cycle 2");
    }

    {
        const auto dir = root / "p2_icarus_2b1z";
        const auto srcPath = dir / "partial_z.sv";
        writeFile(srcPath, R"sv(
module partial_z(input wire clk, input wire a, output reg [2:0] cnt);
  reg [1:0] cond;
  initial begin
    cnt = 3'd0;
    cond = 2'b10;
  end
  always @(posedge clk) begin
    assume (cond);
    cnt <= cnt + 3'd1;
    if (cnt == 3'd0) cond <= 2'b1z;
  end
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "partial_z";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"output", 3, "cnt"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Icarus;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["a"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "", "clk", "partial_z");
        check(tr.getTotalCycles() == 4 && tr.getValidCycles() == 1 && tr.hadAssumeViolation(),
              "P2-5 Icarus multi-bit 2'b1z fails strict known-and-nonzero policy at cycle 1");
    }

    // P1-2 (Icarus): Top failing assume + unmonitored selected child `u0`
    // AND sibling failing assume -> Trace rooted at top DUT truncates `u0`!
    {
        const auto dir = root / "p1_top_child_icarus";
        const auto srcPath = dir / "hier_ic.sv";
        writeFile(srcPath, R"sv(
module unmon_child_ic(input wire clk, input wire d, output reg [2:0] q);
  initial q = 3'd0;
  always @(posedge clk) q <= q + {2'b0, d};
endmodule
module hier_ic(input wire clk, input wire d, output wire [2:0] y);
  initial assume (1'b0);
  unmon_child_ic u0(.clk(clk), .d(d), .q(y));
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "hier_ic";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "d"}, {"output", 3, "y"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Icarus;
        opts.cycles = 4;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["d"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "hier_ic.u0", "clk", "hier_ic");
        check(tr.getValidCycles() == 0 && tr.hadAssumeViolation(),
              "P1-2 Icarus: failing top assume + unmonitored selected child -> Trace reports 0 valid cycles");
    }

    {
        const auto dir = root / "p1_sibling_icarus";
        const auto srcPath = dir / "sib_ic.sv";
        writeFile(srcPath, R"sv(
module unmon_child_ic2(input wire clk, input wire d, output reg [2:0] q);
  initial q = 3'd0;
  always @(posedge clk) q <= q + 3'd1;
endmodule
module failing_sib_ic(input wire clk);
  reg [2:0] c;
  initial c = 3'd0;
  always @(posedge clk) begin
    assume (c < 3'd2);
    c <= c + 3'd1;
  end
endmodule
module sib_ic(input wire clk, input wire d, output wire [2:0] y);
  unmon_child_ic2 u0(.clk(clk), .d(d), .q(y));
  failing_sib_ic u1(.clk(clk));
endmodule
)sv");
        smart::frontend::ModuleInfo info;
        info.top = "sib_ic";
        info.ports = {{"input", 1, "clk"}, {"input", 1, "d"}, {"output", 3, "y"}};
        HarnessOptions opts;
        opts.simulator = Simulator::Icarus;
        opts.cycles = 5;
        opts.traces = 1;
        opts.clock = "clk";
        opts.inputs["d"].constant = 1;
        opts.monitorImmediateAssumes = true;

        const auto sim = smart::simgen::runSimulations(
            info, {srcPath.string()}, (dir / "work").string(), (dir / "out").string(), opts);
        Trace tr(TraceType::SIM, sim.vcdPaths.front(), "", "sib_ic.u0", "clk", "sib_ic");
        check(tr.getValidCycles() == 2 && tr.hadAssumeViolation(),
              "P1-2 Icarus: failing sibling assume + selected child u0 -> Trace reports 2 valid cycles");
    }
}

}  // namespace

int main(int argc, char** argv) {
    fs::path root =
        argc > 1 ? fs::path(argv[1])
                 : (fs::current_path() /
                    ("sampling-m2-test-" + std::to_string(static_cast<long>(::getpid()))));
    std::error_code ec;
    fs::remove_all(root, ec);
    fs::create_directories(root);

    testCrossTraceBoundary(root);
    testDualEdgeVcdAndGlitchImmunity(root);
    testSimPrepM2CST();
    testVerilatorInternalSignalExclusion(root);

    if (onPath("verilator")) {
        testLiveVerilatorM2Suite(root);
    } else {
        std::cout << "skip live Verilator M2 checks (verilator not on PATH)\n";
    }

    if (onPath("iverilog") && onPath("vvp")) {
        testLiveIcarusM2Suite(root);
    } else {
        std::cout << "skip live Icarus M2 checks (iverilog/vvp not on PATH)\n";
    }

    if (failures == 0) {
        fs::remove_all(root, ec);
        std::cout << "all sampling & M2 tests passed\n";
        return 0;
    }
    std::cout << failures << " sampling & M2 test(s) failed (kept " << root.string() << ")\n";
    return 1;
}
