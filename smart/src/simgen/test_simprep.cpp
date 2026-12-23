// Tests for M1a smart_simprep: native simulator `-E` preprocessing + slang CST
// assertion/assumption/cover stripping, side-effect policy, parse-error
// rejection, and hdr-review edge cases.

#include "Harness.h"
#include "SimPrep.h"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <sstream>
#include <stdexcept>
#include <string>

#include <unistd.h>

namespace {

namespace fs = std::filesystem;
using smart::simgen::HarnessOptions;
using smart::simgen::SideEffectPolicy;
using smart::simgen::SimPrepBackend;
using smart::simgen::SimPrepOptions;
using smart::simgen::Simulator;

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

std::map<std::string, long long> finalValues(const std::string& path) {
    std::ifstream in(path);
    std::map<std::string, std::string> names;
    std::map<std::string, long long> values;
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream fields(line);
        std::string first;
        fields >> first;
        if (first == "$var") {
            std::string kind, width, id, name;
            fields >> kind >> width >> id >> name;
            names.emplace(id, name);
        } else if (!first.empty() && (first[0] == '0' || first[0] == '1') && first.size() > 1) {
            const std::string id = first.substr(1);
            if (names.count(id)) values[names[id]] = (first[0] == '1') ? 1 : 0;
        } else if (!first.empty() && first[0] == 'b') {
            std::string id;
            fields >> id;
            if (names.count(id)) {
                const std::string bits = first.substr(1);
                if (bits.size() <= 62 && bits.find_first_not_of("01") == std::string::npos)
                    values[names[id]] = std::stoll(bits, nullptr, 2);
            }
        }
    }
    return values;
}

void testCSTStripBasicAndLabels() {
    const std::string src = R"sv(`timescale 1ns/1ps
`default_nettype none
module m(input wire clk, input wire rst, input wire a, input wire b, output reg y);
  // Comment mentioning assume(a) and assert property (b) must stay intact.
  localparam string HEADER_HINT = "dir/common.svh assume(x)";

  // Module-level concurrent assertions (labeled and unlabeled)
  p_env: assume property (@(posedge clk) disable iff (rst) a |-> $past(b));
  assert property (@(posedge clk) y == (a & b));
  cover property (@(posedge clk) a && b);
  restrict property (@(posedge clk) rst == 1'b0);

  if (1)
    gen_a: assume property (@(posedge clk) a);

  initial begin
    for (int i = 0; i < 2; i++)
      assume property (a == 1'b1);
  end

  always @(posedge clk) begin
    initial_reset: if (rst) assume(a); else y <= a & b;
    serial_calls: assume (!(a && b));
    assume #0 (a || !a);
    assert final (b || !b);
    cover (a ^ b);
    case (a)
      1'b0: assume(b);
      default: y <= b;
    endcase
  end
endmodule
`default_nettype wire
)sv";

    const auto res = smart::simgen::stripAssertionsCST(src, "basic.sv");
    check(res.strippedImmediate == 6, "strips all 6 immediate assertions/assumptions/covers");
    check(res.strippedConcurrent == 6, "strips all 6 concurrent assertions/assumptions/covers/restricts");
    check(contains(res.text, "`timescale 1ns/1ps"), "preserves `timescale directive");
    check(contains(res.text, "`default_nettype none"), "preserves `default_nettype directive");
    check(contains(res.text, "// Comment mentioning assume(a) and assert property (b)"),
          "preserves comments containing assume/assert");
    check(contains(res.text, "\"dir/common.svh assume(x)\""),
          "preserves string literals mentioning header paths and assume");
    check(contains(res.text, "serial_calls: begin end"),
          "replaces labeled assume with valid empty begin end");
    check(!contains(res.text, "serial_calls: ;"),
          "never emits invalid labeled empty statement");
    check(contains(res.text, "initial_reset: if (rst) ; else y <= a & b;"),
          "preserves if/else branch structure around stripped assume");
}

void testFailClosedSyntaxErrors() {
    const std::string bad = "`line 42 \"broken_design.sv\" 0\nmodule broken(input a; endmodule\n";
    bool threw = false;
    std::string msg;
    try {
        (void)smart::simgen::stripAssertionsCST(bad, "broken_design.sv");
    } catch (const std::exception& e) {
        threw = true;
        msg = e.what();
    }
    check(threw && contains(msg, "broken_design.sv:42"),
          "rejects syntax error / parse recovery fail-closed with file:line");
}

void testSideEffectPolicy() {
    // 1. Non-empty else action block ($fatal)
    {
        const std::string src = R"sv(`line 10 "act.sv" 0
module m(input logic a);
  always @(*) begin
    assert(a) else $fatal(1, "boom");
  end
endmodule
)sv";
        bool threw = false;
        std::string msg;
        try {
            (void)smart::simgen::stripAssertionsCST(src, "act.sv", SideEffectPolicy::Error);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "act.sv:12") && contains(msg, "else action block"),
              "rejects assertion with non-empty else action block under Error policy");

        const auto warned =
            smart::simgen::stripAssertionsCST(src, "act.sv", SideEffectPolicy::WarnAndStrip);
        check(warned.strippedImmediate == 1 && warned.warnings.size() == 1 &&
                  contains(warned.warnings.front(), "act.sv:12"),
              "records file:line warning and strips under WarnAndStrip policy");
    }

    // An else action that only prints a message can go; one that also counts cannot.
    {
        const auto module = [](const std::string& action) {
            return "module m(input logic a);\n  int n = 0;\n  always @(*) assert(a) else " + action +
                   "\nendmodule\n";
        };
        const auto prepared = smart::simgen::stripAssertionsCST(
            module("begin $error(\"[%m] %s\", $sformatf(\"%0d\", a)); end"), "msg.sv", SideEffectPolicy::Error);
        check(prepared.strippedImmediate == 1 && prepared.warnings.empty(),
              "strips an assertion whose else action only reports");
        bool threw = false;
        try {
            (void)smart::simgen::stripAssertionsCST(module("begin $error(\"x\"); n++; end"),
                                                    "msg.sv", SideEffectPolicy::Error);
        } catch (const std::exception&) {
            threw = true;
        }
        check(threw, "rejects an else action that reports and changes state");
    }

    // 2. Non-empty pass action block
    {
        const std::string src = R"sv(`line 20 "pass_act.sv" 0
module m(input logic a, output logic hit);
  always @(*) begin
    assume(a) hit = 1'b1;
  end
endmodule
)sv";
        bool threw = false;
        std::string msg;
        try {
            (void)smart::simgen::stripAssertionsCST(src, "pass_act.sv", SideEffectPolicy::Error);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "pass_act.sv:22") && contains(msg, "pass action block"),
              "rejects assertion with non-empty pass action block");
    }

    // 3. User function call inside assertion condition
    {
        const std::string src = R"sv(`line 30 "fn_call.sv" 0
module m(input logic a);
  function logic check_and_log(input logic x);
    return x;
  endfunction
  always @(*) begin
    assume(check_and_log(a));
  end
endmodule
)sv";
        bool threw = false;
        std::string msg;
        try {
            (void)smart::simgen::stripAssertionsCST(src, "fn_call.sv", SideEffectPolicy::Error);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "fn_call.sv:35") && contains(msg, "check_and_log"),
              "rejects user function call inside assertion expression");
    }

    // 4. Increment inside assertion condition
    {
        const std::string src = R"sv(`line 40 "inc.sv" 0
module m(input logic clk);
  int cnt;
  always @(posedge clk) begin
    assume((cnt++) >= 0);
  end
endmodule
)sv";
        bool threw = false;
        std::string msg;
        try {
            (void)smart::simgen::stripAssertionsCST(src, "inc.sv", SideEffectPolicy::Error);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "inc.sv:43") && contains(msg, "increment/decrement"),
              "rejects side-effecting increment inside assertion expression");
    }

    // 5. Bare unparenthesized system call ($urandom / $time) and parenthesized $random()
    {
        const std::string bareUrandom = R"sv(`line 50 "bare_sys.sv" 0
module m;
  always @(*) begin
    assert ($urandom != 0);
  end
endmodule
)sv";
        bool threw = false;
        std::string msg;
        try {
            (void)smart::simgen::stripAssertionsCST(bareUrandom, "bare_sys.sv",
                                                    SideEffectPolicy::Error);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "bare_sys.sv:52") && contains(msg, "$urandom"),
              "rejects bare unparenthesized $urandom inside assertion expression");

        const std::string bareTime = R"sv(`line 60 "bare_time.sv" 0
module m;
  always @(*) begin
    assume ($time > 0);
  end
endmodule
)sv";
        threw = false;
        msg.clear();
        try {
            (void)smart::simgen::stripAssertionsCST(bareTime, "bare_time.sv",
                                                    SideEffectPolicy::Error);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "bare_time.sv:62") && contains(msg, "$time"),
              "rejects bare unparenthesized $time inside assertion expression");

        const std::string parenRandom = R"sv(`line 70 "paren_sys.sv" 0
module m;
  always @(*) begin
    assume ($random() != 0);
  end
endmodule
)sv";
        threw = false;
        msg.clear();
        try {
            (void)smart::simgen::stripAssertionsCST(parenRandom, "paren_sys.sv",
                                                    SideEffectPolicy::Error);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "paren_sys.sv:72") && contains(msg, "$random"),
              "rejects parenthesized $random() inside assertion expression");
    }
}

void testNativePreprocessEdgeCases(const fs::path& root) {
    const bool hasVerilator = onPath("verilator");
    const bool hasIcarus = onPath("iverilog") && onPath("vvp");

    if (!hasVerilator && !hasIcarus) {
        std::cout << "skip live simulator checks (neither verilator nor iverilog on PATH)\n";
        return;
    }

    // Case 1: Relative `../` includes + macro-wrapped assume + labeled assume +
    // unclocked `assume property` in header + string literal & comment preservation.
    {
        const auto dir = root / "hdr_cases";
        writeFile(dir / "shared" / "up_defs.svh", R"sv(
`define MY_OP &
`define ENV_ASSUME(cond) assume(cond)
)sv");
        writeFile(dir / "sub" / "sib_defs.svh", R"sv(
`include "../shared/up_defs.svh"
initial begin
  assume property (a == 1'b1);
end
)sv");
        const auto topPath = dir / "sub" / "top.sv";
        writeFile(topPath, R"sv(
module top(input logic clk, input logic a, input logic b, output logic y);
  `include "sib_defs.svh"
  // comment with assume(a)
  localparam [8*16-1:0] TAG = "sib_defs.svh";
  always @(posedge clk) begin
    serial_calls: `ENV_ASSUME(a && b);
    if (a) `ENV_ASSUME(b);
  end
  assign y = a `MY_OP b;
endmodule
)sv");

        if (hasVerilator) {
            SimPrepOptions prepOpts;
            prepOpts.backend = SimPrepBackend::Verilator;
            const auto res = smart::simgen::prepareSimulationDesign(
                {topPath.string()}, (dir / "prep_verilator").string(), prepOpts);
            check(res.strippedImmediate == 2 && res.strippedConcurrent == 1,
                  "Verilator -E + CST strips macro-wrapped, labeled, and header unclocked assumes");
            check(contains(res.text, "serial_calls: begin end"),
                  "Verilator -E + CST preserves label on macro-wrapped assume");
            check(contains(res.text, "\"sib_defs.svh\""),
                  "Verilator -E + CST preserves string literal mentioning header name");
            check(contains(res.text, "assign y = a & b;"),
                  "Verilator -E resolves ../ relative include from sibling header");

            // End-to-end simulation with Verilator (random stimulus violates assumes).
            smart::frontend::ModuleInfo info;
            info.top = "top";
            info.ports = {{"input", 1, "clk"}, {"input", 1, "a"}, {"input", 1, "b"}, {"output", 1, "y"}};
            HarnessOptions hopts;
            hopts.simulator = Simulator::Verilator;
            hopts.cycles = 5;
            hopts.traces = 1;
            hopts.clock = "clk";
            hopts.inputs["a"].constant = 1;
            hopts.inputs["b"].constant = 0;  // violates a && b and a == 1 && b

            const auto workDir = dir / "sim_verilator_work";
            const auto outDir = dir / "sim_verilator_out";
            const auto sim = smart::simgen::runSimulations(
                info, {topPath.string()}, workDir.string(), outDir.string(), hopts);
            check(sim.vcdPaths.size() == 1 && fs::exists(workDir / "sim_src" / "sim_design.sv"),
                  "runSimulations emits flat sim_src/sim_design.sv and produces VCD under Verilator");
            if (!sim.vcdPaths.empty()) {
                const auto vals = finalValues(sim.vcdPaths.front());
                check(vals.count("y") && vals.at("y") == 0,
                      "Verilator simulation computes y = 1 & 0 = 0 without aborting on assumes");
            }
        }
    }

    // Case 2: Colliding A/common.svh vs B/common.svh across two design files
    {
        const auto dir = root / "collide";
        writeFile(dir / "A" / "common.svh", "`define COMBO_OP &\n");
        writeFile(dir / "B" / "common.svh", "`define COMBO_OP |\n");
        const auto topPath = dir / "A" / "top.sv";
        const auto childPath = dir / "B" / "child.sv";
        writeFile(topPath, R"sv(
`include "common.svh"
module top(input wire clk, input wire a, input wire b, output wire ya, output wire yb);
  assign ya = a `COMBO_OP b;
  child u(.a(a), .b(b), .y(yb));
endmodule
)sv");
        writeFile(childPath, R"sv(
`include "common.svh"
module child(input wire a, input wire b, output wire y);
  assign y = a `COMBO_OP b;
endmodule
)sv");

        auto verifyCollide = [&](SimPrepBackend backend, const std::string& tag) {
            SimPrepOptions prepOpts;
            prepOpts.backend = backend;
            const auto res = smart::simgen::prepareSimulationDesign(
                {topPath.string(), childPath.string()}, (dir / ("prep_" + tag)).string(), prepOpts);
            check(contains(res.text, "assign ya = a & b;") &&
                      contains(res.text, "assign y = a | b;"),
                  tag + " resolves colliding A/common.svh (&) vs B/common.svh (|)");

            smart::frontend::ModuleInfo info;
            info.top = "top";
            info.ports = {{"input", 1, "clk"},
                          {"input", 1, "a"},
                          {"input", 1, "b"},
                          {"output", 1, "ya"},
                          {"output", 1, "yb"}};
            HarnessOptions hopts;
            hopts.simulator = (backend == SimPrepBackend::Verilator) ? Simulator::Verilator
                                                                     : Simulator::Icarus;
            hopts.cycles = 3;
            hopts.traces = 1;
            hopts.clock = "clk";
            hopts.inputs["a"].constant = 1;
            hopts.inputs["b"].constant = 0;

            const auto sim = smart::simgen::runSimulations(
                info, {topPath.string(), childPath.string()},
                (dir / ("work_" + tag)).string(), (dir / ("out_" + tag)).string(), hopts);
            check(sim.vcdPaths.size() == 1, tag + " collide design simulates");
            if (!sim.vcdPaths.empty()) {
                const auto vals = finalValues(sim.vcdPaths.front());
                check(vals.count("ya") && vals.at("ya") == 0 &&
                          vals.count("yb") && vals.at("yb") == 1,
                      tag + " collide simulation produces ya=(1&0)=0 and yb=(1|0)=1");
            }
        };

        if (hasVerilator) verifyCollide(SimPrepBackend::Verilator, "verilator");
        if (hasIcarus) verifyCollide(SimPrepBackend::Icarus, "iverilog");
    }

    // Case 3: Simulator-specific preprocessor profiles (VERILATOR vs __ICARUS__)
    {
        const auto dir = root / "tool_profile";
        const auto topPath = dir / "profile.sv";
        writeFile(topPath, R"sv(
module profile(input wire a, output wire y);
`ifdef VERILATOR
  assign y = a;
`elsif __ICARUS__
  assign y = ~a;
`else
  assign y = 1'b0;
`endif
endmodule
)sv");

        if (hasVerilator) {
            SimPrepOptions opts;
            opts.backend = SimPrepBackend::Verilator;
            const auto res = smart::simgen::prepareSimulationDesign(
                {topPath.string()}, (dir / "prep_verilator").string(), opts);
            check(contains(res.text, "assign y = a;") && !contains(res.text, "assign y = ~a;"),
                  "Verilator -E preserves VERILATOR profile");
        }
        if (hasIcarus) {
            SimPrepOptions opts;
            opts.backend = SimPrepBackend::Icarus;
            const auto res = smart::simgen::prepareSimulationDesign(
                {topPath.string()}, (dir / "prep_iverilog").string(), opts);
            check(contains(res.text, "assign y = ~a;") && !contains(res.text, "assign y = a;"),
                  "Icarus -E preserves __ICARUS__ profile");
        }
    }

    // Case 4: Honest diagnostic filename when iverilog -E omits `line markers.
    if (hasIcarus) {
        const auto dir = root / "icarus_diag";
        writeFile(dir / "actions.vh", "always @(*) assert(a) else $fatal(1, \"boom\");\n");
        const auto topPath = dir / "top_diag.sv";
        writeFile(topPath, R"sv(
module top_diag(input wire a);
  `include "actions.vh"
endmodule
)sv");
        SimPrepOptions opts;
        opts.backend = SimPrepBackend::Icarus;
        bool threw = false;
        std::string msg;
        try {
            (void)smart::simgen::prepareSimulationDesign(
                {topPath.string()}, (dir / "prep_iv").string(), opts);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && contains(msg, "sim_preprocessed.sv") && !contains(msg, "top_diag.sv"),
              "Icarus -E diagnostics report sim_preprocessed.sv when `line markers are absent");
    }

    // Case 5: Bare -D parity across Verilator and Icarus (empty expansion, not 1).
    {
        const auto dir = root / "bare_define";
        const auto topPath = dir / "bare.sv";
        writeFile(topPath, R"sv(
module bare(output wire y);
`ifdef BARE_FLAG
  assign y = 1'b0 + `BARE_FLAG + 1'b0;
`else
  assign y = 1'b1;
`endif
endmodule
)sv");
        auto checkBare = [&](SimPrepBackend backend, const std::string& label) {
            SimPrepOptions opts;
            opts.backend = backend;
            opts.defines = {"BARE_FLAG"};
            const auto res = smart::simgen::prepareSimulationDesign(
                {topPath.string()}, (dir / ("prep_" + label)).string(), opts);
            check(!contains(res.text, "+ 1 +") && contains(res.text, "1'b0 +") &&
                      !contains(res.text, "assign y = 1'b1;"),
                  label + " -E expands bare -D BARE_FLAG to empty while satisfying `ifdef");
        };
        if (hasVerilator) checkBare(SimPrepBackend::Verilator, "verilator");
        if (hasIcarus) checkBare(SimPrepBackend::Icarus, "iverilog");
    }
}

}  // namespace

int main(int argc, char** argv) {
    testCSTStripBasicAndLabels();
    testFailClosedSyntaxErrors();
    testSideEffectPolicy();

    fs::path scratchRoot;
    if (argc > 1) {
        scratchRoot = fs::path(argv[1]);
    } else {
        scratchRoot = fs::current_path() /
                      ("simprep-test-scratch-" + std::to_string(static_cast<long>(::getpid())));
    }
    std::error_code ec;
    fs::remove_all(scratchRoot, ec);
    fs::create_directories(scratchRoot);

    testNativePreprocessEdgeCases(scratchRoot);

    if (failures == 0) {
        fs::remove_all(scratchRoot, ec);
        std::cout << "all simprep tests passed\n";
        return 0;
    }
    std::cout << failures << " simprep test(s) failed (kept " << scratchRoot.string() << ")\n";
    return 1;
}
