// Regression tests for SlangFrontend: ports, parameters, variables, hasAssume,
// multi-file & preprocessor (-I, -D, bare -D parity), parameterized instances,
// hierarchical references (generate loops, instance arrays, escaped names),
// attribute value evaluation (anyseq/anyconst = 0 vs 1), and fail-closed errors.

#include "SlangFrontend.h"

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#include <unistd.h>

namespace {

namespace fs = std::filesystem;
using namespace smart::frontend;

int failures = 0;

void check(bool condition, const std::string& what) {
    if (condition) {
        std::cout << "ok  " << what << "\n";
    } else {
        std::cout << "FAIL " << what << "\n";
        ++failures;
    }
}

const ElaboratedInstance* findInstance(const std::vector<ElaboratedInstance>& instances,
                                       const std::string& path) {
    for (const auto& instance : instances)
        if (instance.path == path) return &instance;
    return nullptr;
}

void checkReference(const std::vector<ElaboratedInstance>& instances,
                    const std::string& path, const std::string& reference,
                    const std::string& what) {
    const auto* instance = findInstance(instances, path);
    check(instance != nullptr && instance->reference == reference,
          what + " (" + path + " -> " + (instance ? instance->reference : "missing") + ")");
}

const char* const kNames = R"sv(
module leaf(input clk, input d, output reg q);
  (* anyseq *) reg r;
  always @(posedge clk) q <= r ^ d;
endmodule
module mid(input clk, input d, output q);
  leaf m(clk, d, q);
endmodule
module pair(input clk, input d, output q);
  for (genvar h = 0; h < 0; h++) begin : hh leaf u(clk, d, q); end if (1) begin : \hh[0]  leaf u(clk, d, q); end
endmodule
module names(input clk, input d, output [7:0] q, output [1:0] o);
  wire [12:0] p;
  (* anyconst *) reg \esc.reg ;
  reg [3:0] cnt;
  reg [7:0] mem [0:3];
  reg [99:0] wide;
  always @(posedge clk) cnt <= cnt + {3'b0, \esc.reg };
  assign o = cnt[1:0];
  for (genvar z = 0; z < 0; z++) begin : lane
    leaf u(clk, d, q[7]);
  end
  if (1) begin : \lane[0]
    leaf u(clk, d, q[7]);
  end
  for (genvar i = 0; i < 2; i++) begin : outer
    for (genvar j = 0; j < 2; j++) begin : inner
      if (j == 0) begin : yes leaf u(clk, d, q[i*2+j]); end
      else leaf u(clk, d, q[i*2+j]);
    end
  end
  for (genvar k = 0; k < 1; k++)
    leaf v(clk, d, q[4]);
  if (1) begin : \outer[5]
    mid w(clk, d, q[5]);
  end
  leaf \x.y (clk, d, q[6]);
  // Same line: only the elaboration tells the loop from the escaped label.
  for (genvar s = 0; s < 0; s++) begin : row leaf u(clk, d, p[0]); end if (1) begin : \row[0]  leaf u(clk, d, p[0]); end
  for (genvar t = 0; t < 1; t++) begin : col leaf u(clk, d, p[1]); end if (1) begin : \col[1]  leaf u(clk, d, p[2]); end
  // An escaped \g[0] in another scope does not make g[0] escaped.
  for (genvar a = 0; a < 1; a++) begin : g leaf u(clk, d, p[3]); end
  if (1) begin : blk if (1) begin : \g[0] leaf u(clk, d, p[4]); end end
  pair pp(clk, d, p[5]);
  // An instance array element, and an escaped name outside its range.
  leaf arr[3:2](clk, d, p[7:6]);
  leaf \arr[5] (clk, d, p[8]);
  // An escaped label in a branch that is not generated names nothing.
  if (0) begin : \ia[0]
    leaf u(clk, d, p[9]);
  end
  for (genvar b = 0; b < 1; b++) begin : ia
    leaf u(clk, d, p[9]);
  end
  if (0) begin : \sl[0]  leaf u(clk, d, p[10]); end for (genvar c = 0; c < 1; c++) begin : sl leaf u(clk, d, p[10]); end
  // A loop whose own label is escaped and looks like an iteration.
  for (genvar e = 0; e < 1; e++) begin : \lp[0]  leaf u(clk, d, p[11]); end
endmodule
)sv";

void checkGates(const fs::path& scratch) {
    const auto design = scratch / "gates.sv";
    std::ofstream(design) << R"sv(
module leaf(input clk, input d, output reg q);
  (* anyseq *) reg r;
  always @(posedge clk) q <= d ^ r;
endmodule
module gates(input CK, input a, input b, output reg q, output p);
  wire n, m, z;
  nor g1(n, a, b);
  nand g2(m, n, a);
  not g3(p, m);
  leaf u(CK, m, z);
  always @(posedge CK) q <= n;
endmodule
)sv";

    std::vector<ElaboratedInstance> instances;
    try {
        FrontendOptions options;
        options.autoDiscoverSiblings = false;
        const auto info = parseModuleFile(design.string(), "gates", options, &instances);
        check(info.top == "gates", "a design with gate primitives elaborates");
        std::string listed;
        for (const auto& instance : instances) listed += " " + instance.path + ":" + instance.module;
        check(instances.size() == 1, "gate primitives are not listed as instances (got" + listed + ")");
        check(!instances.empty() && instances.front().path == "u" &&
                  instances.front().module == "leaf" &&
                  instances.front().freeRegs.size() == 1,
              "a module instance beside gate primitives keeps its free register");
    } catch (const std::exception& e) {
        check(false, std::string("a design with gate primitives elaborates: ") + e.what());
    }
}

void checkNames(const fs::path& scratch) {
    const auto design = scratch / "names.sv";
    std::ofstream(design) << kNames;
    std::vector<ElaboratedInstance> instances;
    ModuleInfo info;
    try {
        FrontendOptions options;
        options.autoDiscoverSiblings = false;
        info = parseModuleFile(design.string(), "names", options, &instances);
    } catch (const std::exception& e) {
        check(false, std::string("the naming design elaborates: ") + e.what());
        return;
    }

    checkReference(instances, "lane[0].u", "\\lane[0] .\\u ",
                   "an escaped label after a zero-iteration loop of that name stays escaped");
    checkReference(instances, "outer[0].inner[0].yes.u",
                   "\\outer [0].\\inner [0].\\yes .\\u ", "nested loop iterations are indexed");
    checkReference(instances, "outer[1].inner[1].genblk1.u",
                   "\\outer [1].\\inner [1].\\genblk1 .\\u ",
                   "an unnamed generate-if is a genblk scope");
    checkReference(instances, "outer[5].w", "\\outer[5] .\\w ",
                   "an escaped label beside a loop of that name stays escaped");
    checkReference(instances, "outer[5].w.m", "\\outer[5] .\\w .\\m ",
                   "an instance inside an instance");
    checkReference(instances, "x.y", "\\x.y ", "an escaped instance name keeps its dot");
    checkReference(instances, "row[0].u", "\\row[0] .\\u ",
                   "an escaped label on the line of a zero-iteration loop stays escaped");
    checkReference(instances, "col[0].u", "\\col [0].\\u ",
                   "a loop iteration on a line with an escaped label is indexed");
    checkReference(instances, "col[1].u", "\\col[1] .\\u ",
                   "an escaped label on the line of a loop of that name stays escaped");
    checkReference(instances, "g[0].u", "\\g [0].\\u ",
                   "an escaped label in another scope does not affect a loop iteration");
    checkReference(instances, "blk.g[0].u", "\\blk .\\g[0] .\\u ",
                   "an escaped label is matched in its own scope");
    checkReference(instances, "pp.hh[0].u", "\\pp .\\hh[0] .\\u ",
                   "an instance's own module source decides its scopes");
    checkReference(instances, "ia[0].u", "\\ia [0].\\u ",
                   "an escaped label in a branch not generated leaves the loop iteration indexed");
    checkReference(instances, "sl[0].u", "\\sl [0].\\u ", "the same, on one line");
    checkReference(instances, "lp[0][0].u", "\\lp[0] [0].\\u ",
                   "an iteration of a loop with an escaped label indexes the label");
    checkReference(instances, "arr[2]", "\\arr [2]", "an instance array element is indexed");
    checkReference(instances, "arr[3]", "\\arr [3]", "an instance array element is indexed");
    checkReference(instances, "arr[5]", "\\arr[5] ",
                   "an escaped instance name outside the array's range stays escaped");
    const auto unnamed = std::find_if(instances.begin(), instances.end(), [](const auto& i) {
        return i.path.size() > 2 && i.path.compare(i.path.size() - 2, 2, ".v") == 0;
    });
    check(unnamed != instances.end() && unnamed->reference.rfind("\\genblk", 0) == 0 &&
              unnamed->reference.find(" [0].\\v ") != std::string::npos,
          "an unnamed generate loop is an indexed genblk scope");
    check(instances.size() == 22,
          "every module instance is listed (got " + std::to_string(instances.size()) + ")");

    const auto* nested = findInstance(instances, "outer[5].w.m");
    check(nested != nullptr && nested->module == "leaf" && nested->freeRegs.size() == 1 &&
              nested->freeRegs.front().width == 1 && nested->inputs.size() == 2,
          "a nested instance carries its module's free register and inputs");

    std::vector<std::string> varNames;
    for (const auto& variable : info.variables)
        varNames.push_back(variable.name + ":" + std::to_string(variable.width) +
                           (variable.isPort ? ":port" : ""));
    std::string listed;
    for (const auto& name : varNames) listed += " " + name;
    const std::vector<std::string> expected{"cnt:4", "esc.reg:1", "o:2:port", "p:13", "q:8:port"};
    check(varNames == expected,
          "variables: scalar non-inputs of at most 64 bits, sorted (got" + listed + ")");
}

void checkPortsParamsAssumes(const fs::path& scratch) {
    const auto design = scratch / "ports_params.sv";
    std::ofstream(design) << R"sv(
module child_with_assume(input clk, input a, output y);
  assign y = a;
  always @(posedge clk) assume (a || !a);
endmodule

module ports_params #(
  parameter int W = 8,
  parameter int signed BIAS = -3
)(
  input logic clk,
  input logic signed [W-1:0] s_in,
  output logic [W-1:0] u_out,
  inout wire [3:0] io_bus
);
  localparam int DOUBLE_W = W * 2;
  logic [63:0] max64;
  logic [64:0] too_wide;
  logic [7:0] arr [0:1];
  wire child_y;
  child_with_assume u_child(.clk(clk), .a(s_in[0]), .y(child_y));
  assign u_out = s_in + BIAS[W-1:0];
  assign io_bus = 4'b0;
  always @(posedge clk) begin
    max64 <= {56'b0, u_out};
    too_wide <= {64'b0, child_y};
    arr[0] <= u_out;
    arr[1] <= u_out;
  end
  if (0) begin : dead_assume
    always @(posedge clk) assume (s_in != 0);
  end
endmodule
)sv";

    FrontendOptions options;
    options.autoDiscoverSiblings = false;
    const auto info = parseModuleFile(design.string(), "ports_params", options);

    check(info.ports.size() == 4, "4 ports extracted");
    check(info.ports[0].name == "clk" && info.ports[0].dir == "input" &&
              info.ports[0].width == 1 && !info.ports[0].isSigned,
          "clk port: input, width 1, unsigned");
    check(info.ports[1].name == "s_in" && info.ports[1].dir == "input" &&
              info.ports[1].width == 8 && info.ports[1].isSigned,
          "s_in port: input, width 8, signed");
    check(info.ports[2].name == "u_out" && info.ports[2].dir == "output" &&
              info.ports[2].width == 8 && !info.ports[2].isSigned,
          "u_out port: output, width 8, unsigned");
    check(info.ports[3].name == "io_bus" && info.ports[3].dir == "inout" &&
              info.ports[3].width == 4 && !info.ports[3].isSigned,
          "io_bus port: inout, width 4, unsigned");

    check(info.params.count("W") && info.params.at("W") == 8, "param W == 8");
    check(info.params.count("BIAS") && info.params.at("BIAS") == -3, "signed param BIAS == -3");
    check(info.params.count("DOUBLE_W") && info.params.at("DOUBLE_W") == 16,
          "localparam DOUBLE_W == 16");
    check(!info.hasAssume,
          "hasAssume is false when assumes only exist in child or uninstantiated generate");

    // Check immediate assume and concurrent assume property in top module.
    const auto immDesign = scratch / "imm_assume.sv";
    std::ofstream(immDesign) << R"sv(
module imm_assume(input clk, input a, output y);
  assign y = a;
  always @(posedge clk) assume (a);
endmodule
)sv";
    const auto immInfo = parseModuleFile(immDesign.string(), "imm_assume", options);
    check(immInfo.hasAssume, "hasAssume detects immediate assume");

    const auto concDesign = scratch / "conc_assume.sv";
    std::ofstream(concDesign) << R"sv(
module conc_assume(input clk, input a, output y);
  assign y = a;
  assume property (@(posedge clk) a);
endmodule
)sv";
    const auto concInfo = parseModuleFile(concDesign.string(), "conc_assume", options);
    check(concInfo.hasAssume, "hasAssume detects concurrent assume property");
}

void checkAttributes(const fs::path& scratch) {
    const auto design = scratch / "attrs.sv";
    std::ofstream(design) << R"sv(
module param_leaf #(parameter int W = 4, parameter int EN = 1) (
  input clk,
  output logic [W-1:0] q
);
  (* anyseq = EN *) logic [W-1:0] r;
  always @(posedge clk) q <= r;
endmodule

module attrs(input clk, output logic [7:0] out);
  (* anyseq *) logic [3:0] seq_bare;
  (* anyseq = 1 *) logic [1:0] seq_one;
  (* anyseq = 0 *) logic [7:0] seq_zero;
  (* anyconst *) logic [2:0] const_bare;
  (* anyconst = 1 *) logic [4:0] const_one;
  (* anyconst = 0 *) logic [7:0] const_zero;
  (* anyseq = 0, anyconst = 1 *) logic [5:0] mixed_const;
  wire [3:0] q4;
  wire [7:0] q8;
  wire [3:0] q0;
  param_leaf #(.W(4), .EN(1)) u4(.clk(clk), .q(q4));
  param_leaf #(.W(8), .EN(1)) u8(.clk(clk), .q(q8));
  param_leaf #(.W(4), .EN(0)) u0(.clk(clk), .q(q0));
  always @(posedge clk)
    out <= {4'b0, seq_bare} ^ {6'b0, seq_one} ^ seq_zero ^
           {5'b0, const_bare} ^ {3'b0, const_one} ^ const_zero ^
           {2'b0, mixed_const} ^ {4'b0, q4} ^ q8 ^ {4'b0, q0};
endmodule
)sv";

    FrontendOptions options;
    options.autoDiscoverSiblings = false;
    std::vector<ElaboratedInstance> instances;
    const auto info = parseModuleFile(design.string(), "attrs", options, &instances);

    auto findReg = [&](const std::string& name) -> const FreeReg* {
        for (const auto& r : info.freeRegs)
            if (r.name == name) return &r;
        return nullptr;
    };

    check(findReg("seq_bare") != nullptr && findReg("seq_bare")->kind == "anyseq" &&
              findReg("seq_bare")->width == 4,
          "(* anyseq *) is treated as anyseq");
    check(findReg("seq_one") != nullptr && findReg("seq_one")->kind == "anyseq" &&
              findReg("seq_one")->width == 2,
          "(* anyseq = 1 *) is treated as anyseq");
    check(findReg("seq_zero") == nullptr,
          "(* anyseq = 0 *) is NOT treated as a free register");
    check(findReg("const_bare") != nullptr && findReg("const_bare")->kind == "anyconst" &&
              findReg("const_bare")->width == 3,
          "(* anyconst *) is treated as anyconst");
    check(findReg("const_one") != nullptr && findReg("const_one")->kind == "anyconst" &&
              findReg("const_one")->width == 5,
          "(* anyconst = 1 *) is treated as anyconst");
    check(findReg("const_zero") == nullptr,
          "(* anyconst = 0 *) is NOT treated as a free register");
    check(findReg("mixed_const") != nullptr && findReg("mixed_const")->kind == "anyconst" &&
              findReg("mixed_const")->width == 6,
          "(* anyseq = 0, anyconst = 1 *) evaluates to anyconst");
    check(info.freeRegs.size() == 5,
          "exactly 5 active free registers in top (got " +
              std::to_string(info.freeRegs.size()) + ")");

    const auto* u4 = findInstance(instances, "u4");
    const auto* u8 = findInstance(instances, "u8");
    const auto* u0 = findInstance(instances, "u0");
    check(u4 != nullptr && u4->freeRegs.size() == 1 && u4->freeRegs[0].width == 4,
          "parameterized child u4 resolves freeReg width 4");
    check(u8 != nullptr && u8->freeRegs.size() == 1 && u8->freeRegs[0].width == 8,
          "parameterized child u8 resolves freeReg width 8");
    check(u0 != nullptr && u0->freeRegs.empty(),
          "parameterized child u0 with (* anyseq = 0 *) has no freeRegs");
}

void checkMultiFileAndPreprocessor(const fs::path& scratch) {
    check(normalizeDefineForSlang("FOO") == "FOO=",
          "normalizeDefineForSlang turns bare FOO into FOO= (empty)");
    check(normalizeDefineForSlang("FOO=1") == "FOO=1",
          "normalizeDefineForSlang preserves FOO=1");
    check(normalizeDefineForSlang("FOO=") == "FOO=",
          "normalizeDefineForSlang preserves FOO=");

    const auto mfDir = scratch / "multifile";
    const auto incDir = mfDir / "inc";
    fs::create_directories(incDir);

    std::ofstream(incDir / "defs.vh") << "`define EXTRA_W 4\n";
    std::ofstream(mfDir / "rel.vh") << "`define BASE_W 2\n";
    std::ofstream(mfDir / "sub.sv") << R"sv(
module sub #(parameter int W = 4) (input [W-1:0] a, output [W-1:0] y);
  assign y = a;
endmodule
)sv";
    // Previous SMART output in the same directory must be ignored by sibling discovery.
    std::ofstream(mfDir / "top_assertion.sv") << R"sv(
// Generated by SMART 1.0
module top(input x, output y);
  assign y = x;
endmodule
)sv";
    const auto topFile = mfDir / "top.sv";
    std::ofstream(topFile) << R"sv(
`include "rel.vh"
`include "defs.vh"
module top(
  input [`BASE_W + `EXTRA_W - 1 : 0] a,
  output [`BASE_W + `EXTRA_W - 1 : 0] y
);
`ifdef GUARD
  localparam int HAS_GUARD = 1;
`else
  localparam int HAS_GUARD = 0;
`endif
  // If BARE_FLAG expands to empty (matching EBMC & Verilator), `1 + + 0` == 1.
  // If BARE_FLAG expanded to `1` (slang default), `1 + 1 + 0` == 2!
  localparam int BARE_VAL = 1 + `BARE_FLAG + 0;
  localparam int EXPLICIT_VAL = `EXPLICIT_MACRO;
  sub #(.W(`BASE_W + `EXTRA_W)) u_sub(.a(a), .y(y));
endmodule
)sv";

    {
        FrontendOptions options;
        options.autoDiscoverSiblings = true;
        options.includePaths = {incDir.string()};
        options.defines = {"GUARD", "BARE_FLAG", "EXPLICIT_MACRO=7"};
        std::vector<ElaboratedInstance> instances;
        std::vector<std::string> inputs;
        const auto info = parseModuleFile(topFile.string(), "top", options, &instances, &inputs);

        check(info.top == "top", "multi-file design with relative & -I includes elaborates");
        check(info.ports.size() == 2 && info.ports[0].width == 6,
              "relative include (2) + -I include (4) resolves port width 6");
        check(info.params.count("HAS_GUARD") && info.params.at("HAS_GUARD") == 1,
              "bare -D GUARD satisfies `ifdef GUARD");
        check(info.params.count("BARE_VAL") && info.params.at("BARE_VAL") == 1,
              "bare -D BARE_FLAG expands to empty (EBMC/Verilator parity, not 1)");
        check(info.params.count("EXPLICIT_VAL") && info.params.at("EXPLICIT_VAL") == 7,
              "-D EXPLICIT_MACRO=7 expands to 7");
        check(instances.size() == 1 && instances[0].path == "u_sub",
              "sibling module sub.sv discovered and elaborated");
        check(inputs.size() == 2,
              "top_assertion.sv skipped during sibling discovery (inputs=" +
                  std::to_string(inputs.size()) + ")");
    }

    // Explicit -D BARE_FLAG=1 must expand to 1 -> BARE_VAL == 2.
    {
        FrontendOptions options;
        options.autoDiscoverSiblings = true;
        options.includePaths = {incDir.string()};
        options.defines = {"GUARD", "BARE_FLAG=1", "EXPLICIT_MACRO=7"};
        const auto info = parseModuleFile(topFile.string(), "top", options);
        check(info.params.count("BARE_VAL") && info.params.at("BARE_VAL") == 2,
              "explicit -D BARE_FLAG=1 expands to 1 (BARE_VAL == 2)");
    }

    // Cross-file `define and `undef across ordered inputs share a single
    // compilation unit (matching EBMC and SimPrep).
    {
        const auto cuDir = scratch / "shared_cu";
        fs::create_directories(cuDir);
        const auto defsFile = cuDir / "defs.sv";
        const auto undefsFile = cuDir / "undefs.sv";
        const auto cuTopFile = cuDir / "cu_top.sv";
        std::ofstream(defsFile) << "`define WIDE\n`define DROP_ME\n";
        std::ofstream(undefsFile) << "`undef DROP_ME\n";
        std::ofstream(cuTopFile) << R"sv(
module cu_top(
`ifdef WIDE
  input [7:0] a,
  output [7:0] y
`else
  input [3:0] a,
  output [3:0] y
`endif
);
`ifdef DROP_ME
  localparam int DROPPED = 1;
`else
  localparam int DROPPED = 0;
`endif
  assign y = a;
endmodule
)sv";
        FrontendOptions options;
        options.autoDiscoverSiblings = false;
        options.extraFiles = {undefsFile.string(), cuTopFile.string()};
        const auto info = parseModuleFile(defsFile.string(), "cu_top", options);
        check(info.ports.size() == 2 && info.ports[0].width == 8 && info.ports[1].width == 8,
              "cross-file `define in shared CU selects 8-bit ports");
        check(info.params.count("DROPPED") && info.params.at("DROPPED") == 0,
              "cross-file `undef in shared CU clears macro for subsequent files");
    }
}

void checkInstancePorts(const fs::path& scratch) {
    const auto file = scratch / "ports_and_drivers.sv";
    std::ofstream(file) << R"sv(
typedef struct packed { logic last; logic [6:0] data; } beat_t;
module src(input clk, output logic v, output logic [7:0] w);
  assign v = clk; assign w = '0;
endmodule
module dst #(parameter type T = logic)(input clk, input logic v, input T [1:0] t,
    input logic [0:1][3:0] a, input logic x, output logic r, output logic [1:0] two,
    input logic signed [3:0] low);
  assign r = v ^ x; assign two = '0;
endmodule
module duo(input clk, input logic x, output logic r);
  logic v0, v1, vv, sel, xx;
  logic [7:0] w0, w1, kept;
  src s0(clk, v0, w0);
  if (1) begin : gen
    src s1(clk, v1, w1);
    always_comb if (sel) kept = w1; else kept = '0;
  end
  wire both = v0 && v1;
  assign vv = both;
  assign sel = v0;
  assign xx = x;
  dst #(.T(beat_t)) d(.clk, .v(vv), .t({kept, w1}), .a(w0), .x(xx), .r(r), .two(), .low('0));
endmodule
)sv";
    FrontendOptions options;
    options.autoDiscoverSiblings = false;
    std::vector<ElaboratedInstance> instances;
    (void)parseModuleFile(file.string(), "duo", options, &instances);
    const auto* dst = findInstance(instances, "d");
    check(dst != nullptr && dst->ports.size() == 8, "every port of an instance is listed");
    if (dst == nullptr || dst->ports.size() != 8) return;
    const auto slices = [&](int port) {
        std::string text;
        for (const auto& s : dst->ports[port].slices)
            text += s.select + ":" + std::to_string(s.width) + "@" + std::to_string(s.lsb) + " ";
        return text;
    };
    const auto drivers = [&](int port) {
        std::string text;
        for (const auto& driver : dst->ports[port].drivers) text += driver + " ";
        return text;
    };
    check(slices(1) == ":1@0 ", "a scalar port is one slice");
    check(slices(2) == "[0].data:7@0 [0].last:1@7 [1].data:7@8 [1].last:1@15 ",
          "an array of structs is split into its fields: " + slices(2));
    check(slices(3) == "[1]:4@0 [0]:4@4 ", "an ascending range counts from its low end: " + slices(3));
    check(dst->ports[7].slices.front().isSigned && !dst->ports[3].slices.front().isSigned,
          "a slice knows whether its type is signed");
    check(slices(6) == "[0]:1@0 [1]:1@1 ", "two bits are two flags: " + slices(6));
    check(drivers(1) == "gen.s1 s0 " && drivers(2) == "gen.s1 s0 " && drivers(3) == "s0 ",
          "drivers are found through assignments, initializers and conditions: " + drivers(1) + "/ " +
              drivers(2) + "/ " + drivers(3));
    check(drivers(4).empty() && !dst->ports[5].isInput && dst->ports[5].drivers.empty(),
          "what the enclosing module's own input drives has no driver beside it");
}

void checkErrorHandling(const fs::path& scratch) {
    auto expectThrow = [](auto&& fn, const std::string& what) {
        try {
            fn();
            check(false, what + " (did not throw)");
        } catch (const std::exception&) {
            check(true, what);
        }
    };

    // Ambiguous flattened .path collision: escaped `\x.y ` vs nested `x.y`.
    {
        const auto collideFile = scratch / "collide.sv";
        std::ofstream(collideFile) << R"sv(
module leaf(input a, output y);
  assign y = a;
endmodule
module mid(input a, output y);
  leaf y(.a(a), .y(y));
endmodule
module collide(input a, output y1, output y2);
  leaf \x.y (.a(a), .y(y1));
  mid x(.a(a), .y(y2));
endmodule
)sv";
        bool threw = false;
        std::string msg;
        try {
            FrontendOptions opts;
            opts.autoDiscoverSiblings = false;
            std::vector<ElaboratedInstance> instances;
            (void)parseModuleFile(collideFile.string(), "collide", opts, &instances);
        } catch (const std::exception& e) {
            threw = true;
            msg = e.what();
        }
        check(threw && msg.find("ambiguous elaborated instance path 'x.y'") != std::string::npos,
              "escaped \\x.y colliding with nested x.y fails closed (" + msg + ")");
    }

    expectThrow(
        [&]() {
            FrontendOptions opts;
            opts.autoDiscoverSiblings = false;
            (void)parseModuleFile((scratch / "does_not_exist.sv").string(), "missing", opts);
        },
        "missing file fails closed");

    const auto badSyntax = scratch / "bad_syntax.sv";
    std::ofstream(badSyntax) << "module bad(input a; output y) assign y = ; endmodule\n";
    expectThrow(
        [&]() {
            FrontendOptions opts;
            opts.autoDiscoverSiblings = false;
            (void)parseModuleFile(badSyntax.string(), "bad", opts);
        },
        "syntax error fails closed");

    const auto singleMod = scratch / "single.sv";
    std::ofstream(singleMod) << "module only_one(input a, output y); assign y = a; endmodule\n";
    expectThrow(
        [&]() {
            FrontendOptions opts;
            opts.autoDiscoverSiblings = false;
            (void)parseModuleFile(singleMod.string(), "nonexistent_top", opts);
        },
        "missing top module fails closed");

    const auto twoTops = scratch / "two_tops.sv";
    std::ofstream(twoTops) << R"sv(
module m1(input a, output y); assign y = a; endmodule
module m2(input a, output y); assign y = a; endmodule
)sv";
    expectThrow(
        [&]() {
            FrontendOptions opts;
            opts.autoDiscoverSiblings = false;
            (void)parseModuleFile(twoTops.string(), "", opts);
        },
        "ambiguous multiple top modules fail closed when top is omitted");
}

}  // namespace

int main() {
    const auto scratch =
        fs::temp_directory_path() /
        ("smart-slang-frontend-" + std::to_string(static_cast<long>(::getpid())));
    fs::create_directories(scratch);

    checkGates(scratch);
    checkNames(scratch);
    checkPortsParamsAssumes(scratch);
    checkAttributes(scratch);
    checkMultiFileAndPreprocessor(scratch);
    checkInstancePorts(scratch);
    checkErrorHandling(scratch);

    std::error_code error;
    fs::remove_all(scratch, error);

    if (failures != 0) {
        std::cout << failures << " slang frontend test(s) failed\n";
        return 1;
    }
    std::cout << "all slang frontend tests passed\n";
    return 0;
}
