// Regression tests for the hw-cbmc frontend's elaborated instance list, the
// SV references the simulation driver uses, and the top's own variables.

#include "HwcbmcFrontend.h"

#include <algorithm>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>

#include <unistd.h>

namespace {

namespace fs = std::filesystem;

int failures = 0;

void check(bool condition, const std::string& what) {
    if (condition) {
        std::cout << "ok  " << what << "\n";
    } else {
        std::cout << "FAIL " << what << "\n";
        ++failures;
    }
}

const smart::frontend::ElaboratedInstance* find(
    const std::vector<smart::frontend::ElaboratedInstance>& instances, const std::string& path) {
    for (const auto& instance : instances)
        if (instance.path == path) return &instance;
    return nullptr;
}

void checkReference(const std::vector<smart::frontend::ElaboratedInstance>& instances,
                    const std::string& path, const std::string& reference,
                    const std::string& what) {
    const auto* instance = find(instances, path);
    check(instance != nullptr && instance->reference == reference,
          what + " (" + path + " -> " + (instance ? instance->reference : "missing") + ")");
}

#if SMART_EXTERNAL_HWCBMC
// The shared EBMC frontend: every naming case the simulator must resolve.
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
#else
// The bundled hw-cbmc: named generate loops and nested instances.
const char* const kNames = R"sv(
module leaf(input clk, input d, output reg q);
  (* anyseq *) reg r;
  always @(posedge clk) q <= r ^ d;
endmodule
module mid(input clk, input d, output q);
  leaf m(clk, d, q);
endmodule
module names(input clk, input d, output [7:0] q, output [1:0] o);
  genvar i, j;
  (* anyconst *) reg e;
  reg [3:0] cnt;
  reg [7:0] mem [0:3];
  reg [99:0] wide;
  always @(posedge clk) cnt <= cnt + {3'b0, e};
  assign o = cnt[1:0];
  for (i = 0; i < 2; i = i + 1) begin : outer
    for (j = 0; j < 2; j = j + 1) begin : inner
      if (j == 0) begin : yes leaf u(clk, d, q[i*2+j]); end
    end
  end
  mid w(clk, d, q[5]);
  leaf \x.y (clk, d, q[6]);
endmodule
)sv";
#endif

void checkNames(const fs::path& scratch) {
    const auto design = scratch / "names.sv";
    std::ofstream(design) << kNames;
    std::vector<smart::frontend::ElaboratedInstance> instances;
    smart::frontend::ModuleInfo info;
    try {
        smart::frontend::HwcbmcOptions options;
        options.autoDiscoverSiblings = false;
        info = smart::frontend::parseModuleFile(design.string(), "names", options, &instances);
    } catch (const std::exception& e) {
        check(false, std::string("the naming design elaborates: ") + e.what());
        return;
    }

#if SMART_EXTERNAL_HWCBMC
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
    checkReference(instances, "sl[0].u", "\\sl [0].\\u ",
                   "the same, on one line");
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
    check(instances.size() == 22, "every module instance is listed");
#else
    checkReference(instances, "outer[1].inner[0].yes.u",
                   "\\outer [1].\\inner [0].\\yes .\\u ", "nested loop iterations are indexed");
    checkReference(instances, "w.m", "\\w .\\m ", "an instance inside an instance");
    checkReference(instances, "x.y", "\\x.y ", "an escaped instance name keeps its dot");
    std::string paths;
    for (const auto& instance : instances) paths += " " + instance.path + ":" + instance.module;
    check(instances.size() == 5, "every module instance is listed (got" + paths + ")");
#endif
    const auto* nested = find(instances, "w.m");
    if (nested == nullptr) nested = find(instances, "outer[5].w.m");
    check(nested != nullptr && nested->module == "leaf" && nested->freeRegs.size() == 1 &&
              nested->freeRegs.front().width == 1 && nested->inputs.size() == 2,
          "a nested instance carries its module's free register and inputs");

    std::vector<std::string> names;
    for (const auto& variable : info.variables)
        names.push_back(variable.name + ":" + std::to_string(variable.width) +
                        (variable.isPort ? ":port" : ""));
    std::string listed;
    for (const auto& name : names) listed += " " + name;
#if SMART_EXTERNAL_HWCBMC
    const std::vector<std::string> expected{"cnt:4", "esc.reg:1", "o:2:port", "p:13", "q:8:port"};
#else
    const std::vector<std::string> expected{"cnt:4", "e:1", "o:2:port", "q:8:port"};
#endif
    check(names == expected,
          "variables: scalar non-inputs of at most 64 bits, sorted (got" + listed + ")");
}

}  // namespace

int main() {
    const auto scratch =
        fs::temp_directory_path() /
        ("smart-hwcbmc-frontend-" + std::to_string(static_cast<long>(::getpid())));
    fs::create_directories(scratch);

    // Gate primitives are module instances in the symbol table with no
    // Verilog::<gate> module symbol behind them. Listing instances used to
    // look that symbol up and abort on any ISCAS-style netlist. A real
    // submodule next to them must still be listed with its free register.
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

    std::vector<smart::frontend::ElaboratedInstance> instances;
    try {
        smart::frontend::HwcbmcOptions options;
        const auto info =
            smart::frontend::parseModuleFile(design.string(), "gates", options, &instances);
        check(info.top == "gates", "a design with gate primitives elaborates");
        std::string listed;
        for (const auto& instance : instances) listed += " " + instance.path + ":" + instance.module;
        check(instances.size() == 1, "gate primitives are not listed as instances (got" + listed +
                                         ")" + (options.elaborated ? "" : "; not elaborated: " +
                                                options.elaborationError));
        check(!instances.empty() && instances.front().path == "u" &&
                  instances.front().module == "leaf" &&
                  instances.front().freeRegs.size() == 1,
              "a module instance beside gate primitives keeps its free register");
    } catch (const std::exception& e) {
        check(false, std::string("a design with gate primitives elaborates: ") + e.what());
    }

    checkNames(scratch);

    std::error_code error;
    fs::remove_all(scratch, error);

    if (failures != 0) {
        std::cout << failures << " hw-cbmc frontend test(s) failed\n";
        return 1;
    }
    std::cout << "all hw-cbmc frontend tests passed\n";
    return 0;
}
