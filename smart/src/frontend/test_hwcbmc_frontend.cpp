// Regression tests for the hw-cbmc frontend's elaborated instance list.

#include "HwcbmcFrontend.h"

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
  wire n, m;
  nor g1(n, a, b);
  nand g2(m, n, a);
  not g3(p, m);
  leaf u(CK, m, );
  always @(posedge CK) q <= n;
endmodule
)sv";

    std::vector<smart::frontend::ElaboratedInstance> instances;
    try {
        smart::frontend::HwcbmcOptions options;
        const auto info =
            smart::frontend::parseModuleFile(design.string(), "gates", options, &instances);
        check(info.top == "gates", "a design with gate primitives elaborates");
        check(instances.size() == 1, "gate primitives are not listed as instances");
        check(!instances.empty() && instances.front().path == "u" &&
                  instances.front().module == "leaf" &&
                  instances.front().freeRegs.size() == 1,
              "a module instance beside gate primitives keeps its free register");
    } catch (const std::exception& e) {
        check(false, std::string("a design with gate primitives elaborates: ") + e.what());
    }

    std::error_code error;
    fs::remove_all(scratch, error);

    if (failures != 0) {
        std::cout << failures << " hw-cbmc frontend test(s) failed\n";
        return 1;
    }
    std::cout << "all hw-cbmc frontend tests passed\n";
    return 0;
}
