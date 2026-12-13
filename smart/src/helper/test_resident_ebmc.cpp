// Integration tests for Step 2: EBMC --resident-worker JSON `inject` client,
// zero RTL copying (colliding basenames + relative includes + conflicting -I),
// dynamic assumption add/remove in-session, parameterized child instances,
// counterexample VCD extraction with clean source dirs, and fail-closed error
// & timeout handling.

#include "EbmcResident.h"
#include "../emit/AssertionWriter.h"

#include <chrono>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>

namespace fs = std::filesystem;
using namespace smart::helper;
using namespace smart::emit;

namespace {

int failures = 0;

void check(bool condition, const std::string& what) {
    if (condition) {
        std::cout << "ok  " << what << "\n";
    } else {
        std::cout << "FAIL " << what << "\n";
        ++failures;
    }
}

void writeText(const fs::path& path, const std::string& content) {
    fs::create_directories(path.parent_path());
    std::ofstream out(path);
    if (!out) throw std::runtime_error("cannot write " + path.string());
    out << content;
}

std::size_t countFilesRecursive(const fs::path& dir) {
    std::size_t count = 0;
    for (const auto& entry : fs::recursive_directory_iterator(dir)) {
        if (entry.is_regular_file()) ++count;
    }
    return count;
}

// 1. Multi-file RTL with colliding basenames (a/sub.sv, b/sub.sv), relative
//    `include "cfg.vh", and conflicting -I alt/cfg.vh (src/cfg.vh must win
//    with zero RTL copying and zero stray files in user RTL dirs).
void testCollidingBasenamesRelativeIncludesAndConflictHeader(const fs::path& root) {
    const auto rtlDir = root / "multi_collide" / "src";
    const auto altDir = root / "multi_collide" / "alt";
    const auto scratchDir = root / "multi_collide" / "scratch";

    writeText(rtlDir / "cfg.vh", "`define CFG_VAL 4'd5\n");
    writeText(altDir / "cfg.vh", "`define CFG_VAL 4'd0\n");

    const auto subA = rtlDir / "a" / "sub.sv";
    writeText(subA,
              "module sub_a(input [3:0] x, output [3:0] y);\n"
              "  assign y = x | 4'd1;\n"
              "endmodule\n");

    const auto subB = rtlDir / "b" / "sub.sv";
    writeText(subB,
              "module sub_b(input [3:0] x, output [3:0] y);\n"
              "  assign y = x | 4'd4;\n"
              "endmodule\n");

    const auto topFile = rtlDir / "top.sv";
    writeText(topFile,
              "`include \"cfg.vh\"\n"
              "module multi_top(input clk, input [3:0] x, output [3:0] y, output [3:0] cfg);\n"
              "  wire [3:0] mid;\n"
              "  sub_a u_a(.x(x), .y(mid));\n"
              "  sub_b u_b(.x(mid), .y(y));\n"
              "  assign cfg = `CFG_VAL;\n"
              "endmodule\n");

    const auto beforeCount = countFilesRecursive(rtlDir);

    CheckOptions opts;
    opts.topModule = "multi_top";
    opts.clock = "clk";
    opts.unbounded = true;
    opts.scratchDir = scratchDir.string();
    opts.includeDirs = {altDir.string()};
    opts.extraFiles = {subA.string(), subB.string(), topFile.string()};
    opts.designFileIndex = opts.extraFiles.size();

    const auto results = checkAssertions(
        "",
        {"cfg == 4'd5", "cfg == 4'd0", "(y & 4'd5) == 4'd5"},
        opts);

    check(results.size() == 3 &&
              results[0].status == CheckStatus::Verified &&
              results[1].status == CheckStatus::Refuted &&
              results[2].status == CheckStatus::Verified,
          "colliding basenames (a/sub.sv, b/sub.sv) + src/cfg.vh beats -I alt/cfg.vh via resident worker");
    check(countFilesRecursive(rtlDir) == beforeCount,
          "zero stray files written into original RTL directory tree");
}

// 2. Dynamic JSON `inject`: REFUTED -> add matching assumption -> PROVED ->
//    remove assumption in same session -> REFUTED.
void testDynamicAssumptionsInSameSession(const fs::path& root) {
    const auto rtlDir = root / "dyn_assume" / "rtl";
    const auto scratchDir = root / "dyn_assume" / "scratch";

    const auto dutFile = rtlDir / "seq_dut.sv";
    writeText(dutFile,
              "module seq_dut(input clk, input [3:0] a, output reg [3:0] y);\n"
              "  always @(posedge clk) y <= a;\n"
              "endmodule\n");

    ResidentOpenOptions openOpts;
    openOpts.files = {dutFile.string()};
    openOpts.topModule = "seq_dut";
    openOpts.scratchDir = scratchDir.string();

    EbmcResident resident(openOpts);
    std::string openErr;
    check(resident.open(&openErr), "resident worker opens seq_dut: " + openErr);

    ResidentCheckOptions checkOpts;
    checkOpts.unbounded = true;

    const auto r1 = resident.checkAssertion("seq_dut", "a == 4'd5", "clk", "p_dyn", checkOpts);
    check(r1.status == EbmcStatus::Refuted,
          "assertion a == 4'd5 is REFUTED without assumption");

    const auto asmLabel = resident.addAssumption("seq_dut", "a == 4'd5", "clk");
    const auto r2 = resident.checkAssertion("seq_dut", "a == 4'd5", "clk", "p_dyn", checkOpts);
    check(r2.status == EbmcStatus::Verified,
          "same assertion is PROVED after adding matching assumption in same session");

    check(resident.removeAssumption(asmLabel), "removeAssumption removes the active assumption");
    const auto r3 = resident.checkAssertion("seq_dut", "a == 4'd5", "clk", "p_dyn", checkOpts);
    check(r3.status == EbmcStatus::Refuted,
          "same assertion returns to REFUTED after removing assumption in same session");

    resident.close();
}

// 3. Parameterized child instances: u4 PROVED vs u8 REFUTED, plus VCD
//    counterexample extraction scoped to top.u8 with zero stray files in RTL dir.
void testParameterizedChildAndCounterexampleVcd(const fs::path& root) {
    const auto rtlDir = root / "param_child" / "rtl";
    const auto scratchDir = root / "param_child" / "scratch";

    const auto childFile = rtlDir / "child.sv";
    writeText(childFile,
              "module child #(parameter W = 4, parameter INVERT = 0) (\n"
              "  input clk,\n"
              "  input [W-1:0] a,\n"
              "  output [W-1:0] y\n"
              ");\n"
              "  wire [W-1:0] internal_w = INVERT ? ~a : a;\n"
              "  assign y = internal_w;\n"
              "endmodule\n");

    const auto topFile = rtlDir / "top.sv";
    writeText(topFile,
              "module top(\n"
              "  input clk,\n"
              "  input [3:0] a4, output [3:0] y4,\n"
              "  input [7:0] a8, output [7:0] y8\n"
              ");\n"
              "  child #(.W(4), .INVERT(0)) u4(.clk(clk), .a(a4), .y(y4));\n"
              "  child #(.W(8), .INVERT(1)) u8(.clk(clk), .a(a8), .y(y8));\n"
              "endmodule\n");

    const auto beforeCount = countFilesRecursive(rtlDir);

    ResidentOpenOptions openOpts;
    openOpts.files = {childFile.string(), topFile.string()};
    openOpts.topModule = "top";
    openOpts.scratchDir = scratchDir.string();

    EbmcResident resident(openOpts);
    std::string openErr;
    check(resident.open(&openErr), "resident worker opens parameterized hierarchy: " + openErr);

    ResidentCheckOptions bmcOpts;
    bmcOpts.unbounded = false;
    bmcOpts.bound = 4;

    // Low-level checkRaw verifies per-instance verdicts: top.u4 PROVED_WITH_BOUND, top.u8 REFUTED.
    const auto raw = resident.checkRaw(
        {{"child", formatResidentPropertyItem("assert", "p_inst", "y == a", "clk")}},
        bmcOpts);
    bool u4Proved = false, u8Refuted = false;
    for (const auto& p : raw.properties) {
        if (p.name == "top.u4.p_inst" &&
            (p.status == "PROVED" || p.status == "PROVED_WITH_BOUND"))
            u4Proved = true;
        if (p.name == "top.u8.p_inst" &&
            (p.status == "REFUTED" || p.status == "REFUTED_WITH_BOUND"))
            u8Refuted = true;
    }
    check(raw.ok && u4Proved && u8Refuted,
          "parameterized child reports top.u4 PROVED and top.u8 REFUTED");

    // High-level checkAssertion with preferredScope="top.u4" must NOT leak top.u8's VCD!
    const auto traceU4 = (scratchDir / "u4_cex.vcd").string();
    const auto resU4 = resident.checkAssertion(
        "child", "y == a", "clk", "p_u4", bmcOpts, traceU4, "top.u4");
    check(resU4.status == EbmcStatus::Refuted && resU4.counterexample.empty() &&
              !fs::exists(traceU4),
          "preferredScope top.u4 does not leak top.u8 counterexample");

    // High-level checkAssertion with preferredScope="top.u8" extracts a non-empty VCD!
    const auto traceU8 = (scratchDir / "u8_cex.vcd").string();
    const auto resU8 = resident.checkAssertion(
        "child", "y == a", "clk", "p_u8", bmcOpts, traceU8, "top.u8");
    check(resU8.status == EbmcStatus::Refuted && resU8.counterexample == traceU8 &&
              fs::is_regular_file(traceU8) && fs::file_size(traceU8) > 0,
          "preferredScope top.u8 extracts non-empty VCD counterexample into scratchDir");

    // y == internal_w holds for BOTH u4 and u8 under k-induction!
    ResidentCheckOptions kindOpts;
    kindOpts.unbounded = true;
    const auto resBoth = resident.checkAssertion("child", "y == internal_w", "clk", "p_both", kindOpts);
    check(resBoth.status == EbmcStatus::Verified,
          "y == internal_w is PROVED for both parameterized instances");

    check(countFilesRecursive(rtlDir) == beforeCount,
          "parameterized check + VCD extraction leaves original RTL directory untouched");

    resident.close();
}

// 4. Fail-closed error handling: macro (`) rejected by verilog_inject must return
//    Error (NEVER Verified), and the session stays clean for subsequent checks.
void testInjectErrorFailClosedAndCleanTeardown(const fs::path& root) {
    const auto rtlDir = root / "err_handling" / "rtl";
    const auto scratchDir = root / "err_handling" / "scratch";

    const auto dutFile = rtlDir / "simple.sv";
    writeText(dutFile,
              "module simple(input clk, input [3:0] a, output [3:0] y);\n"
              "  assign y = a;\n"
              "endmodule\n");

    ResidentOpenOptions openOpts;
    openOpts.files = {dutFile.string()};
    openOpts.topModule = "simple";
    openOpts.scratchDir = scratchDir.string();

    EbmcResident resident(openOpts);
    std::string openErr;
    check(resident.open(&openErr), "resident worker opens simple.sv: " + openErr);

    ResidentCheckOptions checkOpts;
    checkOpts.unbounded = true;

    // Macro in injected item is rejected by EBMC verilog_inject.cpp -> must be Error!
    const auto macroErr = resident.checkAssertion("simple", "y == `SOME_MACRO", "clk", "p_macro", checkOpts);
    check(macroErr.status == EbmcStatus::Error && !macroErr.detail.empty(),
          "macro in injected property fails closed with EbmcStatus::Error");

    // Unknown module in inject -> must be Error!
    const auto modErr = resident.checkAssertion("nonexistent_mod", "y == a", "clk", "p_mod", checkOpts);
    check(modErr.status == EbmcStatus::Error,
          "unknown target module fails closed with EbmcStatus::Error");

    // Session remains healthy after bad inject requests!
    const auto afterErr = resident.checkAssertion("simple", "y == a", "clk", "p_ok", checkOpts);
    check(afterErr.status == EbmcStatus::Verified,
          "resident session stays clean and proves subsequent valid property");

    // Explicit close + destructor double-close is safe (zero zombies).
    resident.close();
    check(!resident.isOpen(), "resident session reports closed after close()");
}

// 5. Deterministic timeout handling & clean child reaping (zero zombies).
void testTimeoutAndCleanReaping(const fs::path& root) {
    const auto dir = root / "timeout_test";
    const auto mockEbmc = dir / "mock_slow_ebmc.sh";
    const auto pidFile = dir / "child.pid";
    writeText(mockEbmc,
              "#!/bin/sh\n"
              "echo $$ > '" + pidFile.string() + "'\n"
              "while IFS= read -r line; do\n"
              "  case \"$line\" in\n"
              "    *open_design*) echo '{\"id\":1,\"ok\":true,\"protocol\":1,\"top\":\"t\",\"ebmc_version\":\"mock\",\"worker_state\":\"clean\"}' ;;\n"
              "    *check*) sleep 30 ;;\n"
              "    *close*) echo '{\"id\":3,\"ok\":true}'; exit 0 ;;\n"
              "  esac\n"
              "done\n");
    fs::permissions(mockEbmc, fs::perms::owner_all | fs::perms::group_read | fs::perms::group_exec);

    const auto dutFile = dir / "dummy.sv";
    writeText(dutFile, "module t(input clk, input a); endmodule\n");

    ResidentOpenOptions openOpts;
    openOpts.ebmc = mockEbmc.string();
    openOpts.files = {dutFile.string()};
    openOpts.topModule = "t";
    openOpts.scratchDir = (dir / "scratch").string();

    EbmcResident resident(openOpts);
    std::string openErr;
    check(resident.open(&openErr, 5), "mock slow worker opens cleanly: " + openErr);

    ResidentCheckOptions checkOpts;
    checkOpts.unbounded = true;
    checkOpts.timeoutSeconds = 1;

    const auto t0 = std::chrono::steady_clock::now();
    const auto res = resident.checkAssertion("t", "a == 1'b1", "clk", "p_slow", checkOpts);
    const auto elapsedMs = std::chrono::duration_cast<std::chrono::milliseconds>(
        std::chrono::steady_clock::now() - t0).count();

    check(res.status == EbmcStatus::TimedOut && elapsedMs < 5000,
          "hanging worker times out promptly with EbmcStatus::TimedOut");
    check(!resident.isOpen(), "timed-out worker is closed and reaped");
}

}  // namespace

int main(int argc, char** argv) {
    const fs::path root = argc > 1
        ? fs::path(argv[1])
        : (fs::current_path() / "resident-ebmc-test");

    std::error_code ec;
    fs::remove_all(root, ec);
    fs::create_directories(root);

    if (!supportsResidentWorker()) {
        std::cout << "SKIP: EBMC binary at " << ebmcExecutable()
                  << " does not support --resident-worker\n";
        return 0;
    }

    try {
        testCollidingBasenamesRelativeIncludesAndConflictHeader(root);
        testDynamicAssumptionsInSameSession(root);
        testParameterizedChildAndCounterexampleVcd(root);
        testInjectErrorFailClosedAndCleanTeardown(root);
        testTimeoutAndCleanReaping(root);
    } catch (const std::exception& e) {
        std::cerr << "UNCAUGHT EXCEPTION: " << e.what() << "\n";
        return 1;
    }

    fs::remove_all(root, ec);

    if (failures != 0) {
        std::cout << failures << " resident EBMC test(s) failed\n";
        return 1;
    }
    std::cout << "all resident EBMC tests passed\n";
    return 0;
}
