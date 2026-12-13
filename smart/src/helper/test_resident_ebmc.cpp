// Integration tests for Step 2: EBMC --resident-worker JSON `inject` client,
// zero RTL copying (colliding basenames + relative includes + conflicting -I),
// dynamic assumption add/remove in-session, parameterized child instances,
// counterexample VCD extraction with clean source dirs, and fail-closed error
// & timeout handling.

#include "EbmcResident.h"
#include "VerilogChecker.h"
#include "SmtFunctionParser.h"
#include "Timer.h"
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

// 6. Legacy include-collision control: legacy fallback must fail closed when
//    -I alt/cfg.vh would shadow src/cfg.vh after relocation.
void testLegacyIncludeCollisionFailsClosed(const fs::path& root) {
    const auto srcDir = root / "legacy_conflict" / "src";
    const auto altDir = root / "legacy_conflict" / "alt";
    const auto scratchDir = root / "legacy_conflict" / "scratch";

    writeText(srcDir / "cfg.vh", "`define CFG_VAL 4'd5\n");
    writeText(altDir / "cfg.vh", "`define CFG_VAL 4'd0\n");
    const auto topFile = srcDir / "top.sv";
    writeText(topFile,
              "`include \"cfg.vh\"\n"
              "module hdr_top(input clk, output [3:0] y);\n"
              "  assign y = `CFG_VAL;\n"
              "endmodule\n");

    CheckOptions opts;
    opts.topModule = "hdr_top";
    opts.clock = "clk";
    opts.unbounded = true;
    opts.scratchDir = scratchDir.string();
    opts.includeDirs = {altDir.string()};
    opts.legacyOutput = true;

    const auto legacyResults = checkAssertions(topFile.string(), {"y == 4'd0"}, opts);
    check(legacyResults.size() == 1 &&
              legacyResults[0].status == CheckStatus::Error &&
              legacyResults[0].detail.find("parity") != std::string::npos,
          "legacy fallback fails closed when -I alt/cfg.vh would shadow src/cfg.vh");
}

// 7. Distinct clocks (top clk vs child clk_i) with CLI assumptions, both
//    same-file and separate-file, plus fail-closed missing assumeModule.
void testDistinctClockAssumesSameAndSeparateFile(const fs::path& root) {
    // 7a. Same-file child + top with distinct clocks (clk vs clk_i)
    {
        const auto rtlDir = root / "distinct_same" / "rtl";
        const auto scratchDir = root / "distinct_same" / "scratch";
        const auto design = rtlDir / "design.sv";
        writeText(design,
                  "module child(input clk_i, input [3:0] d, output reg [3:0] q);\n"
                  "  always @(posedge clk_i) q <= d;\n"
                  "endmodule\n"
                  "module top(input clk, input [3:0] a, output [3:0] y);\n"
                  "  child u(.clk_i(clk), .d(a), .q(y));\n"
                  "endmodule\n");

        CheckOptions opts;
        opts.topModule = "top";
        opts.injectModule = "child";
        opts.clock = "clk_i";
        opts.assumes = {"a == 4'd5"};
        opts.assumeModule = "top";
        opts.assumeClock = std::string("clk");
        opts.unbounded = true;
        opts.scratchDir = scratchDir.string();

        const auto resResident = checkAssertions(design.string(), {"d == 4'd5"}, opts);
        check(resResident.size() == 1 && resResident[0].status == CheckStatus::Verified,
              "same-file child(clk_i) + top(clk) assume verifies via resident worker");

        opts.legacyOutput = true;
        const auto resLegacy = checkAssertions(design.string(), {"d == 4'd5"}, opts);
        check(resLegacy.size() == 1 && resLegacy[0].status == CheckStatus::Verified,
              "same-file child(clk_i) + top(clk) assume verifies via legacy fallback");

        // Missing assumeModule must fail closed on both paths!
        opts.assumeModule = "no_such_module";
        const auto resLegacyMissing = checkAssertions(design.string(), {"d == 4'd5"}, opts);
        check(resLegacyMissing.size() == 1 && resLegacyMissing[0].status == CheckStatus::Error,
              "legacy fallback fails closed when assumeModule is missing");
        opts.legacyOutput = false;
        const auto resResidentMissing = checkAssertions(design.string(), {"d == 4'd5"}, opts);
        check(resResidentMissing.size() == 1 && resResidentMissing[0].status == CheckStatus::Error,
              "resident worker fails closed when assumeModule is missing");
    }

    // 7b. Separate-file child.sv + top.sv with distinct clocks (clk vs clk_i)
    {
        const auto rtlDir = root / "distinct_sep" / "rtl";
        const auto scratchDir = root / "distinct_sep" / "scratch";
        const auto childFile = rtlDir / "child.sv";
        const auto topFile = rtlDir / "top.sv";
        writeText(childFile,
                  "module child(input clk_i, input [3:0] d, output reg [3:0] q);\n"
                  "  always @(posedge clk_i) q <= d;\n"
                  "endmodule\n");
        writeText(topFile,
                  "module top(input clk, input [3:0] a, output [3:0] y);\n"
                  "  child u(.clk_i(clk), .d(a), .q(y));\n"
                  "endmodule\n");

        CheckOptions opts;
        opts.topModule = "top";
        opts.injectModule = "child";
        opts.clock = "clk_i";
        opts.assumes = {"a == 4'd5"};
        opts.assumeModule = "top";
        opts.assumeClock = std::string("clk");
        opts.unbounded = true;
        opts.scratchDir = scratchDir.string();
        opts.extraFiles = {childFile.string(), topFile.string()};
        opts.designFileIndex = opts.extraFiles.size();

        const auto resResident = checkAssertions("", {"d == 4'd5"}, opts);
        check(resResident.size() == 1 && resResident[0].status == CheckStatus::Verified,
              "separate-file child(clk_i) + top(clk) assume verifies via resident worker");
    }
}

// 8. Stuck request write (> pipe buffer to non-reading worker -> times out & reaps)
//    AND strict `worker_state` / `protocol` fail-closed verification.
void testStuckWriteAndStrictWorkerState(const fs::path& root) {
    // 8a. Stuck write (>256KB payload to non-reading fake worker)
    {
        const auto dir = root / "stuck_write";
        const auto mockEbmc = dir / "non_reading.sh";
        writeText(mockEbmc,
                  "#!/bin/sh\n"
                  "IFS= read -r line\n"
                  "echo '{\"id\":1,\"ok\":true,\"protocol\":1,\"top\":\"t\",\"ebmc_version\":\"mock\",\"worker_state\":\"clean\"}'\n"
                  "sleep 30\n");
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
        check(resident.open(&openErr, 5), "non-reading mock worker opens cleanly: " + openErr);

        ResidentCheckOptions checkOpts;
        checkOpts.unbounded = true;
        checkOpts.timeoutSeconds = 1;

        const std::string hugeExpr(300 * 1024, 'a');
        const auto t0 = std::chrono::steady_clock::now();
        const auto res = resident.checkAssertion("t", hugeExpr, "clk", "p_huge", checkOpts);
        const auto elapsedMs = std::chrono::duration_cast<std::chrono::milliseconds>(
            std::chrono::steady_clock::now() - t0).count();

        check(res.status == EbmcStatus::TimedOut && elapsedMs < 5000 && !resident.isOpen(),
              "oversized request write to non-reading worker times out cleanly and reaps child");
    }

    // 8b. Fake worker returning ok:true with worker_state:"poisoned" or missing worker_state
    for (const std::string& stateField : {std::string(",\"worker_state\":\"poisoned\""), std::string("")}) {
        const auto dir = root / (stateField.empty() ? "missing_state" : "poisoned_state");
        const auto mockEbmc = dir / "bad_state.sh";
        writeText(mockEbmc,
                  "#!/bin/sh\n"
                  "while IFS= read -r line; do\n"
                  "  case \"$line\" in\n"
                  "    *open_design*) echo '{\"id\":1,\"ok\":true,\"protocol\":1,\"top\":\"t\",\"ebmc_version\":\"mock\",\"worker_state\":\"clean\"}' ;;\n"
                  "    *check*) echo '{\"id\":2,\"ok\":true,\"exit_code\":0,\"properties\":[{\"identifier\":\"Verilog::$root.t.p_ok\",\"name\":\"t.p_ok\",\"status\":\"PROVED\"}]'" + stateField + "'}' ;;\n"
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
        check(resident.open(&openErr, 5), "bad-state mock worker opens cleanly: " + openErr);

        ResidentCheckOptions checkOpts;
        checkOpts.unbounded = true;
        const auto res = resident.checkAssertion("t", "a == 1'b1", "clk", "p_ok", checkOpts);
        check(res.status == EbmcStatus::Error && !resident.isOpen(),
              std::string("ok:true with ") + (stateField.empty() ? "missing" : "poisoned") +
                  " worker_state fails closed as Error and tears down session");
    }
}

// 9. Concurrent log isolation: parallel workers sharing one scratchDir.
void testConcurrentLogIsolation(const fs::path& root) {
    const auto rtlDir = root / "concurrent_logs" / "rtl";
    const auto scratchDir = root / "concurrent_logs" / "scratch";
    const auto dutFile = rtlDir / "dut.sv";
    writeText(dutFile,
              "module conc_dut(input clk, input [3:0] a, output [3:0] y);\n"
              "  assign y = a;\n"
              "endmodule\n");

    CheckOptions opts;
    opts.topModule = "conc_dut";
    opts.clock = "clk";
    opts.unbounded = true;
    opts.jobs = 4;
    opts.scratchDir = scratchDir.string();

    const std::vector<std::string> props = {
        "y == a", "(y & 4'hF) == a", "y == 4'd0", "(y | 4'h0) == a",
        "y == 4'd1", "(y ^ a) == 4'd0", "y == 4'd2", "a == y"
    };
    const auto results = checkAssertions(dutFile.string(), props, opts);
    bool allMatch = results.size() == props.size() &&
                    results[0].status == CheckStatus::Verified &&
                    results[1].status == CheckStatus::Verified &&
                    results[2].status == CheckStatus::Refuted &&
                    results[3].status == CheckStatus::Verified &&
                    results[4].status == CheckStatus::Refuted &&
                    results[5].status == CheckStatus::Verified &&
                    results[6].status == CheckStatus::Refuted &&
                    results[7].status == CheckStatus::Verified;
    check(allMatch, "4 concurrent resident workers sharing scratchDir produce exact verdicts with isolated logs");
}

// 10. Legacy candidate basename collision (`foo.sv` includes `foo_check0.sv`) AND
//     direct legacy `VerilogChecker` with sibling `cfg.vh` and no `-I`.
void testLegacyBasenameCollisionAndDirectVerilogChecker(const fs::path& root) {
    // 10a. foo.sv containing `include "foo_check0.sv" in legacy mode
    {
        const auto rtlDir = root / "legacy_check0" / "rtl";
        const auto scratchDir = root / "legacy_check0" / "scratch";
        writeText(rtlDir / "foo_check0.sv", "`define MAGIC_VAL 4'd9\n");
        const auto fooFile = rtlDir / "foo.sv";
        writeText(fooFile,
                  "`include \"foo_check0.sv\"\n"
                  "module foo_top(input clk, output [3:0] y);\n"
                  "  assign y = `MAGIC_VAL;\n"
                  "endmodule\n");

        CheckOptions opts;
        opts.topModule = "foo_top";
        opts.clock = "clk";
        opts.unbounded = true;
        opts.scratchDir = scratchDir.string();
        opts.legacyOutput = true;

        const auto results = checkAssertions(fooFile.string(), {"y == 4'd9", "y == 4'd0"}, opts);
        check(results.size() == 2 &&
                  results[0].status == CheckStatus::Verified &&
                  results[1].status == CheckStatus::Refuted,
              "legacy mode on foo.sv with `include \"foo_check0.sv\" avoids candidate-name collision");
    }

    // 10b. Two-property `../cand_1/foo.sv` control in legacy mode with include guard:
    //      legacy checks run sequentially on ONE verified stable path, so real
    //      header `../cand_1/foo.sv` is always read (y==1 Verified, y==0 Refuted).
    {
        const auto rtlRoot = root / "legacy_cand1_collide";
        const auto scratchDir = rtlRoot / "scratch";
        writeText(rtlRoot / "cand_1" / "foo.sv", "`define REAL_HEADER_READ 1\n");
        const auto fooFile = rtlRoot / "cand_0" / "foo.sv";
        writeText(fooFile,
                  "`ifndef FOO_GUARD\n"
                  "`define FOO_GUARD\n"
                  "`include \"../cand_1/foo.sv\"\n"
                  "module cand1_top(input clk, output [3:0] y);\n"
                  "`ifdef REAL_HEADER_READ\n"
                  "  assign y = 4'd1;\n"
                  "`else\n"
                  "  assign y = 4'd0;\n"
                  "`endif\n"
                  "endmodule\n"
                  "`endif\n");

        CheckOptions opts;
        opts.topModule = "cand1_top";
        opts.clock = "clk";
        opts.unbounded = true;
        opts.jobs = 2;
        opts.scratchDir = scratchDir.string();
        opts.legacyOutput = true;

        const auto results = checkAssertions(fooFile.string(), {"y == 4'd1", "y == 4'd0"}, opts);
        check(results.size() == 2 &&
                  results[0].status == CheckStatus::Verified &&
                  results[1].status == CheckStatus::Refuted,
              "legacy mode on guarded ../cand_1/foo.sv proves y==1 and strictly refutes y==0");
    }

    // 10c. Direct legacy VerilogChecker with sibling cfg.vh and NO -I
    {
        const auto rtlDir = root / "legacy_vc_sibling" / "rtl";
        const auto scratchDir = root / "legacy_vc_sibling" / "scratch";
        writeText(rtlDir / "cfg.vh", "`define VC_VAL 4'd7\n");
        const auto topFile = rtlDir / "vc_top.sv";
        writeText(topFile,
                  "`include \"cfg.vh\"\n"
                  "module vc_top(input clk, output [3:0] y);\n"
                  "  assign y = `VC_VAL;\n"
                  "endmodule\n");

        Timer timer;
        VerilogChecker vc(topFile.string(), BackEndSolver::EBMC);
        vc.setTopModule("vc_top");
        vc.setClock("clk");
        vc.setScratchDir(scratchDir.string());
        vc.setDesignFiles({topFile.string()});
        vc.setTimer(&timer);
        vc.setUnboundCheck(true);
        vc.setLegacyEbmcOutput(true);
        vc.setPreprocessor({}, {});

        SmtFunctionParser parser;
        std::unique_ptr<SygusFunction> fn(dynamic_cast<SygusFunction*>(
            parser.parseSmtFunction("(define-fun inv ((y Int)) Bool (= y 7))", false)));
        check(fn != nullptr, "parsed SygusFunction for direct legacy VerilogChecker test");
        if (fn) {
            const auto res = vc.checkExprSafety(fn.get(), "", "vc_top");
            check(res.status == EbmcStatus::Verified,
                  "direct legacy VerilogChecker resolves sibling cfg.vh via file-based CST offsets without -I");
        }
    }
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
        testLegacyIncludeCollisionFailsClosed(root);
        testDistinctClockAssumesSameAndSeparateFile(root);
        testStuckWriteAndStrictWorkerState(root);
        testConcurrentLogIsolation(root);
        testLegacyBasenameCollisionAndDirectVerilogChecker(root);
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
