// Spec tests for the emitter and, above all, for the EBMC command builder.
// A malformed command does not announce itself: EBMC just reports the
// property unproven, and the assertion is silently dropped. That failure mode
// has already happened once here (a missing space glued `-D FORMAL` to the
// next argument), which is why it gets a test of its own (plan gotcha 7).

#include <iostream>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>

#include <unistd.h>

#include "AssertionWriter.h"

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

bool contains(const std::string& haystack, const std::string& needle) {
    return haystack.find(needle) != std::string::npos;
}

void testCommandBuilder() {
    CheckOptions options;
    options.topModule = "c17";
    options.bound = 10;

    const auto defaultCommand = ebmcCommand("design.sv", options);
    check(contains(defaultCommand, "--k-induction"),
          "the checker API defaults to k-induction");
    check(!contains(defaultCommand, "--bound"),
          "the default checker API does not silently use a bound");

    options.unbounded = false;
    const auto bounded = ebmcCommand("design.sv", options);
    check(contains(bounded, "'design.sv'"), "design file is quoted");
    check(contains(bounded, " -D FORMAL "),
          "-D FORMAL keeps a space on BOTH sides");
    check(contains(bounded, "--bound 10"), "bounded mode passes --bound");
    check(contains(bounded, "--top 'c17'"), "top module is passed");
    check(!contains(bounded, "--k-induction"), "bounded mode is not k-induction");

    options.unbounded = true;
    const auto unbounded = ebmcCommand("design.sv", options);
    check(contains(unbounded, "--k-induction"), "unbounded mode uses k-induction");
    check(!contains(unbounded, "--bound"), "and drops --bound");

    options.unbounded = false;
    options.extraFiles = {"pkg.sv", "sub.sv"};
    const auto multi = ebmcCommand("design.sv", options);
    check(contains(multi, "'pkg.sv'") && contains(multi, "'sub.sv'"),
          "extra design files are passed");

    options.topModule.clear();
    check(!contains(ebmcCommand("design.sv", options), "--top"),
          "no --top when there is no top module");

    options.ebmc = "tool's ebmc";
    const auto apostrophe = ebmcCommand("design's copy.sv", options);
    check(contains(apostrophe, "'tool'\"'\"'s ebmc'") &&
              contains(apostrophe, "'design'\"'\"'s copy.sv'"),
          "shell arguments preserve apostrophes");
}

void testInjection() {
    const std::string source =
        "// header\n"
        "module tiny_and(input a, input b, output y);\n"
        "  assign y = a & b;\n"
        "endmodule\n";

    const auto injected = injectAssertions(source, "tiny_and", {"y == (a & b)"}, "");
    check(contains(injected, "always_comb assert (y == (a & b));"),
          "assertion is injected");
    const auto assertPos = injected.find("always_comb assert");
    const auto endPos = injected.find("endmodule");
    check(assertPos < endPos, "and lands before endmodule");
    check(contains(injected, "assign y = a & b;"), "the design is left intact");

    const auto none = injectAssertions(source, "tiny_and", {}, "");
    check(none == source, "no assertions means no change at all");

    bool threw = false;
    try {
        injectAssertions(source, "not_here", {"x"}, "");
    } catch (const std::exception&) {
        threw = true;
    }
    check(threw, "a missing module is an error, not a silent no-op");
}

void testMultipleModules() {
    // The assertions belong to the TOP module, which is not necessarily the
    // first one in the file — s27 and friends declare their submodules first.
    const std::string source =
        "module dff(input clk, output q);\n"
        "endmodule\n"
        "module top(input a, output b);\n"
        "  assign b = a;\n"
        "endmodule\n";

    const auto injected = injectAssertions(source, "top", {"b == a"}, "");
    const auto assertPos = injected.find("always_comb assert");
    const auto topPos = injected.find("module top");
    check(assertPos > topPos,
          "injection targets the named module, not the first one");
}

void testOutputGuaranteeLabels() {
    namespace fs = std::filesystem;
    const auto base = fs::temp_directory_path() /
                      ("smart-emit-test-" +
                       std::to_string(static_cast<long>(::getpid())));
    const auto input = base.string() + ".sv";
    const auto output = base.string() + "-out.sv";
    {
        std::ofstream source(input);
        source << "module top; endmodule\n";
    }

    const auto readOutput = [&] {
        std::ifstream in(output);
        std::ostringstream text;
        text << in.rdbuf();
        return text.str();
    };

    writeAssertionFile(input, output, "top", {"1'b1"}, "{}",
                       VerificationMode::KInduction, 10, "");
    check(contains(readOutput(), "k-induction-proved invariant"),
          "k-induction output is labelled as an invariant");

    writeAssertionFile(input, output, "top", {"1'b1"}, "{}",
                       VerificationMode::Bounded, 17, "");
    const auto bounded = readOutput();
    check(contains(bounded, "bounded-verified assertion") &&
              contains(bounded, "not an invariant") &&
              contains(bounded, "bound 17"),
          "bounded output states its weaker guarantee");

    writeAssertionFile(input, output, "top", {"1'b1"}, "{}",
                       VerificationMode::Unchecked, 10, "");
    const auto unchecked = readOutput();
    check(contains(unchecked, "unverified candidate assertion") &&
              contains(unchecked, "prove before use"),
          "unchecked output never claims formal verification");

    std::error_code error;
    fs::remove(input, error);
    fs::remove(output, error);
}

void testCstExportTrickyEndmodule() {
    // Comments, block comments, string literals, earlier helper module, and
    // fake `// module top` comment must all be ignored by the slang CST finder.
    const std::string source =
        "// module top (fake comment before real helper)\n"
        "module helper_mod(input x, output y);\n"
        "  assign y = x;\n"
        "endmodule\n"
        "\n"
        "module top(input clk, input a, output b);\n"
        "  // endmodule inside line comment\n"
        "  /* endmodule inside\n"
        "     block comment */\n"
        "  localparam string S = \"endmodule\";\n"
        "  assign b = a;\n"
        "endmodule\n"
        "\n"
        "module trailing_mod(input z);\n"
        "endmodule\n";

    const auto injected = injectAssertions(source, "top", {"b == a"}, "clk");
    const auto assertPos = injected.find("assert property (@(posedge clk) b == a);");
    const auto strPos = injected.find("\"endmodule\"");
    const auto assignPos = injected.find("assign b = a;");
    const auto trailingPos = injected.find("module trailing_mod");

    check(assertPos != std::string::npos, "CST export inserts clocked assertion");
    check(assertPos > strPos && assertPos > assignPos,
          "CST export skips comments and string literals containing 'endmodule'");
    check(assertPos < trailingPos,
          "CST export lands before top's real endmodule and before trailing_mod");

    // Test writeAssertionFile preserving active CLI assumptions before assertions.
    namespace fs = std::filesystem;
    const auto base = fs::temp_directory_path() /
                      ("smart-emit-cst-test-" +
                       std::to_string(static_cast<long>(::getpid())));
    const auto input = base.string() + ".sv";
    const auto output = base.string() + "-out.sv";
    {
        std::ofstream f(input);
        f << source;
    }
    writeAssertionFile(input, output, "top", {"b == a"}, "{}",
                       VerificationMode::KInduction, 10, "clk",
                       {"a == 1'b1"}, "top", "clk");
    std::string outText;
    {
        std::ifstream f(output);
        std::ostringstream ss;
        ss << f.rdbuf();
        outText = ss.str();
    }
    const auto asmPos = outText.find("assume property (@(posedge clk) a == 1'b1);");
    const auto outAssertPos = outText.find("assert property (@(posedge clk) b == a);");
    const auto outStrPos = outText.find("\"endmodule\"");
    const auto outTrailingPos = outText.find("module trailing_mod");
    check(asmPos != std::string::npos && outAssertPos != std::string::npos &&
              asmPos > outStrPos && asmPos < outAssertPos && outAssertPos < outTrailingPos,
          "writeAssertionFile preserves CLI assumptions before assertions at exact CST endmodule");

    std::error_code ec;
    fs::remove(input, ec);
    fs::remove(output, ec);
}

void testCstExportIfdefAndSameFileAssumes() {
    namespace fs = std::filesystem;
    const auto baseDir = fs::temp_directory_path() /
                         ("smart-emit-ifdef-test-" +
                          std::to_string(static_cast<long>(::getpid())));
    std::error_code ec;
    fs::remove_all(baseDir, ec);
    fs::create_directories(baseDir);

    // 1. -D-selected `ifdef dual-module export control:
    const auto dualFile = baseDir / "dual.sv";
    {
        std::ofstream f(dualFile);
        f << "`ifdef USE_V2\n"
          << "module top(input clk, input a, output b);\n"
          << "  // V2_MARKER\n"
          << "  assign b = ~a;\n"
          << "endmodule\n"
          << "`else\n"
          << "module top(input clk, input a, output b);\n"
          << "  // V1_MARKER\n"
          << "  assign b = a;\n"
          << "endmodule\n"
          << "`endif\n";
    }

    const auto outV2 = baseDir / "out_v2.sv";
    CstContext ctxV2;
    ctxV2.files = {dualFile.string()};
    ctxV2.defines = {"USE_V2"};
    writeAssertionFile(dualFile.string(), outV2.string(), "top", {"b == ~a"}, "{}",
                       VerificationMode::KInduction, 10, "clk",
                       {}, {}, std::nullopt, ctxV2);
    std::string v2Text;
    {
        std::ifstream f(outV2);
        std::ostringstream ss;
        ss << f.rdbuf();
        v2Text = ss.str();
    }
    const auto v2Marker = v2Text.find("V2_MARKER");
    const auto v1Marker = v2Text.find("V1_MARKER");
    const auto v2Assert = v2Text.find("assert property (@(posedge clk) b == ~a);");
    check(v2Assert != std::string::npos && v2Assert > v2Marker && v2Assert < v1Marker,
          "CST export with -DUSE_V2 injects into active V2 `ifdef branch");

    const auto outV1 = baseDir / "out_v1.sv";
    CstContext ctxV1;
    ctxV1.files = {dualFile.string()};
    writeAssertionFile(dualFile.string(), outV1.string(), "top", {"b == a"}, "{}",
                       VerificationMode::KInduction, 10, "clk",
                       {}, {}, std::nullopt, ctxV1);
    std::string v1Text;
    {
        std::ifstream f(outV1);
        std::ostringstream ss;
        ss << f.rdbuf();
        v1Text = ss.str();
    }
    const auto v1Assert = v1Text.find("assert property (@(posedge clk) b == a);");
    const auto v1MarkerInV1 = v1Text.find("V1_MARKER");
    check(v1Assert != std::string::npos && v1Assert > v1MarkerInV1,
          "CST export without -DUSE_V2 injects into active V1 `else branch");

    // 2. Same-file child/top assumption export with distinct clocks (clk vs clk_i):
    const auto sameFile = baseDir / "same_file.sv";
    {
        std::ofstream f(sameFile);
        f << "module child(input clk_i, input [3:0] d, output [3:0] q);\n"
          << "  assign q = d;\n"
          << "endmodule\n"
          << "module top(input clk, input [3:0] a, output [3:0] y);\n"
          << "  child u(.clk_i(clk), .d(a), .q(y));\n"
          << "endmodule\n";
    }
    const auto outSame = baseDir / "out_same.sv";
    CstContext ctxSame;
    ctxSame.files = {sameFile.string()};
    writeAssertionFile(sameFile.string(), outSame.string(), "child", {"q == 4'd5"}, "{}",
                       VerificationMode::KInduction, 10, "clk_i",
                       {"a == 4'd5"}, "top", std::optional<std::string>("clk"), ctxSame);
    std::string sameText;
    {
        std::ifstream f(outSame);
        std::ostringstream ss;
        ss << f.rdbuf();
        sameText = ss.str();
    }
    const auto childModPos = sameText.find("module child");
    const auto topModPos = sameText.find("module top");
    const auto childAssertPos = sameText.find("assert property (@(posedge clk_i) q == 4'd5);");
    const auto topAssumePos = sameText.find("assume property (@(posedge clk) a == 4'd5);");
    check(childAssertPos != std::string::npos && topAssumePos != std::string::npos &&
              childAssertPos > childModPos && childAssertPos < topModPos &&
              topAssumePos > topModPos,
          "same-file child/top export injects assume into top(clk) and assert into child(clk_i)");

    // 3. Implicit `ifdef FORMAL dual-module export (no explicit -D FORMAL passed):
    const auto formalDual = baseDir / "formal_dual.sv";
    {
        std::ofstream f(formalDual);
        f << "`ifdef FORMAL\n"
          << "module top(input clk, input a, output b);\n"
          << "  // FORMAL_BRANCH_MARKER\n"
          << "  assign b = a;\n"
          << "endmodule\n"
          << "`else\n"
          << "module top(input clk, input a, output b);\n"
          << "  // NON_FORMAL_MARKER\n"
          << "  assign b = ~a;\n"
          << "endmodule\n"
          << "`endif\n";
    }
    const auto outFormal = baseDir / "out_formal.sv";
    CstContext ctxImplicitFormal;
    ctxImplicitFormal.files = {formalDual.string()};
    writeAssertionFile(formalDual.string(), outFormal.string(), "top", {"b == a"}, "{}",
                       VerificationMode::KInduction, 10, "clk",
                       {}, {}, std::nullopt, ctxImplicitFormal);
    std::string formalText;
    {
        std::ifstream f(outFormal);
        std::ostringstream ss;
        ss << f.rdbuf();
        formalText = ss.str();
    }
    const auto formalMarker = formalText.find("FORMAL_BRANCH_MARKER");
    const auto nonFormalMarker = formalText.find("NON_FORMAL_MARKER");
    const auto formalAssert = formalText.find("assert property (@(posedge clk) b == a);");
    check(formalAssert != std::string::npos && formalAssert > formalMarker &&
              formalAssert < nonFormalMarker,
          "CST export implicitly defines FORMAL to match EBMC and selects `ifdef FORMAL branch");

    // 4. Macro-expanded `endmodule` must fail closed:
    const std::string macroEndSrc =
        "`define END_MOD endmodule\n"
        "module macro_top(input a, output b);\n"
        "  assign b = a;\n"
        "`END_MOD\n";
    bool macroRejected = false;
    try {
        (void)injectAssertions(macroEndSrc, "macro_top", {"b == a"}, "");
    } catch (const std::exception&) {
        macroRejected = true;
    }
    check(macroRejected, "CST export fails closed when endmodule comes from a macro expansion");

    fs::remove_all(baseDir, ec);
}

}  // namespace

int main() {
    testCommandBuilder();
    testInjection();
    testMultipleModules();
    testOutputGuaranteeLabels();
    testCstExportTrickyEndmodule();
    testCstExportIfdefAndSameFileAssumes();

    if (failures != 0) {
        std::cout << failures << " emit test(s) failed\n";
        return 1;
    }
    std::cout << "all emit tests passed\n";
    return 0;
}
