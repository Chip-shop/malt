// Tests for the driver module the Verilator harness binds into the top: it
// reaches free registers and internal state by SV hierarchical reference, so
// the harness never names Verilator's flattened members of the design.

#include "Harness.h"
#include "Trace.h"

#include <cstdio>
#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <map>
#include <memory>
#include <sstream>
#include <string>
#include <vector>

#include <fcntl.h>
#include <unistd.h>

namespace {

namespace fs = std::filesystem;
using smart::simgen::HarnessOptions;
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

// The last value of each named signal in a VCD, as an integer.
std::map<std::string, long long> finalValues(const std::string& path) {
    std::ifstream in(path);
    std::map<std::string, std::string> names;  // id -> name
    std::map<std::string, long long> values;
    std::string line;
    while (std::getline(in, line)) {
        std::istringstream fields(line);
        std::string first;
        fields >> first;
        if (first == "$var") {
            std::string kind, width, id, name;
            fields >> kind >> width >> id >> name;
            names.emplace(id, name);  // ports come first; aliases share an id
        } else if (!first.empty() && first[0] == 'b') {
            std::string id;
            fields >> id;
            if (names.count(id))
                values[names[id]] = std::stoll(first.substr(1), nullptr, 2);
        }
    }
    return values;
}

smart::frontend::ModuleInfo design() {
    smart::frontend::ModuleInfo info;
    info.top = "top";
    info.ports = {{"input", 1, "clk"},
                  {"output", 4, "a"},
                  {"output", 4, "b"},
                  {"output", 4, "c"},
                  {"output", 8, "t"},
                  {"output", 8, "s"},
                  {"output", 4, "e"},
                  {"output", 4, "ic"}};
    info.freeRegs = {{"anyconst", 8, "k"}, {"anyconst", 4, "ci"}};
    info.variables = {{"a", 4, true}, {"cnt", 8, false}};
    return info;
}

HarnessOptions options() {
    HarnessOptions options;
    options.simulator = Simulator::Verilator;
    options.cycles = 3;
    options.traces = 1;
    options.clock = "clk";
    // A loop iteration with a negative index, an escaped label spelled like
    // the next iteration of that loop, and a block nested in a loop.
    options.hierFreeRegs = {
        {"anyseq", 4, "\\lane [-1].\\u .\\ra ", "ra"},
        {"anyseq", 4, "\\lane[0] .\\u .\\rb ", "rb"},
        {"anyseq", 4, "\\g [0].\\one .\\v .\\rc ", "rc"},
    };
    options.inputs["k"].constant = 0xa5;
    options.inputs["ci"].constant = 0;
    options.inputs["ra"].constant = 3;
    options.inputs["rb"].constant = 9;
    options.inputs["rc"].constant = 12;
    return options;
}

const char* const kDesign = R"sv(
module leafa(output [3:0] q); (* anyseq *) reg [3:0] ra; assign q = ra; endmodule
module leafb(output [3:0] q); (* anyseq *) reg [3:0] rb; assign q = rb; endmodule
module leafc(output [3:0] q); (* anyseq *) reg [3:0] rc; assign q = rc; endmodule
// A user module and instance named like the driver's defaults, by macros:
// the raw text never spells those names.
`define JOIN(a, b) a``b
module `JOIN(smart_harness, _drive)(output [3:0] q); assign q = 4'd5; endmodule
module top(input clk, output [3:0] a, output [3:0] b, output [3:0] c, output [7:0] t,
           output [7:0] s, output [3:0] e, output [3:0] ic);
  (* anyconst *) reg [7:0] k;
  (* anyconst *) reg [3:0] ci = 4'd7;  // the design's initializer wins, as before
  assign ic = ci;
  reg [7:0] cnt = 0;
  reg [3:0] dly;
  initial begin
    #0 dly = 4'd6;  // Vitis HLS writes delays like this one
  end
  reg [7:0] seen;
  initial seen = k;  // an anyconst value is in place before initial blocks
  always @(posedge clk) cnt <= cnt + 1;
  assign t = k;
  assign s = seen;
  `JOIN(smart_harness, _drive) `JOIN(smart, _drive)(e);
  for (genvar i = -1; i < 0; i++) begin : lane
    leafa u(a);
  end
  if (1) begin : \lane[0]
    leafb u(b);
  end
  for (genvar j = 0; j < 1; j++) begin : g
    if (1) begin : one
      leafc v(c);
    end
  end
endmodule
)sv";

// Ports and free registers wider than 64 bits, around a registered stage that
// holds `valid` and `held` until `ready`.
const char* const kWideDesign = R"sv(
module wide(input clk, input rst, input [129:0] data, input [69:0] fixed, input [95:0] ones,
            input push, input ready, output reg valid, output reg [129:0] held,
            output [69:0] fixed_o, output [95:0] ones_o, output [99:0] free_o);
  (* anyseq *) reg [99:0] free;
  assign free_o = free;
  assign fixed_o = fixed;
  assign ones_o = ones;
  always @(posedge clk)
    if (rst) valid <= 0;
    else if (!valid || ready) begin
      valid <= push;
      if (push) held <= data;
    end
endmodule
)sv";

void testWideAndPreEdge(const fs::path& scratch) {
    smart::frontend::ModuleInfo info;
    info.top = "wide";
    info.ports = {{"input", 1, "clk"},      {"input", 1, "rst"},     {"input", 130, "data"},
                  {"input", 70, "fixed"},   {"input", 96, "ones"},   {"input", 1, "push"},
                  {"input", 1, "ready"},    {"output", 1, "valid"},  {"output", 130, "held"},
                  {"output", 70, "fixed_o"}, {"output", 96, "ones_o"}, {"output", 100, "free_o"}};
    info.freeRegs = {{"anyseq", 100, "free"}};
    HarnessOptions options;
    options.cycles = 40;
    options.traces = 1;
    options.clock = "clk";
    options.reset = smart::frontend::ResetInfo{"rst", 1, 2};
    options.inputs["fixed"].constant = 5;
    options.inputs["ones"].constant = -1;

    check(smart::simgen::drivenWidths(info, options).perCycle ==
              std::vector<int>({32, 32, 32, 32, 2, 32, 32, 6, 32, 32, 32, 1, 1, 32, 32, 32, 4}),
          "a signal wider than 64 bits takes one stimulus entry per 32-bit word");
    if (!onPath("verilator")) return;

    const auto source = scratch / "wide.sv";
    std::ofstream(source) << kWideDesign;
    for (const auto policy : {TracePolicy::Random, TracePolicy::Fuzz}) {
        const bool fuzz = policy == TracePolicy::Fuzz;
        const std::string name = fuzz ? "fuzz" : "random";
        options.policy = policy;
        options.fuzzIterations = 6;
        std::vector<std::string> vcds;
        try {
            vcds = smart::simgen::runSimulations(
                info, {source.string()}, (scratch / name).string(),
                (scratch / (name + "-out")).string(), options).vcdPaths;
        } catch (const std::exception& e) {
            check(false, name + ": a design with wide inputs simulates: " + e.what());
            continue;
        }

        // Each signal's values, as printed, one per cycle.
        const auto sample = [&](SamplePoint point) {
            Trace trace(TraceType::SIM, vcds.front(), "", "", "clk", "wide", {}, point);
            std::unique_ptr<std::vector<Signal>> signals(trace.getAllSignals("wide"));
            std::map<std::string, std::vector<std::string>> values;
            for (const auto& signal : *signals)
                for (auto* value : *trace.getSignalValue(signal))
                    values[signal.name].push_back(value->toSyGusString());
            return values;
        };
        auto pre = sample(SamplePoint::PreEdge);
        auto post = sample(SamplePoint::PostEdge);
        const std::size_t cycles = pre["valid"].size();
        check(cycles == 42 && post["valid"].size() == 42,
              name + ": both sample points give one value per reset and driven cycle");

        // A stalled beat is held. Only samples from before the edge show it:
        // after the edge, `ready` belongs to the beat that has already gone.
        const auto stalls = [](std::map<std::string, std::vector<std::string>>& v, bool& held) {
            int count = 0;
            held = true;
            for (std::size_t t = 0; t + 1 < v["valid"].size(); ++t) {
                if (v["rst"][t] == "true" || v["valid"][t] != "true" || v["ready"][t] == "true")
                    continue;
                ++count;
                held = held && v["valid"][t + 1] == "true" && v["held"][t + 1] == v["held"][t];
            }
            return count;
        };
        bool preHeld = false, postHeld = false;
        check(stalls(pre, preHeld) > 0 && preHeld,
              name + ": pre-edge samples show a stalled beat held, as SVA would");

        bool captured = true, wide = false, freeWide = false;
        for (std::size_t t = 0; t + 1 < cycles; ++t) {
            wide = wide || pre["data"][t].substr(2, 2) != "00";
            freeWide = freeWide || pre["free_o"][t].substr(2, 4) != "0000";
            if (pre["rst"][t] == "false" && pre["push"][t] == "true" &&
                (pre["valid"][t] == "false" || pre["ready"][t] == "true"))
                captured = captured && pre["held"][t + 1] == pre["data"][t];
        }
        check(captured && pre["data"][0].size() == 132,
              name + ": the design captures all 130 bits it was driven with");
        check(wide && freeWide, name + ": the bits above the last whole word are driven");
        if (fuzz) continue;  // a stimulus file overrides configured inputs
        check(stalls(post, postHeld) > 0 && !postHeld,
              "post-edge samples pair a beat with the previous beat's ready");
        check(pre["fixed_o"].back() == "#b" + std::string(67, '0') + "101" &&
                  pre["ones_o"].back() == "#b" + std::string(96, '1'),
              "a configured wide input is sign-extended to its width");
    }
}

}  // namespace

int main() {
    const auto info = design();
    const auto opts = options();

    {
        smart::frontend::ModuleInfo plain;
        plain.top = "plain";
        plain.ports = {{"input", 1, "a"}, {"output", 1, "y"}};
        HarnessOptions none;
        check(smart::simgen::renderDriver(plain, none).empty(),
              "no driver for a design with nothing to drive or read");
        const auto harness = smart::simgen::renderVerilatorHarness(plain, none);
        check(!contains(harness, "rootp"), "a plain design's harness touches only ports");
    }

    const auto driver = smart::simgen::renderDriver(info, opts);
    check(contains(driver, "bind \\top  smart_harness_drive smart_drive ();"),
          "the driver is bound into the top");
    check(contains(driver, "\\top .\\k  = smart_fr0;"),
          "top-level free registers come first");
    {
        const auto constFunction = driver.find("function void smart_drive_anyconst();");
        const auto seqFunction = driver.find("function void smart_drive_anyseq();");
        const auto k = driver.find("\\top .\\k  = smart_fr0;");
        const auto ra = driver.find("\\top .\\lane [-1].\\u .\\ra  = smart_fr2;");
        check(contains(driver, "export \"DPI-C\" function smart_drive_anyconst;") &&
                  contains(driver, "export \"DPI-C\" function smart_drive_anyseq;") &&
                  constFunction < k && k < seqFunction && seqFunction < ra &&
                  !contains(driver, "always_comb"),
              "the driver copies each kind of register in its own exported function");
    }
    check(contains(driver, "\\top .\\lane [-1].\\u .\\ra  = smart_fr2;") &&
              contains(driver, "\\top .\\lane[0] .\\u .\\rb  = smart_fr3;") &&
              contains(driver, "\\top .\\g [0].\\one .\\v .\\rc  = smart_fr4;"),
          "hierarchical free registers are driven by reference, in order");
    check(contains(driver, "logic [7:0] smart_fr0 /*verilator public_flat_rw*/;"),
          "a driver signal has its register's width");
    check(contains(driver, "/*verilator tracing_off*/"), "the driver stays out of the VCD");
    check(!contains(driver, "smart_st"), "random stimulus reads no internal state");

    const auto harness = smart::simgen::renderVerilatorHarness(info, opts);
    check(contains(harness, "top->rootp->top__DOT__smart_drive__DOT__smart_fr4 = 12;"),
          "the harness writes the driver, not the design");
    check(!contains(harness, "top__DOT__k") && !contains(harness, "__BRA__"),
          "the harness names none of the design's flattened members");
    check(contains(harness, "svSetScope(svGetScopeFromName(\"TOP.top.smart_drive\"));") &&
              contains(harness, "#include \"Vtop__Dpi.h\""),
          "the harness calls the driver's functions in the driver's scope");
    {
        const auto count = [&](const std::string& text) {
            std::size_t calls = 0;
            for (auto at = harness.find(text); at != std::string::npos;
                 at = harness.find(text, at + 1))
                ++calls;
            return calls;
        };
        // anyconst once, before the first eval; anyseq once per cycle, after
        // that cycle's writes. Neither rewrites a register in between.
        const auto constWrite = harness.find("smart_fr1 = ");
        const auto constCall = harness.find("smart_drive_anyconst();");
        const auto firstEval = harness.find("eval()");
        const auto loop = harness.find("for (int cycle = 0;");
        const auto seqWrite = harness.find("smart_fr4 = ");
        const auto seqCall = harness.find("smart_drive_anyseq();");
        check(count("smart_drive_anyconst();") == 1 && constWrite < constCall &&
                  constCall < firstEval,
              "the harness copies anyconst values once, before the first eval");
        check(count("smart_drive_anyseq();") == 1 && loop < seqWrite && seqWrite < seqCall &&
                  seqCall < harness.find("eval()", loop),
              "the harness copies anyseq values each cycle, before the clock edge");
    }

    check(smart::simgen::driverTagFor({"module top; endmodule"}).empty(),
          "the driver keeps its plain names when the design does not use them");
    check(smart::simgen::driverTagFor({"leaf smart_drive(d, q);"}) == "1" &&
              smart::simgen::driverTagFor({"module smart_harness_drive;"}) == "1" &&
              smart::simgen::driverTagFor({"wire smart_fr0;", "wire smart1_st2;"}) == "2",
          "the driver tag avoids every name the design uses");
    {
        auto tagged = opts;
        tagged.driverTag = "1";
        const auto taggedDriver = smart::simgen::renderDriver(info, tagged);
        const auto taggedHarness = smart::simgen::renderVerilatorHarness(info, tagged);
        check(contains(taggedDriver, "bind \\top  smart_harness_drive1 smart_drive1 ();") &&
                  contains(taggedDriver, "\\top .\\k  = smart1_fr0;") &&
                  contains(taggedHarness, "top->rootp->top__DOT__smart_drive1__DOT__smart1_fr4 = 12;") &&
                  contains(taggedHarness, "smart_drive1_anyconst();") &&
                  contains(taggedHarness, "smart_drive1_anyseq();"),
              "a driver tag renames the module, instance, signals and function together");
    }

    auto fuzz = opts;
    fuzz.policy = TracePolicy::Fuzz;
    const auto fuzzDriver = smart::simgen::renderDriver(info, fuzz);
    check(contains(fuzzDriver, "assign smart_st0 = 64'(\\top .\\cnt );") &&
              !contains(fuzzDriver, "smart_st1"),
          "the fuzz policy reads internal variables through the driver");
    const auto fuzzHarness = smart::simgen::renderVerilatorHarness(info, fuzz);
    check(contains(fuzzHarness, "static_cast<long long>(top->a)") &&
              contains(fuzzHarness, "top__DOT__smart_drive__DOT__smart_st0"),
          "the fuzz state hash reads ports directly and internals from the driver");

    // Live: whichever Verilator is on PATH must resolve every reference and
    // drive each register with its own value.
    if (!onPath("verilator")) {
        std::cout << "skip live Verilator check (verilator is not on PATH)\n";
    } else {
        const auto scratch =
            fs::temp_directory_path() /
            ("smart-verilator-driver-" + std::to_string(static_cast<long>(::getpid())));
        fs::create_directories(scratch / "out");
        const auto source = scratch / "top.sv";
        std::ofstream(source) << kDesign;
        try {
            // What is in this program's output buffer is written once, and not
            // by the processes that simulate as well.
            std::cout.flush();
            const int console = dup(STDOUT_FILENO);
            const auto captured = scratch / "stdout.txt";
            const int file = open(captured.c_str(), O_WRONLY | O_CREAT | O_APPEND, 0600);
            dup2(file, STDOUT_FILENO);
            std::fputs("pending", stdout);
            const auto restore = [&] {
                std::fflush(stdout);
                dup2(console, STDOUT_FILENO);
                close(console);
                close(file);
            };
            smart::simgen::SimResult result;
            try {
                result = smart::simgen::runSimulations(
                    info, {source.string()}, (scratch / "work").string(),
                    (scratch / "out").string(), opts);
            } catch (...) {
                restore();
                throw;
            }
            restore();
            std::ifstream printed(captured);
            std::stringstream output;
            output << printed.rdbuf();
            check(output.str() == "pending", "a simulation does not repeat buffered output");
            check(result.vcdPaths.size() == 1, "the driven design simulates");
            if (!result.vcdPaths.empty()) {
                const auto values = finalValues(result.vcdPaths.front());
                check(values.count("a") && values.at("a") == 3 && values.count("b") &&
                          values.at("b") == 9 && values.count("c") && values.at("c") == 12,
                      "each hierarchical free register gets its own value");
                check(values.count("t") && values.at("t") == 0xa5,
                      "a top-level anyconst register is driven");
                check(values.count("s") && values.at("s") == 0xa5,
                      "an initial block reads the anyconst value");
                check(values.count("e") && values.at("e") == 5,
                      "a user module and instance named like the driver by macros keep working");
                check(values.count("ic") && values.at("ic") == 7,
                      "an anyconst register's own initializer is not overwritten later");
                check(values.count("cnt") && values.at("cnt") == opts.cycles,
                      "every cycle clocks the design once, the first included");
                check(values.count("dly") && values.at("dly") == 6,
                      "a delay in an initial block is ignored, as in EBMC");
                std::ifstream vcd(result.vcdPaths.front());
                std::stringstream text;
                text << vcd.rdbuf();
                check(!contains(text.str(), "smart_harness_drive1") &&
                          !contains(text.str(), "smart1_"),
                      "the VCD holds only the design");
            }
        } catch (const std::exception& e) {
            check(false, std::string("the driven design simulates: ") + e.what());
        }
        std::error_code error;
        if (failures == 0) fs::remove_all(scratch, error);
        else std::cout << "kept " << scratch.string() << "\n";
    }

    {
        const auto scratch =
            fs::temp_directory_path() /
            ("smart-verilator-wide-" + std::to_string(static_cast<long>(::getpid())));
        fs::create_directories(scratch);
        const int before = failures;
        testWideAndPreEdge(scratch);
        std::error_code error;
        if (failures == before) fs::remove_all(scratch, error);
        else std::cout << "kept " << scratch.string() << "\n";
    }

    if (failures != 0) {
        std::cout << failures << " Verilator driver test(s) failed\n";
        return 1;
    }
    std::cout << "all Verilator driver tests passed\n";
    return 0;
}
