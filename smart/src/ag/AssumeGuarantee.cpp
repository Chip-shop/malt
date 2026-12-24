#include "AssumeGuarantee.h"

#include "Ebmc.h"
#include "Harness.h"
#include "Shell.h"
#include "SlangFrontend.h"
#include "VcdTraceReader.h"

#include <algorithm>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <future>
#include <iomanip>
#include <iostream>
#include <sstream>
#include <stdexcept>

namespace smart {
namespace ag {
namespace {

namespace fs = std::filesystem;
using frontend::ElaboratedInstance;
using pipeline::ExitCode;

struct UserError : std::runtime_error {
    using std::runtime_error::runtime_error;
};

const ElaboratedInstance& select(const std::vector<ElaboratedInstance>& instances,
                                 const std::string& top, const std::string& name) {
    const ElaboratedInstance* found = nullptr;
    for (const auto& instance : instances) {
        if (name == instance.path || name == top + "." + instance.path) return instance;
        if (name != instance.path.substr(instance.path.find_last_of('.') + 1) &&
            name != instance.module)
            continue;
        if (found != nullptr)
            throw UserError("ambiguous instance '" + name + "', give its full path");
        found = &instance;
    }
    if (found == nullptr) throw UserError("no instance matches '" + name + "'");
    return *found;
}

std::string pickGoal(const std::vector<std::string>& properties, const std::string& child,
                     const std::string& requested) {
    std::vector<std::string> matches;
    for (const auto& property : properties) {
        if (property == requested) return property;
        const auto leaf = property.substr(property.find_last_of('.') + 1);
        if (property.rfind(child + ".", 0) == 0 && (requested.empty() || leaf == requested))
            matches.push_back(property);
    }
    if (matches.size() == 1) return matches.front();
    std::string message = matches.empty() ? "no such assertion in " + child
                                          : "choose one of the assertions with --goal:";
    for (const auto& match : matches.empty() ? properties : matches) message += "\n  " + match;
    throw UserError(message);
}

// The outputs of the instances beside the child that do not drive it.
std::vector<std::string> foreignOutputs(const std::vector<ElaboratedInstance>& instances,
                                        const std::string& top, const ElaboratedInstance& child,
                                        const std::vector<std::string>& upstream) {
    std::vector<std::string> drivers;
    for (const auto& name : upstream) drivers.push_back(select(instances, top, name).path);
    std::vector<std::string> outputs;
    // Siblings: listed as drivers of each other, or of nothing, in the same body.
    const auto body = [&](const ElaboratedInstance& instance) {
        const auto dot = instance.path.find_last_of('.');
        return dot == std::string::npos ? std::string() : instance.path.substr(0, dot);
    };
    for (const auto& instance : instances) {
        if (body(instance) != body(child) || instance.path == child.path) continue;
        if (std::find(drivers.begin(), drivers.end(), instance.path) != drivers.end()) continue;
        for (const auto& port : instance.ports)
            if (!port.isInput && port.width > 0)
                outputs.push_back(top + "." + instance.path + "." + port.name);
    }
    return outputs;
}

// Whether an input has nothing to say: it never changes, or it is the top's
// clock or reset under another name. It then keeps its driver, which is sound
// even if simulation was wrong about it.
bool keepsDriver(const std::vector<std::unique_ptr<automaton::VcdTraceReader>>& waveforms,
                 const Design& design, const std::string& net, int width) {
    const auto always = [&](const auto& holds) {
        return std::all_of(waveforms.begin(), waveforms.end(), holds);
    };
    const auto first = waveforms.front()->read({{net, width, 0}});
    if (first.empty()) return false;
    if (always([&](const auto& waveform) {
            const auto values = waveform->read({{net, width, 0}});
            return std::all_of(values.begin(), values.end(),
                               [&](const automaton::Step& step) { return step == first.front(); });
        }))
        return true;
    for (const auto& port : {design.clock, design.reset})
        if (width == 1 && !port.empty() && always([&](const auto& waveform) {
                return waveform->read({{net, 1, 0}}) ==
                       waveform->read({{design.top + "." + port, 1, 0}});
            }))
            return true;
    return false;
}

std::string seconds(double milliseconds) {
    std::ostringstream os;
    os << std::fixed << std::setprecision(2) << milliseconds / 1000 << " s";
    return os.str();
}

std::string engineName(int depth) {
    return depth > 0 ? "k-induction, k = " + std::to_string(depth) : "IC3";
}

// How much of the fact the real traces reach: its states, and for each way to
// violate it a cycle that is one literal short of it.
std::string exercise(const Interface& interface, const Fact& fact, const std::vector<Trace>& traces) {
    const automaton::TraceSet layout(automatonSignals(interface, fact.alphabet, fact.predicates));
    const auto& automaton = fact.automaton;
    std::vector<bool> states(static_cast<std::size_t>(automaton.states));
    std::vector<std::pair<int, const automaton::Cube*>> cubes;
    for (const auto& cube : automaton.always) cubes.push_back({-1, &cube});
    for (int q = 0; q < automaton.states; ++q)
        for (const auto& cube : automaton.violations[q]) cubes.push_back({q, &cube});
    std::vector<bool> near(cubes.size());

    for (const auto& trace : traces) {
        int state = 0;
        for (const auto& step : project(interface, trace, fact.alphabet, fact.predicates)) {
            states[static_cast<std::size_t>(state)] = true;
            for (std::size_t c = 0; c < cubes.size(); ++c) {
                if (cubes[c].first >= 0 && cubes[c].first != state) continue;
                const auto& cube = *cubes[c].second;
                if (std::count_if(cube.begin(), cube.end(), [&](const automaton::Literal& literal) {
                        return literal.atom.holds(layout, step, nullptr) != literal.positive;
                    }) <= 1)
                    near[c] = true;
            }
            for (int r = 0; r < automaton.states; ++r)
                if (r != state && holds(automaton.edges[state][r], layout, step, nullptr)) {
                    state = r;
                    break;
                }
        }
    }
    const auto count = [](const std::vector<bool>& flags) {
        return std::to_string(std::count(flags.begin(), flags.end(), true)) + " of " +
               std::to_string(flags.size());
    };
    return count(states) + " states reached, " + count(near) + " rules exercised";
}

std::string report(const Design& design, const Interface& interface, const std::string& goal,
                   const std::vector<std::string>& upstream, const Outcome& outcome,
                   const std::vector<Trace>& traces, const ModelChecker& checker, double totalMs) {
    std::ostringstream os;
    const bool proved = outcome.status == Outcome::Status::Proved;
    os << "# Assume-guarantee proof of " << goal << "\n\n**"
       << (proved ? "PROVED"
                  : outcome.status == Outcome::Status::Refuted ? "REFUTED by the whole design"
                                                               : "UNKNOWN")
       << "**";
    if (!outcome.reason.empty()) os << ": " << outcome.reason;
    if (!outcome.counterexample.empty()) os << ": " << outcome.counterexample;
    os << "\n\n- child: " << interface.child << "\n- upstream:";
    for (const auto& name : upstream) os << " " << design.top << "." << name;
    os << (upstream.empty() ? " the rest of " + design.top : "") << "\n";

    if (!outcome.assumed.empty()) {
        os << "\n**Not proved here:** the design itself assumes the following, and the "
              "result holds only if that is right.\n\n";
        for (const auto& name : outcome.assumed) os << "- " << name << "\n";
        if (proved) os << "\nThe design has a run of " << outcome.run << " cycles in which all of it holds.\n";
    }
    if (proved && outcome.facts.empty()) os << "\nThe child needs no contract.\n";
    if (proved && !outcome.facts.empty()) {
        os << "\n## Contract\n\nPort names are those of the child. Each property is sampled at the "
              "rising edge of "
           << design.clock << (design.reset.empty() ? "" : " outside reset")
           << ". $past(x) is 0 in the first cycle.\n";
        for (std::size_t f = 0; f < outcome.facts.size(); ++f) {
            const auto& fact = outcome.facts[f];
            std::string monitor;
            const auto properties = readable(interface, fact, !design.reset.empty(), &monitor);
            os << "\n**" << obligationName(f) << "**: the "
               << (fact.output ? "child guarantees" : "environment keeps") << " (hop " << fact.hop
               << ", " << fact.automaton.states
               << (fact.automaton.states == 1 ? " state, " : " states, ") << engineName(fact.depth)
               << "; " << exercise(interface, fact, traces) << ")\n\n```systemverilog\n"
               << monitor;
            for (const auto& property : properties) os << property << "\n";
            os << "```\n";
        }
        os << "\n## Proof\n\n"
              "1. Without the contract the child alone violates the goal.\n"
              "2. Each fact was proved by its owner with the other side cut away, given all facts "
              "up to the previous cycle and, in the current one, those of a larger hop.\n"
              "3. Given the contract, the child alone satisfies the goal ("
           << engineName(outcome.goalDepth) << ").\n"
              "4. Without any one of the facts, step 2 or 3 could not be done.\n";
    }

    os << "\n## Search\n\n| | |\n|---|---|\n| signals of the interface | "
       << outcome.interfaceSignals << " |\n| causal cut |";
    for (const auto& name : outcome.causal) os << " " << name;
    os << " |\n| automata learned | " << outcome.rounds << " |\n| simulated traces | "
       << traces.size() << " |\n| more positive traces | " << outcome.positives
       << " |\n| negative traces | " << outcome.negatives << " |\n| learner | "
       << seconds(outcome.learnerMs) << " |\n| EBMC | " << seconds(checker.milliseconds()) << " in "
       << checker.runs() << " runs |\n| total | " << seconds(totalMs) << " |\n";
    return os.str();
}

ExitCode run(const pipeline::Options& options, Outcome& outcome) {
    const auto begin = std::chrono::steady_clock::now();
    const bool quiet = options.getInt("verbosity") < 0;
    const auto say = [&](const std::string& line) {
        if (quiet) return;
        const std::chrono::duration<double> elapsed = std::chrono::steady_clock::now() - begin;
        std::cerr << "[" << std::fixed << std::setprecision(1) << elapsed.count() << "] " << line
                  << "\n";
    };

    const auto ebmc = helper::ebmcExecutable();
    if (!ModelChecker::supportsCuts(ebmc)) {
        std::cerr << "smart: --ag needs an EBMC with --cutpoint and the slang frontend; " << ebmc
                  << " has none (set SMART_EBMC)\n";
        return ExitCode::EnvironmentError;
    }

    // ---- the design ----------------------------------------------------
    const auto& inputs = options.designFiles();
    if (inputs.empty()) throw UserError("no design file");
    Design design;
    design.defines = helper::resolveDefines(options.getStringList("define"));
    for (const auto& dir : options.getStringList("include_dir"))
        design.includeDirs.push_back(fs::absolute(dir).string());
    frontend::FrontendOptions frontendOptions;
    frontendOptions.autoDiscoverSiblings =
        inputs.size() == 1 && options.getBool("discover_siblings");
    frontendOptions.defines = design.defines;
    frontendOptions.includePaths = design.includeDirs;
    frontendOptions.extraFiles.assign(inputs.begin() + 1, inputs.end());
    std::vector<ElaboratedInstance> instances;
    std::vector<std::string> files;
    frontend::ModuleInfo info;
    try {
        info = frontend::parseModuleFile(inputs.front(), options.getString("top"), frontendOptions,
                                         &instances, &files);
    } catch (const std::exception& e) {
        throw UserError(e.what());
    }
    design.top = info.top;
    for (const auto& file : files) design.files.push_back(fs::absolute(file).string());
    const auto clock = frontend::guessClock(info, options.getString("clock"));
    if (!clock) throw UserError("--ag needs a clock");
    design.clock = *clock;
    const auto reset =
        frontend::guessReset(info, clock, frontend::parseReset(options.getString("reset")));
    if (reset) {
        design.reset = reset->signal;
        design.resetActiveHigh = reset->active != 0;
    }
    if (options.getString("module").empty()) throw UserError("--ag needs the child: --module");
    const auto& child = select(instances, design.top, options.getString("module"));

    auto workRoot = options.getString("workdir");
    if (workRoot.empty()) workRoot = "smart-ag-" + design.top;
    workRoot = fs::absolute(workRoot).string();
    const auto logs = workRoot + "/ebmc";
    fs::create_directories(logs);
    const int jobs = std::clamp(static_cast<int>(options.getInt("jobs")), 1, 32);
    // The defaults of these are made for the rest of smart.
    const auto given = [&](const char* key, int otherwise) {
        return options.wasSetExplicitly(key) ? static_cast<int>(options.getInt(key)) : otherwise;
    };
    ModelChecker checker(design, ebmc, logs, given("check_timeout", 60), (jobs + 1) / 2);

    // ---- simulate ------------------------------------------------------
    simgen::HarnessOptions harness;
    harness.cycles = given("cycles", 100);
    harness.traces = given("traces", 30);
    if (harness.traces < 1 || harness.cycles < 1)
        throw UserError("--ag learns from simulation: --traces and --cycles must be positive");
    harness.seed = static_cast<unsigned>(options.getInt("seed"));
    harness.clock = design.clock;
    harness.reset = reset;
    harness.defines = design.defines;
    harness.includeDirs = design.includeDirs;
    harness.simulationTimeoutSeconds = static_cast<int>(options.getInt("simulation_timeout"));
    say("simulating " + std::to_string(harness.traces) + " traces x " +
        std::to_string(harness.cycles) + " cycles");
    // Half of the traces draw words from few values, so that equal ones occur.
    auto narrow = harness;
    narrow.traces = harness.traces / 2;
    harness.traces -= narrow.traces;
    for (const auto& port : info.ports)
        if (port.width > 2) narrow.inputs[port.name].maxValue = 3;
    const auto simulate = [&](const simgen::HarnessOptions& run, const std::string& name) {
        return simgen::runSimulations(info, files, workRoot + "/" + name, workRoot + "/" + name, run)
            .vcdPaths;
    };
    auto other = std::async(std::launch::async, simulate, narrow, "sim-narrow");
    auto waveforms = simulate(harness, "sim");
    const auto more = other.get();
    waveforms.insert(waveforms.end(), more.begin(), more.end());

    // ---- the interface -------------------------------------------------
    Interface interface{design.top + "." + child.path, {}};
    auto upstream = options.getStringList("upstream");
    const bool localise = upstream.empty();
    std::vector<std::unique_ptr<automaton::VcdTraceReader>> readers;
    for (const auto& path : waveforms)
        readers.push_back(std::make_unique<automaton::VcdTraceReader>(path));
    for (const auto& port : child.ports) {
        const auto net = interface.child + "." + port.name;
        if (port.width == 0) {
            say("note: port " + net + " has no packed type and keeps its driver");
            continue;
        }
        if (port.isInput && keepsDriver(readers, design, net, port.width)) continue;
        for (const auto& slice : port.slices)
            interface.signals.push_back(
                {port.name, port.name + slice.select, slice.width, slice.lsb, !port.isInput,
                 slice.isSigned});
        if (localise) upstream.insert(upstream.end(), port.drivers.begin(), port.drivers.end());
    }
    std::sort(upstream.begin(), upstream.end());
    upstream.erase(std::unique(upstream.begin(), upstream.end()), upstream.end());

    std::vector<automaton::VcdSlice> slices;
    for (const auto& signal : interface.signals)
        slices.push_back({interface.net(signal), signal.width, signal.lsb});
    automaton::VcdSampling sampling;
    sampling.clock = design.top + "." + design.clock;
    if (!design.reset.empty()) sampling.reset = design.top + "." + design.reset;
    sampling.resetActiveHigh = design.resetActiveHigh;
    std::vector<Trace> traces;
    for (const auto& reader : readers) {
        auto trace = reader->read(slices, sampling);
        if (!trace.empty()) traces.push_back(std::move(trace));
    }

    // ---- search --------------------------------------------------------
    const auto properties = checker.properties();
    const auto goal = pickGoal(properties.asserted, interface.child, options.getString("goal"));
    say("goal " + goal);
    for (const auto& name : properties.assumed) say("warning: the design assumes " + name);
    EngineOptions engineOptions;
    engineOptions.bound = given("bound", engineOptions.bound);
    engineOptions.jobs = jobs;
    engineOptions.grow = options.getBool("ag_egraph");
    engineOptions.assumes = !properties.assumed.empty();
    Engine engine(checker, interface,
                  foreignOutputs(instances, design.top, child, upstream), engineOptions, say);
    outcome = engine.run(goal, traces);
    outcome.assumed = properties.assumed;

    // ---- write ---------------------------------------------------------
    if (outcome.status == Outcome::Status::Proved) {
        const auto monitor = workRoot + "/contract.sv";
        if (!outcome.facts.empty())
            std::ofstream(monitor) << monitorSource(design, interface, outcome.facts, false);
        std::ofstream(workRoot + "/proof.salt")
            << certificate(design, interface, outcome.facts, monitor, goal, outcome.goalDepth);
    }
    const auto text = report(
        design, interface, goal, upstream, outcome, traces, checker,
        std::chrono::duration<double, std::milli>(std::chrono::steady_clock::now() - begin).count());
    std::ofstream(workRoot + "/report.md") << text;
    if (!quiet) std::cout << text << "\n";
    std::cout << (outcome.status == Outcome::Status::Proved    ? "proved "
                  : outcome.status == Outcome::Status::Refuted ? "refuted "
                                                               : "unknown ")
              << goal
              << (outcome.assumed.empty() ? ""
                                          : ", given " + std::to_string(outcome.assumed.size()) +
                                                " assumption(s) of the design")
              << " -> " << workRoot << std::endl;
    return outcome.status == Outcome::Status::Proved ? ExitCode::Success : ExitCode::Failure;
}

}  // namespace

ExitCode proveWithContract(const pipeline::Options& options, Outcome* outcome) {
    Outcome own;
    try {
        return run(options, outcome != nullptr ? *outcome : own);
    } catch (const UserError& e) {
        std::cerr << "smart: " << e.what() << "\n";
        return ExitCode::UserError;
    } catch (const simgen::MissingToolError& e) {
        std::cerr << "smart: " << e.what() << "\n";
        return ExitCode::EnvironmentError;
    }
}

}  // namespace ag
}  // namespace smart
