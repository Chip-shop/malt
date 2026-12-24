#include "Contract.h"

#include "AutomatonToSva.h"

#include <algorithm>
#include <set>
#include <sstream>

namespace smart {
namespace ag {

const char* const kMonitorInstance = "smart_ag";
const char* const kContractName = "contract";

namespace {

const char* const kMonitorModule = "smart_ag_monitor";

std::string conjunction(const std::vector<std::string>& parts) {
    std::string text;
    for (const auto& part : parts) text += (text.empty() ? "" : " && ") + part;
    return text.empty() ? "1'b1" : text;
}

// The signals, then the predicates over them as signals of one bit. Their text is
// what EBMC and Crisp check, over whatever names the signals have.
std::vector<automaton::InterfaceSignal> withPredicates(
    std::vector<automaton::InterfaceSignal> signals, const std::vector<egraph::TermPtr>& predicates) {
    const auto over = signals;
    for (const auto& term : predicates) signals.push_back({egraph::toSva(*term, over)});
    return signals;
}

std::string inTop(const Design& design, const std::string& net) {
    return net.substr(design.top.size() + 1);
}

}  // namespace

std::string obligationName(std::size_t fact) { return "fact" + std::to_string(fact); }
std::string probeName(std::size_t signal) { return "s" + std::to_string(signal); }

std::vector<std::string> Interface::nets(bool output) const {
    std::vector<std::string> nets;
    for (const auto& signal : signals)
        if (signal.output == output && (nets.empty() || nets.back() != net(signal)))
            nets.push_back(net(signal));
    return nets;
}

std::vector<automaton::InterfaceSignal> automatonSignals(const Interface& interface,
                                                         const std::vector<int>& alphabet,
                                                         const std::vector<egraph::TermPtr>& predicates) {
    std::vector<automaton::InterfaceSignal> signals;
    for (const int i : alphabet)
        signals.push_back({interface.signals[i].name, interface.signals[i].width,
                           interface.signals[i].isSigned});
    for (const int i : alphabet)
        signals.push_back({"$past(" + interface.signals[i].name + ")", interface.signals[i].width,
                           interface.signals[i].isSigned});
    return withPredicates(std::move(signals), predicates);
}

std::vector<automaton::Step> project(const Interface& interface, const Trace& trace,
                                     const std::vector<int>& alphabet,
                                     const std::vector<egraph::TermPtr>& predicates) {
    std::vector<int> offsets = {0};
    for (const auto& signal : interface.signals)
        offsets.push_back(offsets.back() + automaton::limbCount(signal.width));
    std::vector<automaton::Step> projected;
    automaton::Step before;
    for (const auto& step : trace) {
        automaton::Step now;
        for (const int i : alphabet)
            now.insert(now.end(), step.begin() + offsets[i], step.begin() + offsets[i + 1]);
        before.resize(now.size());
        projected.push_back(now);
        projected.back().insert(projected.back().end(), before.begin(), before.end());
        before = std::move(now);
    }
    if (predicates.empty() || projected.empty()) return projected;
    automaton::TraceSet traces(automatonSignals(interface, alphabet));
    traces.add(true, projected);
    egraph::Evaluator evaluate(traces);
    for (const auto& term : predicates) {
        const auto holds = evaluate.truth(term);
        for (std::size_t t = 0; t < projected.size(); ++t)
            projected[t].push_back(holds[t / 64] >> (t % 64) & 1);
    }
    return projected;
}

std::string monitorSource(const Design& design, const Interface& interface,
                          const std::vector<Fact>& facts, bool assume, const Frozen& frozen) {
    std::set<int> used;
    for (const auto& fact : facts) used.insert(fact.alphabet.begin(), fact.alphabet.end());

    std::ostringstream os;
    os << "module " << kMonitorModule << " (input wire clk, input wire rst);\n";
    for (std::size_t i = 0; i < interface.signals.size(); ++i) {
        const auto& signal = interface.signals[i];
        const auto name = probeName(i);
        const std::string range =
            signal.width == 1 ? "" : "[" + std::to_string(signal.width - 1) + ":0] ";
        os << "  wire " << range << name << " = " << interface.child << "." << signal.name << ";\n";
        if (used.count(static_cast<int>(i)) == 0) continue;
        os << "  reg " << range << name << "_past = 0;\n"
           << "  always @(posedge clk) " << name << "_past <= rst ? 0 : " << name << ";\n";
    }

    for (const auto& [i, value] : frozen) {
        os << "  assume property (@(posedge clk) rst || "
           << probeName(static_cast<std::size_t>(i)) << " == {";
        for (auto limb = value.rbegin(); limb != value.rend(); ++limb)
            os << (limb == value.rbegin() ? "" : ", ") << "64'd" << *limb;
        os << "});\n";
    }

    std::vector<std::string> now;
    for (std::size_t f = 0; f < facts.size(); ++f) {
        const auto& fact = facts[f];
        std::vector<automaton::InterfaceSignal> names;
        for (const int i : fact.alphabet)
            names.push_back({probeName(static_cast<std::size_t>(i)), interface.signals[i].width});
        for (const int i : fact.alphabet)
            names.push_back({probeName(static_cast<std::size_t>(i)) + "_past",
                             interface.signals[i].width});
        automaton::SvaOptions options;
        options.reset = "rst";
        options.name = "f" + std::to_string(f);
        options.plain = true;
        const auto sva =
            automaton::toSva(withPredicates(std::move(names), fact.predicates), fact.automaton, options);
        os << "  // " << (fact.output ? "child" : "environment") << ", hop " << fact.hop << "\n"
           << sva.monitor << "  wire " << options.name << " = rst || !(" << sva.rejects << ");\n";
        now.push_back(options.name);
    }

    const auto contract = conjunction(now);
    if (assume && facts.empty()) {
        // Nothing: EBMC's IC3 gives up on some designs with an assumption that is just true.
    } else if (assume) {
        os << "  " << kContractName << ": assume property (@(posedge clk) " << contract << ");\n";
    } else {
        os << "  reg held = 1'b1;  // the facts, up to the previous cycle\n"
           << "  always @(posedge clk) held <= held && " << contract << ";\n";
        for (std::size_t f = 0; f < facts.size(); ++f) {
            std::vector<std::string> given = {"held"};
            for (std::size_t g = 0; g < facts.size(); ++g)
                if (facts[g].hop > facts[f].hop) given.push_back(now[g]);
            os << "  " << obligationName(f) << ": assert property (@(posedge clk) !("
               << conjunction(given) << ") || " << now[f] << ");\n";
        }
        os << "  " << kContractName << ": assert property (@(posedge clk) held && " << contract
           << ");\n";
    }
    os << "endmodule\n"
       << "bind " << design.top << " " << kMonitorModule << " " << kMonitorInstance << " (.clk("
       << design.clock << "), .rst("
       << (design.reset.empty() ? "1'b0" : (design.resetActiveHigh ? "" : "!") + design.reset)
       << "));\n";
    return os.str();
}

std::vector<std::string> readable(const Interface& interface, const Fact& fact, bool resets,
                                  std::string* monitor) {
    automaton::SvaOptions options;
    options.name = "q";
    if (resets) options.reset = "rst";
    auto sva = automaton::toSva(automatonSignals(interface, fact.alphabet, fact.predicates),
                                fact.automaton, options);
    if (monitor != nullptr) *monitor = sva.monitor;
    const std::string prefix = "disable iff (rst) ";
    for (auto& property : sva.properties)
        if (property.rfind(prefix, 0) == 0) property.erase(0, prefix.size());
    return sva.properties;
}

std::string certificate(const Design& design, const Interface& interface,
                        const std::vector<Fact>& facts, const std::string& monitorFile,
                        const std::string& goal, int depth) {
    std::ostringstream os;
    const std::string monitor = design.top + "." + kMonitorInstance + ".";
    const auto obligation = [&](const std::string& name, const std::vector<std::string>& cuts,
                                int k, const std::string& property,
                                const std::vector<std::string>& use) {
        os << "\n[obligation " << name << "]\n";
        if (k > 0)
            os << "mode kind\ndepth " << k << "\n";
        else
            os << "mode pdr\n";
        if (!use.empty()) os << "use";
        for (const auto& other : use) os << " " << other;
        if (!use.empty()) os << "\n";
        for (const auto& net : cuts) os << "cut " << inTop(design, net) << "\n";
        os << "property " << property << "\n";
    };

    os << "[options]\nfrontend slang\nrtl-mode strict\nmode compose\ngoal " << goal << "\n";
    const auto inputs = interface.nets(false);
    std::vector<std::string> names;
    for (std::size_t f = 0; f < facts.size(); ++f) {
        names.push_back(obligationName(f));
        obligation(names.back(), facts[f].cuts, facts[f].depth, monitor + names.back(), {});
    }
    if (!facts.empty()) {
        auto ports = interface.nets(true);
        ports.insert(ports.end(), inputs.begin(), inputs.end());
        obligation(kContractName, ports, 1, monitor + kContractName, names);
        names = {kContractName};
    }
    obligation("goal", inputs, depth, goal, names);

    os << "\n[files]\n";
    for (const auto& file : design.files) os << file << "\n";
    if (!facts.empty()) os << monitorFile << "\n";
    os << "\n[design]\ntop " << design.top << "\n";
    for (const auto& dir : design.includeDirs) os << "include " << dir << "\n";
    for (const auto& define : design.defines) os << "define " << define << "\n";
    os << "clock " << design.clock << "\n";
    if (!design.reset.empty())
        os << "reset " << design.reset << (design.resetActiveHigh ? " high\n" : " low\n");
    os << "\n[resource]\ntimeout 300\n";
    return os.str();
}

}  // namespace ag
}  // namespace smart
