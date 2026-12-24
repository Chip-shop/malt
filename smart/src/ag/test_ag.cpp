// Tests for `smart --ag`. Without arguments, those that need no EBMC. With a
// directory of fixtures and one to write to, whole proofs; these are skipped
// when the EBMC cannot cut nets.

#include "AssumeGuarantee.h"
#include "Contract.h"

#include "Ebmc.h"

#include <algorithm>
#include <functional>
#include <future>
#include <iostream>
#include <string>
#include <vector>

namespace {

using namespace smart;
using namespace smart::ag;
using automaton::Atom;

int failures = 0;

void check(bool condition, const std::string& what) {
    std::cout << (condition ? "ok  " : "FAIL ") << what << "\n";
    if (!condition) ++failures;
}

bool contains(const std::string& text, const std::string& part) {
    return text.find(part) != std::string::npos;
}

// The child guarantees that `r` follows a `v`; the environment, that `d` keeps
// its value after a `v` without an `r`.
Interface twoSided() {
    return {"top.m",
            {{"v", "v", 1, 0, false}, {"d", "d.x", 70, 3, false}, {"r", "r", 1, 0, true}}};
}

std::vector<Fact> twoFacts() {
    Fact child, environment;
    child.output = true;
    child.hop = 1;
    child.alphabet = {0, 2};  // the automaton reads v, r, past v, past r
    child.automaton.always = {
        {{{Atom::Kind::True, 1, -1, {}}, true}, {{Atom::Kind::True, 2, -1, {}}, false}}};
    environment.alphabet = {0, 1, 2};  // v, d, r, past v, past d, past r
    environment.automaton.always = {{{{Atom::Kind::True, 3, -1, {}}, true},
                                     {{Atom::Kind::True, 5, -1, {}}, false},
                                     {{Atom::Kind::Equal, 1, 4, {}}, false}}};
    for (auto* fact : {&child, &environment}) {
        fact->automaton.violations.resize(1);
        fact->automaton.edges.assign(1, std::vector<automaton::Guard>(1));
    }
    return {child, environment};
}

void testContract() {
    const auto interface = twoSided();
    const auto facts = twoFacts();
    check(readable(interface, facts[0], true) == std::vector<std::string>{"(r) |-> (($past(v)))"} &&
              readable(interface, facts[1], true) ==
                  std::vector<std::string>{"(($past(v)) && !($past(r))) |-> (d.x == {$past(d.x)})"},
          "facts read as implications over ports and their past");

    // v, d (two limbs), r; the past of the first cycle is 0
    const Trace trace = {{1, 7, 1, 0}, {0, 8, 0, 1}};
    check(project(interface, trace, {1, 2}) ==
              Trace{{7, 1, 0, 0, 0, 0}, {8, 0, 1, 7, 1, 0}},
          "a projected step ends with the values of the one before");

    Design design;
    design.top = "top";
    design.clock = "clk";
    design.reset = "rst_n";
    const auto obligations = monitorSource(design, interface, facts, false);
    check(contains(obligations, "fact0: assert property (@(posedge clk) !(held) || f0);") &&
              contains(obligations, "fact1: assert property (@(posedge clk) !(held && f0) || f1);"),
          "a fact rests on itself and its equals only in the past, on larger hops also now");
    check(contains(obligations, ".rst(!rst_n)") && !contains(obligations, "assume"),
          "the obligations assume nothing outside themselves");
    const auto given = monitorSource(design, interface, facts, true, {{1, {5, 1}}});
    check(contains(given, "contract: assume property (@(posedge clk) f0 && f1);") &&
              !contains(given, "assert") && contains(given, "s1 == {64'd1, 64'd5}"),
          "for the goal the facts are assumed, and frozen signals pinned");
    check(!contains(monitorSource(design, interface, {}, true), "assume"),
          "without facts nothing is assumed");
    const auto task = certificate(design, interface, facts, "/w/contract.sv", "top.m.p", 2);
    check(contains(task, "goal top.m.p\n") &&
              contains(task, "mode kind\ndepth 2\nuse contract\ncut m.v\ncut m.d\n") &&
              contains(task, "use fact0 fact1\ncut m.r\ncut m.v\ncut m.d\n"),
          "the Crisp task cuts the inputs for the goal and all ports for the contract");
}

// Predicates over the signals, as the learner takes them from an e-graph.
void testPredicates() {
    using namespace egraph;
    Interface interface{"top.m", {{"a", "a", 8, 0, false, true}, {"b", "b", 8, 0, false}}};
    Fact fact;
    fact.alphabet = {0, 1};  // the automaton reads a, b, past a, past b, and the predicates
    const auto a = var(0, 8), b = var(1, 8), before = var(2, 8);
    fact.predicates = {binary(Equal, binary(BitAnd, a, constant(3)), constant(0)),
                       binary(AtMost, binary(AddWide, binary(AddWide, a, b), before), constant(300))};
    fact.automaton.always = {{{{Atom::Kind::True, 4, -1, {}}, false}},
                             {{{Atom::Kind::True, 5, -1, {}}, false}}};
    fact.automaton.violations.resize(1);
    fact.automaton.edges.assign(1, std::vector<automaton::Guard>(1));

    const auto steps = project(interface, {{4, 200}, {255, 40}, {8, 45}}, fact.alphabet, fact.predicates);
    check(steps == Trace{{4, 200, 0, 0, 1, 1}, {255, 40, 4, 200, 0, 1}, {8, 45, 255, 40, 1, 0}},
          "a step ends with the truth values of the predicates, whose sums do not wrap");
    check(readable(interface, fact, false) ==
              std::vector<std::string>{"(({a} & 8'd3) == 8'd0)", "({a} + b + {$past(a)} <= 10'd300)"},
          "expressions read signed ports as unsigned, and sums have room for the carry");
}

// The lines EBMC prints for each property.
void testProperties() {
    const auto found = ModelChecker::parseProperties(
        "Parsing\n[t.u.a] always (t.u.x): PROVED up to bound 0\n[t.u.c] cover (t.u.x): PROVED\n"
        "[t.m] always !(t.y): ASSUMED\n");
    check(found.asserted == std::vector<std::string>{"t.u.a"} &&
              found.assumed == std::vector<std::string>{"t.m"},
          "a cover property is no goal");
    bool refused = false;
    try {
        ModelChecker::parseProperties("[t.u.c] cover (t.u.x): PROVED up to bound 0\n");
    } catch (const std::runtime_error&) { refused = true; }
    check(refused, "a design that only covers has nothing to prove");
}

struct Run {
    pipeline::ExitCode code;
    Outcome outcome;
};

Run prove(const std::string& file, const std::string& top, const std::string& child,
          const std::string& work, const std::string& define,
          const std::vector<std::string>& more) {
    std::vector<std::string> words = {"smart", file, "--top", top, "--ag", "--module", child,
                                      "--workdir", work, "-q", "--jobs", "8",
                                      "--define", define};
    words.insert(words.end(), more.begin(), more.end());
    std::vector<char*> arguments;
    for (auto& word : words) arguments.push_back(word.data());
    pipeline::Options options;
    options.parseCommandLine(static_cast<int>(arguments.size()), arguments.data());
    Run run;
    run.code = proveWithContract(options, &run.outcome);
    return run;
}

void testProofs(const std::string& fixtures, const std::string& work) {
    const auto start = [&](const std::string& name, const std::string& child,
                           const std::string& define = "PATIENT") {
        return std::async(std::launch::async, prove, fixtures + "/" + name + ".sv", name + "_top",
                          child, work + "/" + name + "-" + define, define,
                          std::vector<std::string>());
    };
    auto handshake = start("handshake", "u_consumer"), dma = start("dma", "u_dma"),
         loop = start("loop", "u_a"), broken = start("handshake", "u_consumer", "HASTY"),
         trusting = start("handshake", "u_consumer", "TRUSTING");
    const auto verdict = [&](const std::string& name, const std::vector<std::string>& more = {}) {
        return std::async(std::launch::async, prove, fixtures + "/verdicts.sv", name + "_top", "u",
                          work + "/" + name, "UNUSED", more);
    };
    auto aligned = start("aligned", "u_burst"), lanes = start("lanes", "u_buffer"),
         signedReset = verdict("signedreset"), vacuous = verdict("broken"),
         overdue = verdict("overdue"),
         covered = verdict("covered"), late = verdict("late"),
         instant = verdict("covered", {"--bound", "0", "--workdir", work + "/instant"}),
         blind = verdict("covered", {"--traces", "0", "--workdir", work + "/blind"});
    const auto proved = [](const Run& run, std::size_t facts) {
        return run.code == pipeline::ExitCode::Success &&
               run.outcome.status == Outcome::Status::Proved && run.outcome.facts.size() == facts;
    };
    const auto sides = [](const Run& run, bool output) {
        return std::count_if(run.outcome.facts.begin(), run.outcome.facts.end(),
                             [&](const Fact& fact) { return fact.output == output; });
    };
    auto run = handshake.get();
    check(proved(run, 1) && sides(run, false) == 1 && run.outcome.assumed.empty(),
          "a payload held until it is accepted");
    run = trusting.get();
    check(proved(run, 0) &&
              run.outcome.assumed == std::vector<std::string>{"handshake_top.u_consumer.kept"},
          "what the design assumes itself is reported");
    run = dma.get();
    check(proved(run, 1) && sides(run, false) == 1 &&
              std::any_of(run.outcome.facts[0].automaton.always.begin(),
                          run.outcome.facts[0].automaton.always.end(),
                          [](const automaton::Cube& cube) {
                              return cube.size() == 1 &&
                                     cube[0].atom.kind == Atom::Kind::SumAtMostConst &&
                                     cube[0].atom.constant.front() == 200;
                          }),
          "a bound on the sum of two words");
    run = loop.get();
    check(run.outcome.status == Outcome::Status::Proved && sides(run, false) > 0 &&
              sides(run, true) > 0,
          "two sides that rest on each other");
    run = broken.get();
    check(run.code == pipeline::ExitCode::Failure && run.outcome.status == Outcome::Status::Refuted,
          "no contract for what the whole design violates");

    run = aligned.get();
    check(proved(run, 1) && run.outcome.facts[0].predicates.size() == 1,
          "an aligned address, by a predicate from the e-graph");
    run = lanes.get();
    check(proved(run, 1) && run.outcome.facts[0].alphabet.size() == 4 &&
              run.outcome.facts[0].predicates.size() == 1,
          "a bound on the sum of four words");

    const auto refuted = [](const Run& run) { return run.outcome.status == Outcome::Status::Refuted; };
    check(refuted(signedReset.get()), "an active-high reset may be a signed bit");
    for (auto* contradicted : {&vacuous, &overdue}) {
        run = contradicted->get();
        check(run.outcome.status == Outcome::Status::Unknown && contains(run.outcome.reason, "no run"),
              "assumptions that the design contradicts, early or late, prove nothing");
    }
    check(refuted(covered.get()), "a cover property beside the goal is not taken for it");
    check(refuted(late.get()), "a goal that fails later than the first search goes is refuted");
    check(refuted(instant.get()), "a first search of no cycles ends");
    check(blind.get().code == pipeline::ExitCode::UserError, "without simulation there is nothing to learn from");
}

}  // namespace

int main(int argc, char** argv) {
    if (argc == 1) {
        testContract();
        testPredicates();
        testProperties();
    } else {
        if (!ModelChecker::supportsCuts(helper::ebmcExecutable())) {
            std::cout << "skipped: " << helper::ebmcExecutable() << " has no --cutpoint\n";
            return 77;
        }
        testProofs(argv[1], argv[2]);
    }
    std::cout << (failures == 0 ? "all ag tests passed\n" : "some ag tests failed\n");
    return failures == 0 ? 0 : 1;
}
