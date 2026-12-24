// Tests for the e-graph, its SystemVerilog rules and the predicate pool.
//
// The rules are checked against the meaning of the operators: after a rule has
// run, every node of the e-graph must have the value of its class, in all
// cycles tried. That meaning is itself checked, against plain arithmetic here
// and against EBMC reading the printed text.

#include "SvaPredicatePool.h"

#include "AutomatonToSva.h"
#include "Ebmc.h"

#include <algorithm>
#include <cstdio>
#include <filesystem>
#include <fstream>
#include <functional>
#include <iostream>
#include <map>
#include <optional>
#include <random>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>

#include <unistd.h>

namespace {

namespace fs = std::filesystem;
using namespace smart::egraph;
using smart::automaton::InterfaceSignal;
using smart::automaton::LearnerOptions;
using smart::automaton::LearnStatus;
using smart::automaton::Step;
using smart::automaton::TraceSet;
using Signals = std::vector<InterfaceSignal>;
using Trace = std::vector<Step>;

int failures = 0;

void check(bool condition, const std::string& what) {
    std::cout << (condition ? "ok  " : "FAIL ") << what << "\n";
    if (!condition) ++failures;
}

// std::mt19937_64 is specified bit for bit, the distributions are not.
struct Random {
    std::mt19937_64 engine;
    explicit Random(std::uint64_t seed) : engine(seed) {}
    std::uint64_t below(std::uint64_t n) { return engine() % n; }
    int upTo(int n) { return static_cast<int>(below(static_cast<std::uint64_t>(n) + 1)); }
};

// --- does every class have one value? ----------------------------------------

using Values = std::map<int, Planes>;  // of each signal

// The nodes whose value is not that of their class, as text. The first word of
// cycles is not looked at: there, `$past` has nothing before it.
std::vector<std::string> disagreements(const EGraph& graph, const Values& signals, std::size_t words) {
    std::vector<std::pair<Node, ClassId>> nodes;
    graph.forEachNode([&](const Node& node, ClassId id) { nodes.emplace_back(node, id); });
    std::map<ClassId, Planes> value;
    std::vector<std::string> wrong;
    const auto same = [&](const Planes& x, const Planes& y) {
        for (std::size_t bit = 0; bit < std::max(x.size(), y.size()); ++bit)
            for (std::size_t w = 1; w < words; ++w)
                if ((bit < x.size() ? x[bit][w] : 0) != (bit < y.size() ? y[bit][w] : 0)) return false;
        return true;
    };
    std::vector<bool> done(nodes.size());
    for (bool progress = true; progress;) {
        progress = false;
        for (std::size_t n = 0; n < nodes.size(); ++n) {
            const Node& node = nodes[n].first;
            const ClassId id = nodes[n].second;
            const auto known = [&](int i) { return i >= node.arity || value.count(node.children[i]) != 0; };
            if (done[n] || !known(0) || !known(1)) continue;
            const Planes none;
            const auto child = [&](int i) -> const Planes& {
                return i < node.arity ? value.at(node.children[i]) : none;
            };
            const auto result = node.op == Var ? signals.at(static_cast<int>(node.data[0]))
                                               : apply(node.op, node.data, child(0), child(1), words);
            const auto [found, first] = value.emplace(id, result);
            if (!first && !same(found->second, result))
                wrong.push_back(std::string(name(node.op)) + " in class " + std::to_string(id));
            // The fact is a promise about the value.
            const auto fact = static_cast<std::size_t>(graph.fact(id));
            if (result.size() > fact && !same(Planes(result.begin() + static_cast<std::ptrdiff_t>(fact),
                                                     result.end()), {}))
                wrong.push_back("the width of class " + std::to_string(id));
            done[n] = progress = true;
        }
    }
    if (std::count(done.begin(), done.end(), false) > 0) wrong.push_back("a class without a leaf");
    return wrong;
}

// All valuations of the signals, each after each other one if `pairs`, from
// the second word of cycles on.
Values exhaustive(const std::map<int, int>& widths, bool pairs, std::size_t& words) {
    int total = 0;
    for (const auto& [id, width] : widths) total += width;
    const std::uint64_t count = std::uint64_t{1} << total;
    std::vector<std::uint64_t> cycles;
    for (int i = 0; i < 64; ++i) cycles.push_back(static_cast<std::uint64_t>(i) % count);
    for (std::uint64_t x = 0; x < count; ++x) {
        if (!pairs) cycles.push_back(x);
        for (std::uint64_t y = 0; pairs && y < count; ++y) cycles.insert(cycles.end(), {x, y});
    }
    while (cycles.size() % 64 != 0) cycles.push_back(0);
    words = cycles.size() / 64;
    Values values;
    int offset = 0;
    for (const auto& [id, width] : widths) {
        Planes planes(static_cast<std::size_t>(width), Plane(words));
        for (std::size_t step = 0; step < cycles.size(); ++step)
            for (int bit = 0; bit < width; ++bit)
                planes[static_cast<std::size_t>(bit)][step / 64] |=
                    (cycles[step] >> (offset + bit) & 1) << (step % 64);
        values.emplace(id, std::move(planes));
        offset += width;
    }
    return values;
}

// --- the rules ----------------------------------------------------------------

bool mentions(const Pattern& pattern, std::initializer_list<Op> ops) {
    return (pattern.variable < 0 && std::find(ops.begin(), ops.end(), pattern.op) != ops.end()) ||
           std::any_of(pattern.children.begin(), pattern.children.end(),
                       [&](const Pattern& child) { return mentions(child, ops); });
}
int variables(const Pattern& pattern) {
    int count = pattern.variable + 1;
    for (const auto& child : pattern.children) count = std::max(count, variables(child));
    return count;
}
// The pattern over these terms; null if `!`, `&&` or `||` would get a word.
TermPtr instance(const Pattern& pattern, const std::vector<TermPtr>& terms, const Data& data) {
    if (pattern.variable >= 0) return terms[static_cast<std::size_t>(pattern.variable)];
    auto term = std::make_shared<Term>();
    term->op = pattern.op;
    term->data = pattern.boundData < 0 ? pattern.data : data;
    for (const auto& child : pattern.children) {
        term->children.push_back(instance(child, terms, data));
        if (term->children.back() == nullptr) return nullptr;
        if ((pattern.op == Not || pattern.op == And || pattern.op == Or) &&
            width(*term->children.back()) > 1)
            return nullptr;
    }
    return term;
}

struct Verdict {
    int instances = 0;  // in which the rule did something
    std::string wrong;  // the first one in which it should not have
};

// Run one rule by itself on its left side over every choice of small signals
// and constants, and compare for all values of the signals.
Verdict examine(const Rule& rule) {
    Verdict verdict;
    const int count = variables(rule.left);
    const bool pairs = mentions(rule.left, {Prev, Stable});
    std::vector<Data> data{{}};
    if (mentions(rule.left, {Add, BitNot})) data = {{1}, {2}, {3}, {4}};
    if (mentions(rule.left, {Slice})) data = {{0, 0}, {1, 0}, {2, 0}, {1, 1}, {2, 1}, {2, 2}, {3, 1}, {4, 3}};
    // Signals of 1 to 3 bits, each one twice so that two can be the same, and
    // constants that fit them and that do not.
    std::vector<TermPtr> choices;
    for (const std::uint64_t value : {0, 1, 2, 3, 4, 5, 7, 8}) choices.push_back(constant(value));
    for (int s = 0; s < count; ++s)
        for (int width = 1; width <= 3; ++width) choices.push_back(var(s * 3 + width, width));
    std::size_t total = 1;
    for (int v = 0; v < count; ++v) total *= choices.size();
    std::map<std::map<int, int>, std::pair<Values, std::size_t>> made;
    for (std::size_t code = 0; code < total; ++code) {
        std::vector<TermPtr> terms;
        std::map<int, int> widths;
        for (std::size_t rest = code; terms.size() < static_cast<std::size_t>(count); rest /= choices.size()) {
            terms.push_back(choices[rest % choices.size()]);
            if (terms.back()->op == Var)
                widths[static_cast<int>(terms.back()->data[0])] = static_cast<int>(terms.back()->data[1]);
        }
        for (const auto& d : data) {
            const auto term = instance(rule.left, terms, d);
            if (term == nullptr) continue;
            EGraph graph = svaEGraph();
            graph.add(*term);
            const auto nodes = graph.nodeCount(), classes = graph.classCount();
            std::vector<std::string> wrong;
            try {
                graph.saturate({rule}, {2, 1000});
            } catch (const std::logic_error& error) {
                wrong.push_back(error.what());
            }
            if (graph.nodeCount() == nodes && graph.classCount() == classes) continue;
            ++verdict.instances;
            if (wrong.empty()) {
                auto& [values, words] = made[widths];
                if (values.empty()) values = exhaustive(widths, pairs, words);
                wrong = disagreements(graph, values, words);
            }
            if (!wrong.empty() && verdict.wrong.empty()) {
                Signals names;
                for (int s = 0; s <= 3 * count; ++s) names.push_back({"s" + std::to_string(s), 1});
                verdict.wrong = toSva(*term, names) + ": " + wrong.front();
            }
        }
    }
    return verdict;
}

void testRules() {
    int instances = 0;
    std::set<std::string> names;
    std::string idle, wrong;
    for (const auto& rule : svaRules()) {
        const auto verdict = examine(rule);
        instances += verdict.instances;
        names.insert(rule.name);
        if (verdict.instances == 0) idle += " " + rule.name;
        if (!verdict.wrong.empty()) wrong += "\n     " + rule.name + ": " + verdict.wrong;
    }
    check(wrong.empty(), std::to_string(svaRules().size()) + " rules hold for all values, in " +
                             std::to_string(instances) + " instances" + wrong);
    check(idle.empty(), "every rule was seen to do something" + idle);
    check(names.size() == svaRules().size(), "every rule has a name of its own");

    // The same check must find these out.
    const auto pattern = [](Op op, std::vector<Pattern> children) {
        Pattern result;
        result.op = op;
        result.children = std::move(children);
        if (op == Add) result.boundData = 0;
        return result;
    };
    Pattern a, b;
    a.variable = 0;
    b.variable = 1;
    const auto becomes = [](Op op, bool swapped) {
        return [op, swapped](EGraph& graph, const Match& match) -> std::optional<ClassId> {
            Node node;
            node.op = op;
            node.arity = 2;
            node.children = {match.classes[swapped ? 1 : 0], match.classes[swapped ? 0 : 1]};
            return graph.add(node);
        };
    };
    const std::vector<Rule> planted = {
        {"a sum that wraps as one that does not", pattern(Add, {a, b}), becomes(AddWide, false)},
        {"!(a < b) as b < a", pattern(Not, {pattern(Less, {a, b})}), becomes(Less, true)},
        {"a + b as a | b", pattern(AddWide, {a, b}), becomes(BitOr, false)},
        {"$past(a) as a", pattern(Prev, {a}),
         [](EGraph&, const Match& match) { return std::optional<ClassId>(match.classes[0]); }}};
    for (const auto& rule : planted) check(!examine(rule).wrong.empty(), "found wrong: " + rule.name);
}

// --- expressions at random ------------------------------------------------------

// Random cycles over the signals in which words often repeat, agree, or are
// near the ends of their range, so that equalities and carries do happen.
Trace randomTrace(const Signals& signals, std::size_t length, Random& random) {
    const TraceSet layout(signals);
    Trace trace;
    for (std::size_t t = 0; t < length; ++t) {
        Step step;
        for (std::size_t s = 0; s < signals.size(); ++s) {
            const int width = signals[s].width;
            const auto how = random.below(8);
            const auto other = random.below(signals.size());
            for (int limb = 0; limb < smart::automaton::limbCount(width); ++limb) {
                const int bits = std::min(64, width - 64 * limb);
                std::uint64_t value = random.engine();
                if (how == 0 && !trace.empty()) value = trace.back()[step.size()];
                if (how == 1 && other < s) value = step[static_cast<std::size_t>(layout.limbOffset(static_cast<int>(other)))];
                if (how == 2) value = limb == 0 ? random.below(5) : 0;
                if (how == 3) value = limb == 0 ? ~random.below(5) : ~std::uint64_t{0};
                step.push_back(bits == 64 ? value : value & ((std::uint64_t{1} << bits) - 1));
            }
        }
        trace.push_back(std::move(step));
    }
    return trace;
}

TermPtr randomTerm(const Signals& signals, int depth, bool history, Random& random) {
    for (;;) {
        if (depth == 0 || random.below(6) == 0) {
            if (random.below(4) == 0) return constant(random.below(2) != 0 ? random.below(9) : random.below(300));
            const int s = random.upTo(static_cast<int>(signals.size()) - 1);
            return var(s, signals[static_cast<std::size_t>(s)].width, signals[static_cast<std::size_t>(s)].isSigned);
        }
        const auto op = static_cast<Op>(Stable + random.upTo(BitNot - Stable));
        auto a = randomTerm(signals, depth - 1, history, random);
        try {
            if ((op == Prev || op == Stable) && !history) continue;
            if (op == Slice) {
                const int hi = random.upTo(writtenWidth(*a) - 1);
                return slice(a, hi, random.upTo(hi));
            }
            if (arity(op) == 1) return unary(op, a);
            return binary(op, a, randomTerm(signals, depth - 1, history, random));
        } catch (const std::invalid_argument&) {
            // A word where a truth value must be, say. Draw again.
        }
    }
}

Planes valueOf(const Term& term, const Values& signals, std::size_t words) {
    if (term.op == Var) return signals.at(static_cast<int>(term.data[0]));
    const auto child = [&](std::size_t i) {
        return i < term.children.size() ? valueOf(*term.children[i], signals, words) : Planes{};
    };
    return apply(term.op, term.data, child(0), child(1), words);
}

Values valuesOf(const Signals& signals, const Trace& trace) {
    TraceSet traces(signals);
    traces.add(true, trace);
    Values values;
    for (int s = 0; s < static_cast<int>(signals.size()); ++s) values.emplace(s, signalPlanes(traces, s));
    return values;
}

std::uint64_t at(const Planes& planes, std::size_t step) {
    std::uint64_t value = 0;
    for (std::size_t bit = 0; bit < planes.size(); ++bit) value |= (planes[bit][step / 64] >> (step % 64) & 1) << bit;
    return value;
}

// The operators against plain arithmetic.
void testMeaning() {
    Random random(1);
    const Signals signals{{"a", 9}, {"b", 7}, {"p"}, {"q"}};
    const auto trace = randomTrace(signals, 4096, random);
    const auto values = valuesOf(signals, trace);
    const std::size_t words = trace.size() / 64;
    bool right = true;
    const auto expect = [&](const TermPtr& term, auto model) {
        const auto planes = valueOf(*term, values, words);
        for (std::size_t t = 1; t < trace.size(); ++t) {
            const auto wanted = static_cast<std::uint64_t>(model(trace[t], trace[t - 1]));
            right = right && at(planes, t) == wanted && (wanted >> width(*term)) == 0;
        }
    };
    using S = const Step&;
    const auto a = var(0, 9), b = var(1, 7), p = var(2, 1), q = var(3, 1);
    expect(constant(300), [](S, S) { return 300; });
    expect(unary(Stable, a), [](S s, S before) { return s[0] == before[0]; });
    expect(unary(Prev, a), [](S, S before) { return before[0]; });
    expect(slice(a, 6, 2), [](S s, S) { return s[0] >> 2 & 31; });
    expect(binary(Equal, a, b), [](S s, S) { return s[0] == s[1]; });
    expect(binary(Differ, a, b), [](S s, S) { return s[0] != s[1]; });
    expect(binary(AtMost, a, b), [](S s, S) { return s[0] <= s[1]; });
    expect(binary(Less, a, b), [](S s, S) { return s[0] < s[1]; });
    expect(unary(Not, p), [](S s, S) { return s[2] ^ 1; });
    expect(binary(And, p, q), [](S s, S) { return s[2] & s[3]; });
    expect(binary(Or, p, q), [](S s, S) { return s[2] | s[3]; });
    expect(binary(BitAnd, a, b), [](S s, S) { return s[0] & s[1]; });
    expect(binary(BitOr, a, b), [](S s, S) { return s[0] | s[1]; });
    expect(binary(BitXor, a, b), [](S s, S) { return s[0] ^ s[1]; });
    expect(binary(AddWide, a, b), [](S s, S) { return s[0] + s[1]; });
    expect(binary(Add, a, b), [](S s, S) { return (s[0] + s[1]) % 512; });
    expect(unary(BitNot, b), [](S s, S) { return 127 - s[1]; });
    check(right, "every operator agrees with plain arithmetic on 4095 cycles");

    const Natural big = ones(130);
    check(fold(AddWide, {}, big, natural(1)) == Natural{0, 0, 4} && bitLength(big) == 130 &&
              fold(Less, {}, ones(129), big) == natural(1) && fold(Add, {130}, big, natural(1)).empty(),
          "constants of more than one limb");
    int refused = 0;
    for (const auto& bad : std::vector<std::function<void()>>{
             [&] { unary(Not, a); }, [&] { binary(And, p, a); }, [&] { slice(b, 7, 0); },
             [&] { constant(2, {4}); }, [&] { unary(Prev, unary(Stable, a)); }}) {
        try {
            bad();
        } catch (const std::invalid_argument&) {
            ++refused;
        }
    }
    check(refused == 5, "what is no expression is refused");
}

// What `$past` is in a first cycle, and what that means for moving it.
void testPast() {
    const Signals signals{{"a", 9}, {"p"}};
    const auto a = var(0, 9), p = var(1, 1);
    Random random(8);
    TraceSet traces(signals);
    std::vector<Step> steps;  // of all traces, one after the other
    for (int i = 0; i < 40; ++i) {
        const auto trace = randomTrace(signals, 1 + random.below(9), random);
        steps.insert(steps.end(), trace.begin(), trace.end());
        traces.add(true, trace);
    }
    Evaluator evaluate(traces);
    // The first cycles in which the two differ, and the later ones.
    const auto differ = [&](const TermPtr& x, const TermPtr& y) {
        std::pair<int, int> count;
        for (std::size_t t = 0; t < steps.size(); ++t)
            if (at(evaluate(x), t) != at(evaluate(y), t)) ++(traces.isFirst(t) ? count.first : count.second);
        return count;
    };
    bool exact = true;
    for (std::size_t t = 0; t < steps.size(); ++t) {
        const auto before = traces.isFirst(t) ? 0 : steps[t - 1][0];
        exact = exact && at(evaluate(unary(Prev, a)), t) == before &&
                at(evaluate(unary(Stable, a)), t) == (steps[t][0] == before) &&
                at(evaluate(unary(Prev, constant(5))), t) == (traces.isFirst(t) ? 0 : 5);
    }
    check(exact, "$past is 0 in the first cycle of every trace, and the cycle before in the others");

    const auto past = [](TermPtr e) { return unary(Prev, std::move(e)); };
    const std::pair<int, int> never{0, 0}, inFirst{40, 0};
    check(differ(past(binary(BitAnd, a, p)), binary(BitAnd, past(a), past(p))) == never &&
              differ(past(binary(Add, a, a)), binary(Add, past(a), past(a))) == never &&
              differ(past(binary(Less, a, p)), binary(Less, past(a), past(p))) == never,
          "$past moves over &, + and < in every cycle");
    check(differ(past(unary(Not, p)), unary(Not, past(p))) == inFirst &&
              differ(past(binary(Equal, a, a)), binary(Equal, past(a), past(a))) == inFirst &&
              differ(past(unary(BitNot, a)), unary(BitNot, past(a))) == inFirst,
          "over !, == and ~ in all but the first");
    const SvaPredicatePool pool(signals);
    check(std::all_of(pool.predicates().begin(), pool.predicates().end(),
                      [](const auto& e) { return e.isHistory == (lookBack(*e.term) == 1) &&
                                                 e.isHistory == (e.text.find("$past") + 1 || e.text.find("$stable") + 1); }),
          "a predicate that looks back says so");
}

// All rules together on deep expressions, wide signals among them.
void testRandomTerms() {
    Random random(2);
    const Signals signals{{"a", 8}, {"b", 8}, {"c", 3}, {"w", 70}, {"p"}, {"q"}};
    std::string wrong;
    std::size_t nodes = 0, cheaper = 0;
    constexpr int kRounds = 60, kTerms = 8;
    for (int round = 0; round < kRounds && wrong.empty(); ++round) {
        const auto values = valuesOf(signals, randomTrace(signals, 1024, random));
        EGraph graph = svaEGraph();
        std::vector<std::pair<TermPtr, ClassId>> terms;
        for (int i = 0; i < kTerms; ++i) {
            const auto term = randomTerm(signals, 4, true, random);
            terms.emplace_back(term, graph.add(*term));
        }
        try {
            graph.saturate(svaRules(), {8, 4000});
        } catch (const std::logic_error& error) {
            wrong = error.what();
            break;
        }
        nodes += graph.nodeCount();
        for (const auto& text : disagreements(graph, values, 16)) wrong += text + "; ";
        const auto best = graph.extractAll(svaCost);
        const std::function<std::uint64_t(const Term&)> cost = [&](const Term& term) {
            Node node;
            node.op = term.op;
            std::uint64_t sum = svaCost(node);
            for (const auto& child : term.children) sum += cost(*child);
            return sum;
        };
        for (const auto& [term, id] : terms) {
            const auto& found = best[graph.find(id)];
            if (found.cost != cost(*found.term) || found.cost > cost(*term)) wrong += "not the cheapest; ";
            cheaper += found.cost < cost(*term);
        }
    }
    check(wrong.empty(), "all rules together, " + std::to_string(kRounds * kTerms) + " random expressions, " +
                             std::to_string(nodes) + " nodes, " + std::to_string(cheaper) +
                             " made cheaper " + wrong);
}

// --- the engine -------------------------------------------------------------------

void testEngine() {
    const auto a = var(0, 8), b = var(1, 8);
    EGraph graph = svaEGraph();
    const auto fa = graph.add(*unary(Prev, a)), fb = graph.add(*unary(Prev, b));
    const auto ga = graph.add(*unary(Stable, unary(BitNot, a))), gb = graph.add(*unary(Stable, unary(BitNot, b)));
    graph.rebuild();
    check(graph.find(fa) != graph.find(fb) && graph.add(*unary(Prev, a)) == fa, "a node is stored once");
    graph.merge(graph.add(*a), graph.add(*b));
    graph.rebuild();
    check(graph.find(fa) == graph.find(fb) && graph.find(ga) == graph.find(gb) && graph.classCount() == 4 &&
              graph.nodeCount() == 5,
          "equal operands make equal results, at any height");

    bool caught = false;
    try {
        graph.merge(graph.add(*constant(1)), graph.add(*constant(2)));
        graph.rebuild();
    } catch (const std::logic_error&) {
        caught = true;
    }
    check(caught, "1 == 2 is noticed");

    // Whatever comes first, and in one call or two, the result is the same.
    const auto sum = [&](std::vector<int> order) {
        TermPtr term = var(order[0], 8);
        for (std::size_t i = 1; i < order.size(); ++i) term = binary(AddWide, term, var(order[i], 8));
        return term;
    };
    std::set<std::string> texts;
    std::set<std::size_t> sizes;
    const Signals names{{"a", 8}, {"b", 8}, {"c", 8}, {"d", 8}};
    for (const bool twice : {false, true}) {
        for (const auto& order : std::vector<std::vector<int>>{{0, 1, 2, 3}, {3, 1, 0, 2}, {2, 3, 1, 0}}) {
            EGraph other = svaEGraph();
            const auto id = other.add(*sum(order));
            if (twice) other.saturate(svaRules());
            other.add(*sum({1, 3, 2, 0}));
            other.saturate(svaRules());
            texts.insert(toSva(*other.extract(id, svaCost).term, names));
            sizes.insert(other.nodeCount());
        }
    }
    check(texts == std::set<std::string>{"{2'd0, a} + b + c + d"} && sizes.size() == 1,
          "the result does not depend on the order: " + *texts.begin());

    EGraph small = svaEGraph();
    small.add(*sum({0, 1, 2, 3}));
    check(!small.saturate(svaRules(), {100, 12}) && small.nodeCount() < 20 && small.saturate(svaRules()) &&
              small.nodeCount() == *sizes.begin(),
          "a limit stops the rules, and another call goes on");
}

// --- equal expressions share one class ----------------------------------------------

// The sums of exactly these signals in every order and with all parentheses.
std::vector<TermPtr> allSums(const std::vector<int>& ids, int width) {
    if (ids.size() == 1) return {var(ids[0], width)};
    std::vector<TermPtr> result;
    for (std::uint32_t left = 1; left + 1 < 1u << ids.size(); ++left) {
        std::vector<int> x, y;
        for (std::size_t i = 0; i < ids.size(); ++i) (left >> i & 1 ? x : y).push_back(ids[i]);
        for (const auto& a : allSums(x, width))
            for (const auto& b : allSums(y, width)) result.push_back(binary(AddWide, a, b));
    }
    return result;
}

void testCanonicalForms() {
    const Signals names{{"len0", 8}, {"len1", 8}, {"len2", 8}, {"len3", 8}, {"addr", 32}, {"valid"}, {"ready"}};
    // In one e-graph: how many classes these are, and how the first is written.
    const auto quotient = [&](const std::vector<TermPtr>& terms) {
        EGraph graph = svaEGraph();
        std::vector<ClassId> ids;
        for (const auto& term : terms) ids.push_back(graph.add(*term));
        const bool done = graph.saturate(svaRules());
        std::set<ClassId> classes;
        for (const auto id : ids) classes.insert(graph.find(id));
        return std::to_string(classes.size()) + (done ? ": " : " (stopped): ") +
               toSva(*graph.extract(ids[0], svaCost).term, names);
    };
    const auto expect = [&](const std::vector<TermPtr>& terms, const std::string& wanted) {
        const auto found = quotient(terms);
        check(found == wanted, std::to_string(terms.size()) + " expressions, classes " + found +
                                   (found == wanted ? "" : ", not " + wanted));
    };
    const auto wide = [](TermPtr x, TermPtr y) { return binary(AddWide, std::move(x), std::move(y)); };
    const auto is = [](TermPtr x, std::uint64_t k) { return binary(Equal, std::move(x), constant(k)); };

    std::vector<TermPtr> bounds;  // <= 192 in four ways
    for (const auto& sum : allSums({0, 1, 2, 3}, 8)) {
        bounds.push_back(binary(AtMost, sum, constant(192)));
        bounds.push_back(binary(Less, sum, constant(193)));
        bounds.push_back(unary(Not, binary(Less, constant(192), sum)));
        bounds.push_back(binary(AtMost, wide(constant(8), sum), constant(200)));
    }
    expect(bounds, "1: len0 + len1 + len2 + len3 <= 10'd192");

    const auto addr = var(4, 32), low = binary(BitAnd, addr, constant(3));
    expect({is(low, 0), is(slice(addr, 1, 0), 0), is(binary(BitAnd, constant(3), addr), 0),
            unary(Not, binary(Less, constant(0), low)), binary(AtMost, low, constant(0)),
            binary(Less, low, constant(1)), is(binary(BitAnd, binary(BitAnd, addr, constant(7)), low), 0)},
           "1: (addr & 32'd3) == 32'd0");
    expect({is(slice(addr, 7, 4), 5), is(binary(BitAnd, addr, constant(240)), 80)}, "1: (addr & 32'd240) == 32'd80");
    expect({unary(Stable, addr), binary(Equal, addr, unary(Prev, addr)), binary(Equal, unary(Prev, addr), addr),
            unary(Not, binary(Differ, addr, unary(Prev, addr)))}, "1: $stable(addr)");
    const auto a = var(0, 8), b = var(1, 8), v = var(5, 1), r = var(6, 1);
    expect({unary(Prev, wide(a, b)), wide(unary(Prev, b), unary(Prev, a))}, "1: $past({1'd0, len0} + len1)");
    const auto no = [](TermPtr x) { return unary(Not, std::move(x)); };
    const auto past = [](TermPtr x) { return unary(Prev, std::move(x)); };
    expect({past(binary(And, v, r)), binary(And, past(r), past(v)), no(binary(Or, no(past(v)), past(no(r)))),
            binary(BitAnd, past(v), past(r))}, "1: $past(valid && ready)");
    expect({past(binary(AtMost, a, b)), binary(AtMost, past(a), past(b)), no(binary(Less, past(b), past(a))),
            no(past(binary(Less, b, a)))}, "1: $past(len0 <= len1)");
    expect({binary(BitAnd, past(a), past(b)), past(binary(BitAnd, b, a))}, "1: $past(len0 & len1)");
    // $rose, $fell and $changed as they are defined, and otherwise.
    expect({binary(And, v, no(past(v))), binary(Less, past(v), v), no(binary(AtMost, v, past(v))),
            binary(And, v, no(unary(Stable, v))), binary(And, binary(Differ, v, past(v)), v),
            no(binary(Or, past(v), no(v)))}, "1: !$past(valid) && valid");
    expect({binary(And, no(v), past(v)), binary(Less, v, past(v)), no(binary(AtMost, past(v), v)),
            binary(And, no(v), no(unary(Stable, v))), binary(And, binary(Differ, v, past(v)), no(v)),
            no(binary(Or, v, no(past(v))))}, "1: !valid && $past(valid)");
    expect({binary(Differ, addr, past(addr)), no(unary(Stable, addr)), no(binary(Equal, past(addr), addr))},
           "1: !$stable(addr)");
    expect({past(v), v, unary(Stable, v), binary(And, v, past(v)), past(no(v))}, "5: $past(valid)");
    expect({unary(Not, binary(And, v, unary(Not, r))), binary(Or, r, unary(Not, v)), binary(AtMost, v, r),
            binary(Or, unary(Not, v), binary(And, r, binary(Or, r, v)))}, "1: !valid || ready");
    expect({unary(Stable, constant(5)), binary(AtMost, a, constant(255)), binary(Or, v, unary(Not, v)),
            binary(AtMost, a, wide(b, a)), constant(1)}, "1: 1'd1");
    // Not equal, though they look it: the first sum wraps at 256.
    expect({binary(AtMost, binary(Add, a, b), constant(192)), binary(AtMost, wide(a, b), constant(192))},
           "2: len0 + len1 <= 8'd192");
    expect({binary(AtMost, wide(a, b), constant(192)), binary(AtMost, wide(a, b), constant(191)),
            binary(Less, a, b), binary(Less, b, a), wide(a, a), a}, "6: len0 + len1 <= 9'd192");
}

// --- how much the grammar shrinks ------------------------------------------------------

// Every expression of the pool's default grammar, written out: a word operator
// on two words, or on a word and a constant on either side.
struct Written {
    TermPtr term;
    bool sum;
};
std::vector<Written> writeOut(int signals, int size, int depth) {
    std::vector<Written> result;
    if (size == 1)
        for (int s = 0; s < signals; ++s) result.push_back({var(s, 8), false});
    if (depth == 0) return result;
    for (const auto& production : PoolOptions{}.words) {
        const bool sum = production.op == AddWide;
        for (int left = 1; left + 1 < size; ++left) {
            const auto ys = writeOut(signals, size - 1 - left, depth - 1);
            for (const auto& x : writeOut(signals, left, depth - 1))
                for (const auto& y : ys)
                    if (sum || (!x.sum && !y.sum)) result.push_back({binary(production.op, x.term, y.term), sum});
        }
        for (const auto& x : size < 3 ? std::vector<Written>{} : writeOut(signals, size - 2, depth - 1)) {
            for (const auto k : production.constants) {
                if (!sum && x.sum) continue;
                result.push_back({binary(production.op, x.term, constant(k)), sum});
                result.push_back({binary(production.op, constant(k), x.term), sum});
            }
        }
    }
    return result;
}

void testCompression() {
    Random random(3);
    for (const auto& [count, size] : std::vector<std::pair<int, int>>{{2, 5}, {2, 7}, {3, 7}, {4, 5}, {4, 7}}) {
        Signals signals;
        for (int s = 0; s < count; ++s) signals.push_back({"x" + std::to_string(s), 8});
        PoolOptions options;
        options.wordSize = size;
        const SvaPredicatePool pool(signals, options);
        const auto& census = pool.census();

        // The same by brute force: all of it in one e-graph.
        EGraph graph = svaEGraph();
        std::vector<ClassId> ids;
        for (int s = 1; s <= size; ++s)
            for (const auto& written : writeOut(count, s, options.wordDepth)) ids.push_back(graph.add(*written.term));
        const bool done = graph.saturate(svaRules());
        std::set<ClassId> classes;
        for (const auto id : ids) classes.insert(graph.find(id));

        // And by value: classes that agree in 4096 cycles are taken for equal.
        const auto values = valuesOf(signals, randomTrace(signals, 4096, random));
        const auto best = graph.extractAll(svaCost);
        std::set<Planes> meanings;
        for (const auto id : classes) {
            auto planes = valueOf(*best[id].term, values, 64);
            while (!planes.empty() && planes.back() == Plane(64)) planes.pop_back();
            meanings.insert(std::move(planes));
        }
        const auto ratio = std::to_string(static_cast<double>(census.words) / static_cast<double>(census.wordClasses));
        check(done && census.complete && ids.size() == census.words && classes.size() == census.wordClasses,
              std::to_string(count) + " signals, words up to size " + std::to_string(size) + ": " +
                  std::to_string(census.words) + " expressions, " + std::to_string(census.wordClasses) +
                  " classes, " + ratio.substr(0, ratio.find('.') + 2) + " to 1; the pool and brute force agree");
        check(meanings.size() == classes.size(), "  no two of the classes have the same values");
    }
}

// --- the pool ----------------------------------------------------------------------------

Trace withStep(Trace trace, Step last) {
    trace.push_back(std::move(last));
    return trace;
}

struct Problem {
    std::string name;
    Signals signals;
    // A cycle that keeps the rule, or one that breaks it, after `before`. None
    // if there it cannot be broken.
    std::function<Step(Random&, const Trace& before, bool keep)> draw;

    TraceSet traces(std::uint64_t seed, int count = 60) const {
        Random random(seed);
        TraceSet result(signals);
        for (int i = 0; i < count; ++i) {
            Trace trace;
            const auto length = 2 + random.below(10);
            while (trace.size() < length) trace.push_back(draw(random, trace, true));
            const bool positive = i % 2 == 0;
            auto last = draw(random, trace, positive);
            for (; last.empty(); last = draw(random, trace, positive)) trace.push_back(draw(random, trace, true));
            result.add(positive, withStep(trace, std::move(last)));
        }
        return result;
    }
};

Problem sumOfFour() {
    return {"sum of four", {{"len0", 8}, {"len1", 8}, {"len2", 8}, {"len3", 8}},
            [](Random& random, const Trace&, bool keep) {
                for (;;) {
                    Step step;
                    for (int i = 0; i < 4; ++i) step.push_back(random.below(random.below(2) != 0 ? 193 : 65));
                    const auto rest = step[0] + step[1] + step[2];
                    if (rest <= 192 && random.below(3) == 0) step[3] = keep ? 192 - rest : 193 - rest;
                    if ((rest + step[3] <= 192) == keep) return step;
                }
            }};
}

Problem aligned() {
    return {"aligned address", {{"valid"}, {"addr", 32}}, [](Random& random, const Trace&, bool keep) {
                const auto addr = random.engine() >> 32;
                if (keep) return random.below(2) != 0 ? Step{1, addr & ~std::uint64_t{3}} : Step{0, addr};
                return Step{1, (addr & ~std::uint64_t{3}) + 1 + random.below(3)};
            }};
}

Problem credits() {  // what is out and what is left make 16
    return {"credits", {{"used", 5}, {"free", 5}}, [](Random& random, const Trace&, bool keep) {
                const auto used = random.below(17);
                const auto off = random.below(16 - used + 1);
                return Step{used, keep ? 16 - used : off + (off == 16 - used ? 1 : 0)};
            }};
}

Problem counter() {
    return {"counter", {{"count", 6}, {"mark", 6}}, [](Random& random, const Trace& before, bool keep) {
                const auto next = before.empty() ? random.below(20) : before.back()[0] + 1;
                return Step{keep ? next : next + 1 + random.below(5), random.below(64)};
            }};
}

Problem monotonic() {
    return {"monotonic", {{"cnt", 8}, {"mark", 8}}, [](Random& random, const Trace& before, bool keep) {
                const auto last = before.empty() ? 1 + random.below(60) : before.back()[0];
                return Step{keep ? last + random.below(4) * random.below(4) : random.below(last), random.below(256)};
            }};
}

Problem stableUntilReady() {
    return {"backpressure", {{"valid"}, {"ready"}, {"data", 16}}, [](Random& random, const Trace& before, bool keep) {
                // Data often stays without having to.
                const bool stays = !before.empty() && random.below(2) != 0;
                const Step any{random.below(3) != 0, random.below(2), stays ? before.back()[2] : random.below(65536)};
                if (before.empty() || before.back()[0] == 0 || before.back()[1] != 0) return keep ? any : Step{};
                const auto data = before.back()[2];
                if (keep) return Step{1, any[1], data};
                return random.below(2) != 0 ? Step{0, any[1], data} : Step{1, any[1], data ^ (1 + random.below(65535))};
            }};
}

Problem grantAfterRequest() {
    return {"grant", {{"req"}, {"gnt"}, {"busy"}}, [](Random& random, const Trace& before, bool keep) {
                const bool due = !before.empty() && before.back()[0] != 0;
                if (!due && !keep) return Step{};
                return Step{random.below(2), due ? keep : random.below(2), random.below(2)};
            }};
}

void testSynthesis() {
    const std::vector<std::pair<Problem, std::string>> problems = {
        {sumOfFour(), "(len0 + len1 + len2 + len3 <= 10'd192)"},
        {aligned(), "(valid) |-> (((addr & 32'd3) == 32'd0))"},
        {credits(), "(used + free == 6'd16)"},
        {counter(), "##1 ((count == $past(count + 7'd1)))"},
        {monotonic(), "##1 (($past(cnt) <= cnt))"},
        {stableUntilReady(), "##1 (valid || !($past(valid && !ready))); "
                             "##1 (!($past(valid && !ready)) || ($stable(data)))"},
        {grantAfterRequest(), "##1 (gnt || !($past(req)))"}};
    for (const auto& [problem, wanted] : problems) {
        SvaPredicatePool pool(problem.signals);
        LearnerOptions options;
        options.maxStates = 1;
        const auto learned = learn(pool, problem.traces(5), options);
        std::string text = "nothing";
        if (learned.result.status == LearnStatus::Separated) {
            text.clear();
            for (const auto& property : smart::automaton::toSva(learned.signals, learned.result.automaton).properties)
                text += (text.empty() ? "" : "; ") + property;
        }
        check(text == wanted, problem.name + ": " + text + (text == wanted ? "" : ", not " + wanted));
    }
}

// New traces add predicates and split none.
void testPermanence() {
    const auto problem = sumOfFour();
    SvaPredicatePool pool(problem.signals);
    const auto before = pool.predicates().size();
    TraceSet traces(problem.signals);
    smart::automaton::ObsEquivPredicates observed(traces, {});
    bool same = true, apart = true;
    std::vector<std::string> texts;
    std::string sizes, split;
    Random random(9);
    for (int round = 0; round < 6; ++round) {
        const auto more = problem.traces(static_cast<std::uint64_t>(round) + 20, 4);
        for (const auto& trace : more.traces()) traces.add(trace.positive, more.steps(trace));
        pool.refresh(traces);
        observed.refresh();
        for (std::size_t p = 0; p < texts.size(); ++p) same = same && pool.predicates()[p].text == texts[p];
        texts.clear();
        std::set<ClassId> classes;
        for (const auto& predicate : pool.predicates()) {
            texts.push_back(predicate.text);
            apart = apart && classes.insert(pool.graph().find(predicate.id)).second;
        }
        sizes += " " + std::to_string(texts.size() - before);
        split += " " + std::to_string(observed.size());
    }
    check(same && apart, "6 rounds of traces: " + std::to_string(before) +
                             " predicates stay as they are, bounds added:" + sizes +
                             " (by observation alone, all of them:" + split + ")");

    // By value too: no two are equal, or each other's complement.
    const auto trace = randomTrace(problem.signals, 16384, random);
    TraceSet all(problem.signals);
    all.add(true, trace);
    const SvaPredicatePool fresh(problem.signals);
    std::set<Plane> meanings;
    for (std::size_t p = 0; p < fresh.predicates().size(); ++p) {
        auto holds = fresh.values(all, static_cast<int>(p));
        if (holds[0] >> 1 & 1)
            for (auto& word : holds) word = ~word;
        holds[0] &= ~std::uint64_t{1};  // the first cycle
        meanings.insert(holds);
    }
    check(meanings.size() == fresh.predicates().size() && fresh.census().complete,
          std::to_string(fresh.census().relations) + " comparisons of words, " +
              std::to_string(fresh.predicates().size()) + " predicates, no two of the same value");
}

// A pool that is told its predicates, one by one.
void testInsert() {
    const Signals signals{{"a", 8}, {"b", 8}, {"p"}};
    PoolOptions empty;
    empty.words.clear();
    empty.wordSize = empty.relationSize = empty.junctionSize = 0;
    empty.previous = false;
    SvaPredicatePool pool(signals, empty);
    const auto a = var(0, 8), b = var(1, 8), p = var(2, 1);
    // The first two are equal on the traces below, and two all the same.
    const auto first = pool.insert({binary(AtMost, a, b), binary(Less, a, b), binary(Less, b, a), unary(Not, p)});
    TraceSet traces(signals);
    traces.add(true, {{1, 2, 0}, {7, 3, 1}});
    const auto holds = [&](const std::pair<int, bool>& literal) {  // in the two cycles
        return pool.values(traces, literal.first)[0] % 4 == (literal.second ? 1 : 2);
    };
    const bool alike = holds(first[0]) && holds(first[1]);
    check(alike && first[0].first != first[1].first && first[2] == std::make_pair(first[0].first, !first[0].second) &&
              !first[3].second && pool.insert({unary(Not, binary(Less, b, a))}) == std::vector<std::pair<int, bool>>{first[0]},
          "an expression inserted again, or its negation, is the predicate it was");
    bool refused = false;
    try {
        pool.insert({binary(AtMost, a, constant(255))});
    } catch (const std::invalid_argument&) {
        refused = true;
    }
    check(refused, "what always holds is no predicate");

    // An e-graph that is full, so that no rule is applied any more.
    empty.limits.nodes = 1;
    SvaPredicatePool full(signals, empty);
    const auto less = full.insert({binary(Less, a, b)})[0];
    const auto notLess = full.insert({unary(Not, binary(Less, a, b))})[0], notP = full.insert({unary(Not, p)})[0];
    check(notLess == std::make_pair(less.first, !less.second) && !notP.second && full.insert({p})[0].first == notP.first,
          "a negation is one also in a full e-graph");
}

// --- without an e-graph of everything -------------------------------------------------------

Problem sumAtMostSum() {
    return {"sum at most a sum", {{"a", 8}, {"b", 8}, {"c", 8}, {"d", 8}}, [](Random& random, const Trace&, bool keep) {
                for (;;) {
                    const Step step{random.below(256), random.below(256), random.below(256), random.below(256)};
                    const auto left = step[0] + step[1], right = step[2] + step[3];
                    // Mostly near the limit.
                    if ((left <= right) == keep && (random.below(8) == 0 || left + 9 > right) && left < right + 9) return step;
                }
            }};
}

// Fixed bits anywhere in a word of any width. No constant of it is in the grammar.
Problem fixedBits(int width, Data mask, Data value) {
    return {"fixed bits of " + std::to_string(width), {{"en"}, {"op", width}},
            [=](Random& random, const Trace&, bool keep) {
                Step step{random.below(2)};
                for (std::size_t limb = 0; limb < mask.size(); ++limb) {
                    const int bits = std::min(64, width - 64 * static_cast<int>(limb));
                    step.push_back((random.engine() & ones(bits)[0] & ~mask[limb]) | value[limb]);
                }
                if (!keep) {
                    const int bit = random.upTo(width - 1);
                    if ((mask[static_cast<std::size_t>(bit / 64)] >> (bit % 64) & 1) == 0) return Step{};
                    step[1 + static_cast<std::size_t>(bit / 64)] ^= std::uint64_t{1} << (bit % 64);
                }
                return step;
            }};
}

Problem offsetBy(std::uint64_t k) {
    return {"offset", {{"x", 8}, {"y", 9}}, [k](Random& random, const Trace&, bool keep) {
                const auto x = random.below(256);
                return Step{x, x + k + (keep ? 0 : 1 + random.below(20))};
            }};
}

// Two states: nothing may go after an error until it is cleared. The word is noise.
Problem blocked() {
    return {"blocked by an error", {{"err"}, {"clr"}, {"go"}, {"tag", 8}}, [](Random& random, const Trace& before, bool keep) {
                bool stopped = false;
                for (const auto& step : before) stopped = step[0] != 0 || (stopped && step[1] == 0);
                if (!stopped && !keep) return Step{};
                return Step{random.below(6) == 0, random.below(5) == 0, stopped ? !keep : random.below(2), random.below(256)};
            }};
}

bool separates(const PoolResult& learned, const SvaPredicatePool& pool, const TraceSet& traces) {
    if (learned.result.status != LearnStatus::Separated) return false;
    std::vector<int> chosen;
    for (std::size_t s = traces.signals().size(); s < learned.signals.size(); ++s)
        for (std::size_t p = 0; p < pool.predicates().size(); ++p)
            if (pool.predicates()[p].text == learned.signals[s].name) chosen.push_back(static_cast<int>(p));
    const TraceSet layout(learned.signals);
    return std::all_of(traces.traces().begin(), traces.traces().end(), [&](const TraceSet::Trace& trace) {
        const auto steps = pool.extend(traces.steps(trace), chosen);
        return learned.result.automaton.firstViolation(layout, steps).has_value() != trace.positive;
    });
}

std::string written(const PoolResult& learned) {
    if (learned.result.status != LearnStatus::Separated) return "nothing";
    std::string text;
    for (const auto& property : smart::automaton::toSva(learned.signals, learned.result.automaton).properties)
        text += (text.empty() ? "" : "; ") + property;
    return text;
}

void testLazy() {
    const std::vector<std::pair<Problem, std::string>> problems = {
        {sumAtMostSum(), "({1'd0, a} + b <= c + d)"},
        {fixedBits(8, {0x64}, {0x24}), "((op & 8'd100) == 8'd36)"},
        {fixedBits(32, {3}, {0}), "((op & 32'd3) == 32'd0)"},
        {fixedBits(70, {0xf0f, 0x21}, {0x505, 0x20}),
         "((op & 70'h210000000000000f0f) == 70'h200000000000000505)"},
        {offsetBy(37), "(y == x + 9'd37)"},
        {sumOfFour(), "(len0 + len1 + len2 + len3 <= 10'd192)"},
        {aligned(), "(valid) |-> (((addr & 32'd3) == 32'd0))"},
        {credits(), "(used + free == 6'd16)"},
        {counter(), "##1 ((count == $past(count + 7'd1)))"},
        {monotonic(), "##1 (($past(cnt) <= cnt))"},
        {stableUntilReady(), "##1 (!($past(valid && !ready)) || valid); "
                             "##1 (!($past(valid && !ready)) || ($stable(data)))"},
        {grantAfterRequest(), "##1 (!($past(req)) || gnt)"}};
    for (const auto& [problem, wanted] : problems) {
        LazyLearner learner(problem.signals);
        const auto traces = problem.traces(5);
        const auto learned = learner.learn(traces);
        const auto text = written(learned);
        check(text == wanted && separates(learned, learner.pool(), traces),
              "lazily, " + problem.name + ": " + text + (text == wanted ? "" : ", not " + wanted) + ", e-graph of " +
                  std::to_string(learner.pool().graph().nodeCount()) + " nodes");
    }
    LazyLearner learner(blocked().signals);
    const auto traces = blocked().traces(5);
    const auto learned = learner.learn(traces);
    check(learned.result.automaton.states == 2 && separates(learned, learner.pool(), traces),
          "lazily, " + blocked().name + ": an automaton of 2 states: " + written(learned));
}

// Whatever the traces, what is learned separates them: the values it was chosen by
// are those of the expressions it is made of.
void testLazyOnAnyTraces() {
    Random random(12);
    int solved = 0, wrong = 0;
    constexpr int kSets = 100;
    for (int i = 0; i < kSets; ++i) {
        Signals signals;
        for (int s = 0, count = 2 + random.upTo(3); s < count; ++s)
            signals.push_back({"s" + std::to_string(s), std::vector<int>{1, 1, 3, 8, 32, 64, 70}[random.below(7)]});
        LazyOptions options;
        options.words = {{AddWide, {}}, {BitAnd, {3}}, {BitOr, {}}, {BitXor, {}}, {Add, {1}}, {BitNot, {}}, {Slice, {}}};
        options.clauseSize = 8;
        options.budget = 20000;
        if (i % 2 == 0) options.limits.nodes = 1;  // so that no rule is applied
        TraceSet traces(signals);
        const auto shortest = 1 + random.below(3) * 60;  // some of several blocks
        for (int t = 0, count = 2 + random.upTo(8); t < count; ++t)
            traces.add(t % 2 == 0, randomTrace(signals, shortest + random.below(20), random));
        LazyLearner learner(signals, options);
        LearnerOptions limits;
        limits.maxStates = 1;
        limits.timeoutMs = 50;
        const auto learned = learner.learn(traces, limits);
        solved += learned.result.status == LearnStatus::Separated;
        wrong += learned.result.status == LearnStatus::Separated && !separates(learned, learner.pool(), traces);
    }
    check(wrong == 0 && solved > kSets / 2, std::to_string(solved) + " of " + std::to_string(kSets) +
                                                " sets of random traces separated, and in truth");

    const auto problem = sumOfFour();
    LazyOptions poor;
    poor.budget = 1;
    LazyLearner stopped(problem.signals, poor);
    const auto traces = problem.traces(5);
    LearnerOptions limits;
    limits.timeoutMs = 500;
    const auto learned = stopped.learn(traces, limits);
    check(!stopped.census().complete && (learned.result.status == LearnStatus::TimedOut || separates(learned, stopped.pool(), traces)),
          "a search that was stopped says so");
    TraceSet none(problem.signals);
    none.add(true, {{1, 2, 3, 4}});
    check(written(LazyLearner(problem.signals).learn(none)).empty(), "no negative trace, no rule");
}

// Rounds of new traces, as from a model checker: a predicate once used stays what it is.
void testLazyPermanence() {
    int rounds = 0, changed = 0, kept = 0;
    bool same = true, apart = true, right = true;
    std::string last;
    for (const auto& problem : {sumOfFour(), stableUntilReady(), sumAtMostSum(), fixedBits(8, {0x64}, {0x24}), blocked()}) {
        LazyLearner learner(problem.signals);
        TraceSet traces(problem.signals);
        std::vector<std::pair<ClassId, std::string>> before;
        std::string rule;
        for (int round = 0; round < 10; ++round, ++rounds) {
            const auto more = problem.traces(static_cast<std::uint64_t>(round) + 40, 4);
            for (const auto& trace : more.traces()) traces.add(trace.positive, more.steps(trace));
            const auto learned = learner.learn(traces);
            right = right && separates(learned, learner.pool(), traces);
            const auto& predicates = learner.pool().predicates();
            for (std::size_t p = 0; p < before.size(); ++p)
                same = same && predicates[p].text == before[p].second &&
                       learner.pool().graph().find(predicates[p].id) == learner.pool().graph().find(before[p].first);
            before.clear();
            std::set<ClassId> classes;
            for (const auto& predicate : predicates) {
                before.emplace_back(predicate.id, predicate.text);
                apart = apart && classes.insert(learner.pool().graph().find(predicate.id)).second;
            }
            changed += round > 0 && written(learned) != rule;
            rule = written(learned);
        }
        kept += static_cast<int>(before.size());
        last += (last.empty() ? "" : " | ") + rule;
    }
    check(same && apart && right && changed > 0,
          std::to_string(rounds) + " rounds of traces, in " + std::to_string(changed) + " another rule, " +
              std::to_string(kept) + " predicates in the end and none lost: " + last);
}

// Every operator in the grammar, and a limit that stops it.
void testGrammar() {
    PoolOptions options;
    options.words = {{AddWide, {1}}, {BitAnd, {3}}, {BitOr, {}}, {BitXor, {}}, {Add, {1}}, {BitNot, {}}, {Slice, {}}};
    options.wordSize = 3;
    options.relationSize = 5;
    options.bitsInWords = true;
    const Signals signals{{"a", 4}, {"b", 4}, {"p"}, {"q"}};
    const SvaPredicatePool pool(signals, options);
    Random random(6);
    const auto wrong = disagreements(pool.graph(), valuesOf(signals, randomTrace(signals, 2048, random)), 32);
    std::set<int> ops;
    pool.graph().forEachNode([&](const Node& node, ClassId) { ops.insert(node.op); });
    check(wrong.empty() && ops.size() == kOpCount,
          "a grammar of all operators, " + std::to_string(pool.graph().nodeCount()) + " nodes");
    options.limits.nodes = 500;
    const SvaPredicatePool stopped(signals, options);
    check(!stopped.census().complete && !stopped.predicates().empty() &&
              disagreements(stopped.graph(), valuesOf(signals, randomTrace(signals, 2048, random)), 32).empty(),
          "a pool that was stopped says so");
}

// --- the printed text ----------------------------------------------------------------------

// EBMC computes each expression on a fixed trace; the values must be ours, those
// of `$past` in the first cycle too.
void testPrintingWithEbmc() {
    constexpr int kTerms = 300;
    constexpr std::size_t kLength = 6;
    Random random(4);
    const Signals signals{{"a", 8}, {"b", 8}, {"s", 4, true}, {"w", 70}, {"p"}, {"q"},
                          {"a ^ b", 8}, {"$signed(s) >>> 1", 4, true}, {"p | q"}};
    Trace trace = randomTrace(signals, kLength, random);
    for (auto& step : trace) {  // w has two limbs
        step[7] = step[0] ^ step[1];
        step[8] = step[2] >> 1 | (step[2] & 8);
        step[9] = step[5] | step[6];
    }
    const auto values = valuesOf(signals, trace);
    const auto number = [](int width, const Planes& planes, std::size_t step) {
        std::string digits;
        for (int bit = width; bit-- > 0;) {
            const auto i = static_cast<std::size_t>(bit);
            digits += i < planes.size() && (planes[i][0] >> step & 1) != 0 ? '1' : '0';
        }
        return std::to_string(width) + "'b" + digits;
    };
    std::ostringstream design;
    design << "module top(input clk);\n  reg [3:0] t = 0;\n  always @(posedge clk) t <= t + 1;\n";
    const auto wave = [&](int width, const Planes& planes, bool wrong) {
        std::string text;
        for (std::size_t step = 0; step < kLength; ++step) {
            auto shown = number(width, planes, step);
            if (wrong && step == 3) shown.back() = shown.back() == '1' ? '0' : '1';
            text += "t == " + std::to_string(step) + " ? " + shown + " : ";
        }
        return text + std::to_string(width) + "'d0;\n";
    };
    for (std::size_t s = 0; s < 6; ++s) {  // no range for a bit: EBMC takes one with a range for a word
        const auto& [name, width, isSigned, isHistory] = signals[s];
        design << "  wire " << (isSigned ? "signed " : "")
               << (width == 1 ? "" : "[" + std::to_string(width - 1) + ":0] ") << name << " = "
               << wave(width, values.at(static_cast<int>(s)), false);
    }
    // The last one is given a wrong value, which EBMC must notice.
    std::vector<std::string> texts;
    for (int i = 0; i <= kTerms; ++i) {
        auto term = randomTerm(signals, 1 + i % 4, true, random);
        if (i == 0) {  // an 8-bit ~p, as the rules make from ~(a & p)
            auto inverted = std::make_shared<Term>(*unary(BitNot, var(4, 1)));
            inverted->data = {8};
            term = binary(BitAnd, inverted, constant(6));
        }
        if (lookBack(*term) > 1 || term->op == Const) {
            --i;
            continue;
        }
        const int width = writtenWidth(*term);
        texts.push_back(toSva(*term, signals));
        design << "  wire [" << width - 1 << ":0] e" << i << " = "
               << wave(width, valueOf(*term, values, 1), i == kTerms) << "  p" << i
               << ": assert property (@(posedge clk) t >= " << kLength << " || {" << texts.back()
               << "} == e" << i << ");\n";
    }
    design << "endmodule\n";
    const auto path = fs::temp_directory_path() / ("smart-egraph-" + std::to_string(static_cast<long>(::getpid())) + ".sv");
    std::ofstream(path) << design.str();
    FILE* pipe = popen(("timeout 60 '" + smart::helper::ebmcExecutable() + "' --top top --bound " +
                        std::to_string(kLength - 1) + " '" + path.string() + "' 2>&1").c_str(), "r");
    std::string line, wrong, output;
    int proved = 0;
    bool noticed = false;
    for (int c; pipe != nullptr && (c = std::fgetc(pipe)) != EOF;) {
        if (c != '\n') {
            line += static_cast<char>(c);
            continue;
        }
        int property = 0;
        output += line + "\n";
        if (std::sscanf(line.c_str(), "[top.p%d]", &property) == 1) {
            const bool holds = line.find(": PROVED") != std::string::npos;
            if (property == kTerms) noticed = !holds;
            else if (holds) ++proved;
            else wrong += "\n     " + texts.at(static_cast<std::size_t>(property));
        }
        line.clear();
    }
    if (pipe != nullptr) pclose(pipe);
    const bool right = proved == kTerms && noticed;
    check(right, "EBMC computes " + std::to_string(proved) + " of " + std::to_string(kTerms) +
                     " printed expressions as we do, and notices a wrong value" + wrong);
    if (right) fs::remove(path);
    else std::cout << output.substr(0, 2000) << "(kept " << path.string() << ")\n";
}

}  // namespace

// Usage: test_egraph [test name...]; without a name, all of them.
int main(int argc, char** argv) {
    const std::set<std::string> chosen(argv + 1, argv + argc);
    const std::vector<std::pair<std::string, std::function<void()>>> tests = {
        {"engine", testEngine},
        {"meaning", testMeaning},
        {"past", testPast},
        {"rules", testRules},
        {"random_terms", testRandomTerms},
        {"canonical_forms", testCanonicalForms},
        {"compression", testCompression},
        {"grammar", testGrammar},
        {"permanence", testPermanence},
        {"synthesis", testSynthesis},
        {"insert", testInsert},
        {"lazy", testLazy},
        {"lazy_any_traces", testLazyOnAnyTraces},
        {"lazy_permanence", testLazyPermanence},
        {"ebmc", testPrintingWithEbmc},
    };
    std::size_t ran = 0;
    for (const auto& [name, test] : tests) {
        if (!chosen.empty() && chosen.count(name) == 0) continue;
        test();
        ++ran;
    }
    check(ran > 0 && (chosen.empty() || ran == chosen.size()), "every test asked for exists");
    std::cout << (failures == 0 ? "all e-graph tests passed" : std::to_string(failures) + " e-graph test(s) failed") << "\n";
    return failures == 0 ? 0 : 1;
}
