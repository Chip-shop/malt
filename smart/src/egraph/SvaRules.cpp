#include "SvaRules.h"

#include <algorithm>

namespace smart {
namespace egraph {
namespace {

// Short names, so that the rules below read as what they say.
Pattern variable(int index) {
    Pattern pattern;
    pattern.variable = index;
    return pattern;
}
Pattern number(std::uint64_t value) {
    Pattern pattern;
    pattern.op = Const;
    pattern.data = natural(value);
    return pattern;
}
Pattern op(Op op, std::vector<Pattern> children) {
    Pattern pattern;
    pattern.op = op;
    pattern.children = std::move(children);
    // At most one operator with a width, or two with the same one, in a rule.
    if (op == Add || op == BitNot || op == Slice) pattern.boundData = 0;
    return pattern;
}
Pattern operator!(Pattern a) { return op(Not, {std::move(a)}); }
Pattern operator~(Pattern a) { return op(BitNot, {std::move(a)}); }
Pattern operator&&(Pattern a, Pattern b) { return op(And, {std::move(a), std::move(b)}); }
Pattern operator||(Pattern a, Pattern b) { return op(Or, {std::move(a), std::move(b)}); }
Pattern operator&(Pattern a, Pattern b) { return op(BitAnd, {std::move(a), std::move(b)}); }
Pattern operator|(Pattern a, Pattern b) { return op(BitOr, {std::move(a), std::move(b)}); }
Pattern operator^(Pattern a, Pattern b) { return op(BitXor, {std::move(a), std::move(b)}); }
Pattern operator+(Pattern a, Pattern b) { return op(AddWide, {std::move(a), std::move(b)}); }
Pattern operator==(Pattern a, Pattern b) { return op(Equal, {std::move(a), std::move(b)}); }
Pattern operator!=(Pattern a, Pattern b) { return op(Differ, {std::move(a), std::move(b)}); }
Pattern operator<=(Pattern a, Pattern b) { return op(AtMost, {std::move(a), std::move(b)}); }
Pattern operator<(Pattern a, Pattern b) { return op(Less, {std::move(a), std::move(b)}); }

ClassId build(EGraph& graph, const Pattern& pattern, const Match& match) {
    if (pattern.variable >= 0) return match.classes[pattern.variable];
    Node node;
    node.op = pattern.op;
    node.data = pattern.boundData < 0 ? pattern.data : match.data[pattern.boundData];
    for (const auto& child : pattern.children) node.children[node.arity++] = build(graph, child, match);
    return graph.add(std::move(node));
}

using Guard = std::function<bool(const EGraph&, const Match&)>;
using Right = std::function<std::optional<ClassId>(EGraph&, const Match&)>;

Rule rule(const char* name, Pattern left, Pattern right, Guard guard = nullptr) {
    return {name, std::move(left), [right = std::move(right), guard = std::move(guard)](
                                       EGraph& graph, const Match& match) -> std::optional<ClassId> {
        if (guard && !guard(graph, match)) return std::nullopt;
        return build(graph, right, match);
    }};
}

ClassId add(EGraph& graph, int op, Data data, std::vector<ClassId> children) {
    Node node;
    node.op = op;
    node.data = std::move(data);
    for (const ClassId child : children) node.children[node.arity++] = child;
    return graph.add(std::move(node));
}
ClassId add(EGraph& graph, const Natural& value) { return add(graph, Const, value, {}); }

bool less(const Natural& a, const Natural& b) { return !fold(Less, {}, a, b).empty(); }
Natural plus(const Natural& a, const Natural& b) { return fold(AddWide, {}, a, b); }
Natural minus(const Natural& a, const Natural& b) {  // for b <= a
    const Data width{static_cast<std::uint64_t>(bitLength(a))};
    return fold(Add, width, fold(Add, width, a, fold(BitNot, width, b, {})), natural(1));
}
Natural shifted(const Natural& value, int left) {
    Natural result((static_cast<std::size_t>(bitLength(value) + left) + 63) / 64);
    for (int bit = 0; bit < bitLength(value); ++bit)
        result[(bit + left) / 64] |= (value[bit / 64] >> (bit % 64) & 1) << ((bit + left) % 64);
    while (!result.empty() && result.back() == 0) result.pop_back();
    return result;
}

// Every given variable is a truth value.
Guard bits(std::vector<int> variables) {
    return [variables = std::move(variables)](const EGraph& graph, const Match& match) {
        return std::all_of(variables.begin(), variables.end(),
                           [&](int v) { return graph.fact(match.classes[v]) <= 1; });
    };
}
// Every given variable fits the width the rule's operators have.
Guard fits(std::vector<int> variables) {
    return [variables = std::move(variables)](const EGraph& graph, const Match& match) {
        return std::all_of(variables.begin(), variables.end(), [&](int v) {
            return static_cast<std::uint64_t>(graph.fact(match.classes[v])) <= match.data[0][0];
        });
    };
}
// The variables from `first` on are constants, handed to `right` as such.
template <int first, int last, typename F>
Right constants(F right) {
    return [right](EGraph& graph, const Match& match) -> std::optional<ClassId> {
        std::vector<Natural> values;
        for (int v = first; v <= last; ++v) {
            const Data* value = graph.literal(match.classes[v]);
            if (value == nullptr) return std::nullopt;
            values.push_back(*value);
        }
        return right(graph, match, values);
    };
}

std::vector<Rule> makeRules() {
    const Pattern a = variable(0), b = variable(1), c = variable(2);
    const Pattern zero = number(0), one = number(1);
    using Values = std::vector<Natural>;
    using Result = std::optional<ClassId>;

    std::vector<Rule> rules = {
        // Truth values
        rule("and-comm", a && b, b && a),
        rule("or-comm", a || b, b || a),
        rule("and-assoc", (a && b) && c, a && (b && c)),
        rule("or-assoc", (a || b) || c, a || (b || c)),
        rule("and-same", a && a, a),
        rule("or-same", a || a, a),
        rule("and-true", a && one, a),
        rule("or-false", a || zero, a),
        rule("and-false", a && zero, zero),
        rule("or-true", a || one, one),
        rule("and-not", a && !a, zero),
        rule("or-not", a || !a, one),
        rule("and-absorb", a && (a || b), a),
        rule("or-absorb", a || (a && b), a),
        rule("not-and", !(a && b), !a || !b),
        rule("not-or", !(a || b), !a && !b),
        rule("or-of-not", !a || !b, !(a && b)),
        rule("and-of-not", !a && !b, !(a || b)),
        // If r == !a then a == !r; with it, !!a == a.
        {"not-not", !a, [](EGraph& graph, const Match& match) -> Result {
             graph.merge(match.classes[0], add(graph, Not, {}, {match.root}));
             return std::nullopt;
         }},

        // What is known of one side: x && !$stable(x) is x && !$past(x)
        rule("and-eq", a && (a == b), a && b, bits({1})),
        rule("and-ne", a && (a != b), a && !b, bits({1})),
        rule("and-not-eq", !a && (a == b), !a && !b, bits({1})),
        rule("and-not-ne", !a && (a != b), !a && b, bits({1})),

        // Equality and order
        rule("eq-comm", a == b, b == a),
        rule("ne-comm", a != b, b != a),
        rule("eq-not-ne", a == b, !(a != b)),
        rule("ne-not-eq", a != b, !(a == b)),
        rule("lt-not-le", a < b, !(b <= a)),
        rule("le-not-lt", a <= b, !(b < a)),
        rule("eq-same", a == a, one),
        rule("lt-same", a < a, zero),
        rule("le-same", a <= a, one),
        rule("le-zero", a <= zero, a == zero),
        {"lt-const", a < b, constants<1, 1>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (k[0].empty()) return add(graph, natural(0));
             return add(graph, AtMost, {}, {match.classes[0], add(graph, minus(k[0], natural(1)))});
         })},
        {"le-const", a <= b, constants<1, 1>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (!less(k[0], ones(graph.fact(match.classes[0])))) return add(graph, natural(1));
             return add(graph, Less, {}, {match.classes[0], add(graph, plus(k[0], natural(1)))});
         })},
        {"ge-greatest", b <= a, constants<1, 1>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (k[0] != ones(graph.fact(match.classes[0]))) return std::nullopt;
             return add(graph, Equal, {}, {match.classes[0], match.classes[1]});
         })},
        {"eq-too-great", a == b, constants<1, 1>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (!less(ones(graph.fact(match.classes[0])), k[0])) return std::nullopt;
             return add(graph, natural(0));
         })},

        // Sums that do not wrap
        rule("sum-comm", a + b, b + a),
        rule("sum-assoc", (a + b) + c, a + (b + c)),
        rule("sum-zero", a + zero, a),
        rule("sum-cancel-eq", (a + b) == (a + c), b == c),
        rule("sum-cancel-le", (a + b) <= (a + c), b <= c),
        rule("sum-cancel-lt", (a + b) < (a + c), b < c),
        rule("sum-at-least", a <= (a + b), one),
        rule("sum-at-most", (a + b) <= a, b == zero),
        rule("sum-eq-part", (a + b) == a, b == zero),
        rule("sum-successor", (a + one) <= b, a < b),
        {"sum-eq-const", (a + b) == c, constants<1, 2>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (less(k[1], k[0])) return add(graph, natural(0));
             return add(graph, Equal, {}, {match.classes[0], add(graph, minus(k[1], k[0]))});
         })},
        {"sum-le-const", (a + b) <= c, constants<1, 2>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (less(k[1], k[0])) return add(graph, natural(0));
             return add(graph, AtMost, {}, {match.classes[0], add(graph, minus(k[1], k[0]))});
         })},

        // Sums that may wrap, all in one width
        rule("add-comm", op(Add, {a, b}), op(Add, {b, a})),
        rule("add-assoc", op(Add, {op(Add, {a, b}), c}), op(Add, {a, op(Add, {b, c})})),
        rule("add-zero", op(Add, {a, zero}), a, fits({0})),
        rule("add-no-wrap", op(Add, {a, b}), a + b, [](const EGraph& graph, const Match& match) {
            const int wide = width(AddWide, {}, graph.fact(match.classes[0]), graph.fact(match.classes[1]));
            return static_cast<std::uint64_t>(wide) <= match.data[0][0];
        }),

        // Bitwise
        rule("bitand-comm", a & b, b & a),
        rule("bitor-comm", a | b, b | a),
        rule("bitxor-comm", a ^ b, b ^ a),
        rule("bitand-assoc", (a & b) & c, a & (b & c)),
        rule("bitor-assoc", (a | b) | c, a | (b | c)),
        rule("bitxor-assoc", (a ^ b) ^ c, a ^ (b ^ c)),
        rule("bitand-same", a & a, a),
        rule("bitor-same", a | a, a),
        rule("bitxor-same", a ^ a, zero),
        rule("bitand-zero", a & zero, zero),
        rule("bitor-zero", a | zero, a),
        rule("bitxor-zero", a ^ zero, a),
        rule("bitand-absorb", a & (a | b), a),
        rule("bitor-absorb", a | (a & b), a),
        rule("bitand-not", a & ~a, zero),
        {"bitor-not", a | ~a, [](EGraph& graph, const Match& match) -> Result {
             if (!fits({0})(graph, match)) return std::nullopt;
             return add(graph, ones(static_cast<int>(match.data[0][0])));
         }},
        rule("bitnot-bitnot", ~~a, a, fits({0})),
        rule("bitnot-and", ~(a & b), ~a | ~b),
        rule("bitnot-or", ~(a | b), ~a & ~b),
        rule("bitor-of-not", ~a | ~b, ~(a & b)),
        rule("bitand-of-not", ~a & ~b, ~(a | b)),
        rule("bitnot-eq", ~a == ~b, a == b, fits({0, 1})),
        rule("bitand-at-most", (a & b) <= a, one),
        rule("bitor-at-least", a <= (a | b), one),
        rule("le-bitand", a <= (a & b), a == (a & b)),
        rule("bitor-le", (a | b) <= a, a == (a | b)),
        {"eq-low-bits", a == (a & b), constants<1, 1>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (k[0] != ones(bitLength(k[0]))) return std::nullopt;
             return add(graph, AtMost, {}, {match.classes[0], match.classes[1]});
         })},
        rule("bitnot-eq-self", a == ~a, zero),
        rule("bitxor-eq-zero", (a ^ b) == zero, a == b),
        {"bitand-all", a & b, constants<1, 1>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             const Natural all = ones(graph.fact(match.classes[0]));
             if (fold(BitAnd, {}, k[0], all) != all) return std::nullopt;
             return match.classes[0];
         })},
        {"bitand-eq-const", (a & b) == c, constants<1, 2>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             if (fold(BitAnd, {}, k[0], k[1]) != k[1]) return add(graph, natural(0));
             const bool oneBit = !k[0].empty() && k[0] == shifted(natural(1), bitLength(k[0]) - 1);
             if (!oneBit || k[1].empty()) return std::nullopt;
             const ClassId masked = add(graph, BitAnd, {}, {match.classes[0], match.classes[1]});
             return add(graph, Differ, {}, {masked, add(graph, natural(0))});
         })},

        // A word of one bit is a truth value
        rule("bit-and", a & b, a && b, bits({0, 1})),
        rule("bit-or", a | b, a || b, bits({0, 1})),
        rule("bit-xor", a ^ b, a != b, bits({0, 1})),
        rule("bit-not", ~a, !a, [](const EGraph& graph, const Match& match) {
            return graph.fact(match.classes[0]) <= 1 && match.data[0][0] == 1;
        }),
        rule("bit-is-one", a == one, a, bits({0})),
        rule("bit-is-zero", a == zero, !a, bits({0})),
        rule("bit-not-eq", (!a) == b, a != b, bits({1})),
        rule("bit-lt", a < b, !a && b, bits({0, 1})),
        rule("bit-le", a <= b, !a || b, bits({0, 1})),

        // Slices
        {"slice", op(Slice, {a}), [](EGraph& graph, const Match& match) -> Result {
             const auto hi = match.data[0][0], lo = match.data[0][1];
             const auto width = static_cast<std::uint64_t>(graph.fact(match.classes[0]));
             if (lo >= width) return add(graph, natural(0));
             if (lo == 0)
                 return add(graph, BitAnd, {}, {match.classes[0], add(graph, ones(static_cast<int>(hi) + 1))});
             if (hi < width) return std::nullopt;
             return add(graph, Slice, {width - 1, lo}, {match.classes[0]});
         }},
        {"slice-eq-const", op(Slice, {a}) == b, constants<1, 1>([](EGraph& graph, const Match& match, const Values& k) -> Result {
             const int hi = static_cast<int>(match.data[0][0]), lo = static_cast<int>(match.data[0][1]);
             if (bitLength(k[0]) > hi - lo + 1) return add(graph, natural(0));
             const ClassId mask = add(graph, shifted(ones(hi - lo + 1), lo));
             return add(graph, Equal, {}, {add(graph, BitAnd, {}, {match.classes[0], mask}),
                                           add(graph, shifted(k[0], lo))});
         })},

        rule("slice-at-most", op(Slice, {a}) <= a, one),
        rule("le-slice", a <= op(Slice, {a}), a == op(Slice, {a})),
        rule("eq-slice", a == op(Slice, {a}), a == zero,
             [](const EGraph&, const Match& match) { return match.data[0][1] > 0; }),

        // The previous cycle
        rule("stable-is-eq", op(Stable, {a}), a == op(Prev, {a})),
        rule("eq-is-stable", a == op(Prev, {a}), op(Stable, {a})),
        {"stable-const", op(Stable, {a}), constants<0, 0>([](EGraph& graph, const Match&, const Values&) -> Result {
             return add(graph, natural(1));
         })},
        {"prev-const", op(Prev, {a}), constants<0, 0>([](EGraph&, const Match& match, const Values&) -> Result {
             return match.classes[0];
         })},
    };

    for (int o = Slice; o <= BitNot; ++o) {
        const auto each = static_cast<Op>(o);
        const std::string text = name(o);
        const bool two = arity(o) == 2;
        const auto over = [&](Pattern x, Pattern y) {
            return two ? op(each, {std::move(x), std::move(y)}) : op(each, {std::move(x)});
        };
        const Pattern outside = op(Prev, {over(a, b)}), inside = over(op(Prev, {a}), op(Prev, {b}));
        rules.push_back(rule(("prev " + text).c_str(), outside, inside));
        rules.push_back(rule((text + " of prev").c_str(), inside, outside));
        const auto folded = [o, two](EGraph& graph, const Match& match, const Values& k) -> Result {
            return add(graph, fold(o, match.data[0], k[0], two ? k[1] : Natural{}));
        };
        rules.push_back({"fold " + text, over(a, b),
                         two ? constants<0, 1>(folded) : constants<0, 0>(folded)});
    }
    return rules;
}

}  // namespace

EGraph svaEGraph() {
    return EGraph([](const EGraph& graph, const Node& node) {
        const auto child = [&](int i) { return i < node.arity ? graph.fact(node.children[i]) : 0; };
        return width(node.op, node.data, child(0), child(1));
    }, Const);
}

const std::vector<Rule>& svaRules() {
    static const std::vector<Rule> rules = makeRules();
    return rules;
}

std::uint64_t svaCost(const Node& node) {
    switch (node.op) {
        case Slice: return 5;  // written as (e >> lo) & mask
        case Stable:
        case Prev: return 1000;
        default: return 1;
    }
}

}  // namespace egraph
}  // namespace smart
