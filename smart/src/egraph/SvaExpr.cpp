#include "SvaExpr.h"

#include "AutomatonToSva.h"

#include <algorithm>
#include <stdexcept>

namespace smart {
namespace egraph {
namespace {

constexpr struct {
    const char* name;
    int arity;
} kOps[kOpCount] = {{"var", 0}, {"stable", 1}, {"prev", 1},  {"slice", 1}, {"==", 2}, {"!=", 2},
                    {"<=", 2},  {"<", 2},      {"!", 1},     {"&&", 2},    {"||", 2}, {"&", 2},
                    {"|", 2},   {"^", 2},      {"+wide", 2}, {"+", 2},     {"~", 1},  {"const", 0}};

void require(bool condition, const char* what) {
    if (!condition) throw std::invalid_argument(what);
}

TermPtr make(int op, Data data, std::vector<TermPtr> children) {
    auto term = std::make_shared<Term>();
    term->op = op;
    term->data = std::move(data);
    term->children = std::move(children);
    return term;
}

bool isComparison(int op) { return op >= Equal && op <= Less; }

// a + (b + c) as a, b, c, with constants at the end.
std::vector<const Term*> operands(const Term& term) {
    std::vector<const Term*> todo{&term}, result;
    while (!todo.empty()) {
        const Term& next = *todo.back();
        todo.pop_back();
        if (next.op != term.op || next.data != term.data) {
            result.push_back(&next);
            continue;
        }
        for (auto child = next.children.rbegin(); child != next.children.rend(); ++child)
            todo.push_back(child->get());
    }
    std::stable_partition(result.begin(), result.end(),
                          [](const Term* t) { return t->op != Const; });
    return result;
}

class Writer {
public:
    explicit Writer(const std::vector<automaton::InterfaceSignal>& signals) : signals_(signals) {}

    enum Binding { Primary, Unary, Sum, Loose };
    struct Text {
        std::string text;
        int width;  // the bits it has by itself, not more than those of the context
        Binding binding = Primary;

        std::string operand(Binding loosest = Unary) const {
            return binding > loosest ? "(" + text + ")" : text;
        }
    };

    // What gives the term's value where SystemVerilog computes in `context` bits,
    // which are at least writtenWidth(). With `full`, it has that width by itself,
    // so that it can also set the context.
    Text write(const Term& term, int context, bool full) const {
        if (term.op == Const) return {automaton::numberText(context, padded(term.data)), context};
        const int own = writtenWidth(term);
        if (full && own < context)
            return {"{" + std::to_string(context - own) + "'d0, " + write(term, own, true).text + "}",
                    context};
        if (term.op == Var) return {automaton::operandText(signals_.at(term.data[0])), own};

        const Term& first = *term.children.front();
        const auto call = [&](const char* function) {
            return function + ("(" + write(first, writtenWidth(first), true).text) + ")";
        };
        if (term.op == Stable) return {call("$stable"), 1};
        if (term.op == Prev) return {call("$past"), own};
        if (term.op == Not)
            return {"!" + write(first, writtenWidth(first), true).operand(Primary), 1, Unary};
        if (term.op == Slice) {  // not [hi:lo], which counts from the declared range
            std::string text = write(first, context, false).operand();
            if (term.data[1] != 0) text = "(" + text + " >> " + std::to_string(term.data[1]) + ")";
            return masked(text, static_cast<int>(term.data[0] - term.data[1] + 1), context);
        }
        if (isComparison(term.op)) return comparison(term);
        if (term.op == And || term.op == Or) {
            std::string text;
            for (const Term* operand : operands(term))
                text += (text.empty() ? "" : term.op == And ? " && " : " || ") +
                        write(*operand, writtenWidth(*operand), true).operand();
            return {text, 1, Loose};
        }
        // More bits around it than it has would change what these two give.
        if ((term.op == Add || term.op == BitNot) && static_cast<int>(term.data[0]) < context) {
            const int bits = static_cast<int>(term.data[0]);
            if (own == bits) return {"{" + write(term, own, true).text + "}", own};
            return masked("(" + plain(term, context, false).text + ")", bits, context);
        }
        return plain(term, context, full);
    }

private:
    static Natural padded(Natural value) {
        if (value.empty()) value.push_back(0);
        return value;
    }
    static Text masked(const std::string& text, int bits, int context) {
        return {text + " & " + automaton::numberText(context, ones(std::min(bits, context))), context, Loose};
    }

    Text comparison(const Term& term) const {
        const Term *a = term.children[0].get(), *b = term.children[1].get();
        const bool swap = a->op == Const && b->op != Const;
        if (swap) std::swap(a, b);
        const int context = std::max(writtenWidth(*a), writtenWidth(*b));
        if (context == 1 && (term.op == AtMost || term.op == Less)) {
            // Reads better, and EBMC 6.3 gets < and <= of single bits wrong.
            const Text low = write(*term.children[0], 1, true), high = write(*term.children[1], 1, true);
            return {"!" + low.operand(Primary) + (term.op == AtMost ? " || " : " && ") + high.operand(), 1, Loose};
        }
        Text left = write(*a, context, false);
        const Text right = write(*b, context, false);
        if (std::max(left.width, right.width) < context) left = write(*a, context, true);
        const char* sign = term.op == Equal ? " == " : term.op == Differ ? " != "
                         : term.op == AtMost ? (swap ? " >= " : " <= ") : (swap ? " > " : " < ");
        return {left.operand(Sum) + sign + right.operand(Sum), 1, Loose};
    }

    // Words joined by one operator, or `~`, computed in the width of the context.
    Text plain(const Term& term, int context, bool full) const {
        if (term.op == BitNot) {
            // EBMC 6.3 takes `~` of a single bit for `!`, whatever the context, so a
            // bit is extended before.
            const Term& bits = *term.children.front();
            const Text inner = write(bits, context, full || writtenWidth(bits) == 1);
            return {"~" + inner.operand(Primary), inner.width, Unary};
        }
        const auto parts = operands(term);
        std::vector<Text> texts;
        int width = 0;
        for (const Term* part : parts) {
            texts.push_back(write(*part, context, false));
            width = std::max(width, texts.back().width);
        }
        if (full && width < context) {
            texts.front() = write(*parts.front(), context, true);
            width = context;
        }
        const char* sign = term.op == BitAnd ? " & " : term.op == BitOr ? " | "
                         : term.op == BitXor ? " ^ " : " + ";
        std::string text;
        for (const auto& part : texts) text += (text.empty() ? "" : sign) + part.operand();
        return {text, width, term.op == AddWide || term.op == Add ? Sum : Loose};
    }

    const std::vector<automaton::InterfaceSignal>& signals_;
};

const Plane* at(const Planes& planes, std::size_t bit) {
    return bit < planes.size() ? &planes[bit] : nullptr;
}

}  // namespace

const char* name(int op) { return kOps[op].name; }
int arity(int op) { return kOps[op].arity; }

Natural natural(std::uint64_t value) { return value == 0 ? Natural{} : Natural{value}; }

int bitLength(const Natural& value) {
    if (value.empty()) return 0;
    int bits = static_cast<int>(value.size() - 1) * 64;
    for (std::uint64_t high = value.back(); high != 0; high >>= 1) ++bits;
    return bits;
}

Natural ones(int count) {
    Natural value(static_cast<std::size_t>(count / 64), ~std::uint64_t{0});
    if (count % 64 != 0) value.push_back((std::uint64_t{1} << (count % 64)) - 1);
    return value;
}

TermPtr var(int id, int width, bool isSigned) {
    require(id >= 0 && width > 0, "a signal needs an index and a width");
    return make(Var, {static_cast<std::uint64_t>(id), static_cast<std::uint64_t>(width), isSigned}, {});
}

TermPtr constant(int width, Data limbs) {
    while (!limbs.empty() && limbs.back() == 0) limbs.pop_back();
    require(bitLength(limbs) <= width, "a constant does not fit its width");
    return make(Const, std::move(limbs), {});
}

TermPtr constant(std::uint64_t value) { return constant(64, {value}); }

TermPtr slice(TermPtr e, int hi, int lo) {
    require(0 <= lo && lo <= hi && hi < writtenWidth(*e), "a slice does not fit its word");
    return make(Slice, {static_cast<std::uint64_t>(hi), static_cast<std::uint64_t>(lo)}, {std::move(e)});
}

TermPtr unary(Op op, TermPtr e) {
    require(arity(op) == 1 && op != Slice, "not a unary operator");
    require(op != Not || width(*e) <= 1, "`!` of a word");
    require((op != Prev && op != Stable) || lookBack(*e) == 0, "a look back over two cycles");
    Data data;
    if (op == BitNot) data.push_back(static_cast<std::uint64_t>(writtenWidth(*e)));
    return make(op, std::move(data), {std::move(e)});
}

TermPtr binary(Op op, TermPtr a, TermPtr b) {
    require(arity(op) == 2, "not a binary operator");
    require((op != And && op != Or) || std::max(width(*a), width(*b)) <= 1, "`&&` or `||` of a word");
    Data data;
    if (op == Add)
        data.push_back(static_cast<std::uint64_t>(std::max(writtenWidth(*a), writtenWidth(*b))));
    return make(op, std::move(data), {std::move(a), std::move(b)});
}

int width(int op, const Data& data, int a, int b) {
    switch (op) {
        case Const: return bitLength(data);
        case Var: return static_cast<int>(data[1]);
        case Prev: return a;
        case Slice: return std::max(0, std::min(a, static_cast<int>(data[0]) + 1) - static_cast<int>(data[1]));
        case BitAnd: return std::min(a, b);
        case BitOr:
        case BitXor: return std::max(a, b);
        case AddWide:
        case Add: {
            const int wide = std::min(a, b) == 0 ? std::max(a, b) : std::max(a, b) + 1;
            return op == AddWide ? wide : std::min(wide, static_cast<int>(data[0]));
        }
        case BitNot: return static_cast<int>(data[0]);
        default: return 1;
    }
}

int width(const Term& term) {
    const auto child = [&](std::size_t i) {
        return i < term.children.size() ? width(*term.children[i]) : 0;
    };
    return width(term.op, term.data, child(0), child(1));
}

int writtenWidth(const Term& term) {
    if (term.op == Const) return std::max(1, bitLength(term.data));
    if (term.op == Var) return static_cast<int>(term.data[1]);
    if (term.op == Stable || (term.op >= Equal && term.op <= Or)) return 1;
    int result = term.op == Add || term.op == BitNot ? static_cast<int>(term.data[0]) : 1;
    if (term.op != AddWide) {
        for (const auto& child : term.children) result = std::max(result, writtenWidth(*child));
        return result;
    }
    Natural most;
    for (const Term* part : operands(term)) {
        most = fold(AddWide, {}, most, part->op == Const ? part->data : ones(width(*part)));
        result = std::max(result, writtenWidth(*part));
    }
    return std::max(result, bitLength(most));
}

int lookBack(const Term& term) {
    int most = 0;
    for (const auto& child : term.children) most = std::max(most, lookBack(*child));
    return most + (term.op == Prev || term.op == Stable);
}

Planes constantPlanes(const Natural& value, std::size_t words) {
    Planes planes;
    for (int bit = 0; bit < bitLength(value); ++bit)
        planes.emplace_back(words, value[bit / 64] >> (bit % 64) & 1 ? ~std::uint64_t{0} : 0);
    return planes;
}

Planes signalPlanes(const automaton::TraceSet& traces, int signal) {
    const int width = traces.signals()[signal].width;
    Planes planes(width, Plane((traces.stepCount() + 63) / 64));
    for (int limb = 0; limb < automaton::limbCount(width); ++limb) {
        const auto& column = traces.column(traces.limbOffset(signal) + limb);
        const int bits = std::min(64, width - limb * 64);
        for (std::size_t step = 0; step < column.size(); ++step)
            for (int bit = 0; bit < bits; ++bit)
                planes[limb * 64 + bit][step / 64] |= (column[step] >> bit & 1) << (step % 64);
    }
    return planes;
}

Planes apply(int op, const Data& data, const Planes& a, const Planes& b, std::size_t words, const Plane& first) {
    const std::size_t bits = std::max(a.size(), b.size());
    // Bit i of the result from bit i of the operands, a bit being 64 cycles.
    const auto bitwise = [&](std::size_t count, auto combine) {
        Planes result(count, Plane(words));
        for (std::size_t bit = 0; bit < count; ++bit) {
            const Plane *x = at(a, bit), *y = at(b, bit);
            for (std::size_t w = 0; w < words; ++w)
                result[bit][w] = combine(x ? (*x)[w] : 0, y ? (*y)[w] : 0);
        }
        return result;
    };
    // From the lowest bit up, one word that each bit may change.
    const auto ripple = [&](std::uint64_t start, auto next) {
        Plane state(words, start);
        for (std::size_t bit = 0; bit < bits; ++bit) {
            const Plane *x = at(a, bit), *y = at(b, bit);
            for (std::size_t w = 0; w < words; ++w)
                state[w] = next(state[w], x ? (*x)[w] : 0, y ? (*y)[w] : 0);
        }
        return state;
    };
    const auto isEqual = [](std::uint64_t so, std::uint64_t x, std::uint64_t y) { return so & ~(x ^ y); };
    // A higher bit that differs decides.
    const auto isLess = [](std::uint64_t so, std::uint64_t x, std::uint64_t y) {
        return (~x & y) | (~(x ^ y) & so);
    };
    const auto inverted = [](Plane plane) {
        for (auto& word : plane) word = ~word;
        return plane;
    };
    const auto all = ~std::uint64_t{0};

    switch (op) {
        case Const: return constantPlanes(data, words);
        case Stable: return apply(Equal, {}, a, apply(Prev, {}, a, {}, words, first), words);
        case Prev: {
            Planes result = a;
            for (auto& plane : result)
                for (std::size_t w = words; w-- > 0;)
                    plane[w] = (plane[w] << 1 | (w > 0 ? plane[w - 1] >> 63 : 0)) & (first.empty() ? all : ~first[w]);
            return result;
        }
        case Slice: {
            const std::size_t end = std::min(a.size(), static_cast<std::size_t>(data[0]) + 1);
            const std::size_t begin = std::min(end, static_cast<std::size_t>(data[1]));
            return Planes(a.begin() + static_cast<std::ptrdiff_t>(begin),
                          a.begin() + static_cast<std::ptrdiff_t>(end));
        }
        case Equal: return {ripple(all, isEqual)};
        case Differ: return {inverted(ripple(all, isEqual))};
        case AtMost: return {ripple(all, isLess)};
        case Less: return {ripple(0, isLess)};
        case Not: return bitwise(1, [](std::uint64_t x, std::uint64_t) { return ~x; });
        case And:
        case BitAnd: return bitwise(std::min(a.size(), b.size()), [](auto x, auto y) { return x & y; });
        case Or:
        case BitOr: return bitwise(bits, [](auto x, auto y) { return x | y; });
        case BitXor: return bitwise(bits, [](auto x, auto y) { return x ^ y; });
        case AddWide:
        case Add: {
            Planes result(op == Add ? static_cast<std::size_t>(data[0]) : bits + 1, Plane(words));
            Plane carry(words, 0);
            for (std::size_t bit = 0; bit < result.size(); ++bit) {
                const Plane *p = at(a, bit), *q = at(b, bit);
                for (std::size_t w = 0; w < words; ++w) {
                    const std::uint64_t x = p ? (*p)[w] : 0, y = q ? (*q)[w] : 0;
                    result[bit][w] = x ^ y ^ carry[w];
                    carry[w] = (x & y) | (carry[w] & (x ^ y));
                }
            }
            return result;
        }
        case BitNot:
            return bitwise(static_cast<std::size_t>(data[0]), [](std::uint64_t x, std::uint64_t) { return ~x; });
        default: throw std::invalid_argument("a signal's value is not known here");
    }
}

Evaluator::Evaluator(const automaton::TraceSet& traces)
    : traces_(traces), words_((traces.stepCount() + 63) / 64), first_(words_) {
    for (const auto& trace : traces.traces()) first_[trace.begin / 64] |= std::uint64_t{1} << (trace.begin % 64);
}

const Planes& Evaluator::operator()(const TermPtr& term) {
    const auto known = values_.find(term);
    if (known != values_.end()) return known->second;
    const Planes none;
    const auto child = [&](std::size_t i) -> const Planes& {
        return i < term->children.size() ? (*this)(term->children[i]) : none;
    };
    const Planes &a = child(0), &b = child(1);
    auto value = term->op == Var ? signalPlanes(traces_, static_cast<int>(term->data[0]))
                                 : apply(term->op, term->data, a, b, words_, first_);
    return values_.emplace(term, std::move(value)).first->second;
}

Plane Evaluator::truth(const TermPtr& term) {
    const Planes& value = (*this)(term);
    return value.empty() ? Plane(words_) : value.front();
}

Natural fold(int op, const Data& data, const Natural& a, const Natural& b) {
    const auto planes = apply(op, data, constantPlanes(a, 1), constantPlanes(b, 1), 1);
    Natural value((planes.size() + 63) / 64);
    for (std::size_t bit = 0; bit < planes.size(); ++bit)
        value[bit / 64] |= (planes[bit][0] & 1) << (bit % 64);
    while (!value.empty() && value.back() == 0) value.pop_back();
    return value;
}

std::string toSva(const Term& term, const std::vector<automaton::InterfaceSignal>& signals) {
    return Writer(signals).write(term, writtenWidth(term), true).text;
}

}  // namespace egraph
}  // namespace smart
