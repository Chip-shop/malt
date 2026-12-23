// SvaExpr: word-level SystemVerilog expressions as e-graph terms, what they
// mean, and how they are written.
//
// An expression denotes a natural number, or a truth value as 0 or 1. Its value
// has no width, so 2'd3 and 8'd3 are the same constant and extending a word
// changes nothing. The two operators whose result does depend on a width, `~`
// and the `+` that wraps, have it as data. This is what lets equal expressions
// of different widths be one class; toSva() puts the widths back.
//
// An expression may read the previous cycle too, see lookBack(). In the first
// cycle of a trace, which has none before it, `$past` is 0, whatever it is of.
// That is what EBMC and two-state simulators do; for a four-state signal,
// IEEE 1800-2017, 16.9.3, has x. So `$past` moves over an operator there only if
// that gives 0 for zeros:
//   $past(a & b) == ($past(a) & $past(b))   in every cycle
//   $past(!a) == !$past(a)                  not in the first: 0 and 1
// The e-graph takes both for equal. Equal means equal in every cycle with
// lookBack() others before it, and a user must not ask about earlier ones: a
// predicate that looks back is an InterfaceSignal with isHistory.

#ifndef SMART_EGRAPH_SVAEXPR_H
#define SMART_EGRAPH_SVAEXPR_H

#include "EGraph.h"
#include "TraceSet.h"

#include <string>
#include <unordered_map>
#include <vector>

namespace smart {
namespace egraph {

// Among equally cheap expressions, those with earlier operators are preferred.
enum Op : int {
    Var,       // data: id, width, whether declared signed; read as unsigned anyway
    Stable,    // e has its previous value
    Prev,      // the previous value of e
    Slice,     // e[hi:lo]; data: hi, lo
    Equal,
    Differ,
    AtMost,
    Less,
    Not,       // !e, of a truth value, as are the operands of && and ||
    And,
    Or,
    BitAnd,
    BitOr,
    BitXor,
    AddWide,   // a + b in as many bits as it takes
    Add,       // the low bits of a + b; data: how many
    BitNot,    // the low bits of ~e; data: how many
    Const,     // data: the limbs, low first, the highest one not 0. Last, so that
               // x <= 5 is preferred to 6 > x
    kOpCount
};
const char* name(int op);
int arity(int op);

// A natural number: limbs, low first, the highest one not 0.
using Natural = Data;
Natural natural(std::uint64_t value);
int bitLength(const Natural& value);
Natural ones(int count);  // 2^count - 1

// Builders. They throw std::invalid_argument for what is not an expression:
// a constant or a slice that does not fit, `!`, `&&` or `||` of a word, or a
// look back over more than one cycle.
TermPtr var(int id, int width, bool isSigned = false);
TermPtr constant(int width, Data limbs);
TermPtr constant(std::uint64_t value);
TermPtr slice(TermPtr e, int hi, int lo);
TermPtr unary(Op op, TermPtr e);  // `~` in the written width of e
TermPtr binary(Op op, TermPtr a, TermPtr b);  // `+` in the greater one of both

// A number of bits that any value of the expression fits, as small as is easily
// seen: 2 for addr & 3.
int width(const Term& term);
// The same for a node, from the widths of its children.
int width(int op, const Data& data, int a, int b);
// The width in which SystemVerilog must compute the expression: at least as
// wide as each word in it, and wide enough for a sum not to wrap.
int writtenWidth(const Term& term);
// How many cycles back it looks.
int lookBack(const Term& term);

// Values in many cycles at once: planes[i] has bit i of each, 64 cycles to a
// word. Bits past the last plane are 0.
using Plane = std::vector<std::uint64_t>;
using Planes = std::vector<Plane>;

Planes constantPlanes(const Natural& value, std::size_t words);
// One operator, not Var. The cycle before is the one before in the planes, and
// `$past` is 0 where there is none: in cycle 0, and in those set in `first`.
Planes apply(int op, const Data& data, const Planes& a, const Planes& b, std::size_t words,
             const Plane& first = {});
// A signal of the trace set in every cycle.
Planes signalPlanes(const automaton::TraceSet& traces, int signal);

// Values of terms in every cycle of a trace set. Terms from one extraction share
// their parts, and each is computed once.
class Evaluator {
public:
    explicit Evaluator(const automaton::TraceSet& traces);

    const Planes& operator()(const TermPtr& term);
    Plane truth(const TermPtr& term);  // of a truth value

private:
    const automaton::TraceSet& traces_;
    std::size_t words_;
    Plane first_;  // the cycles that open a trace
    std::unordered_map<TermPtr, Planes> values_;  // references into it stay valid
};

// The constant this gives for constant operands.
Natural fold(int op, const Data& data, const Natural& a, const Natural& b);

// The expression in SystemVerilog, over the signals' own expressions, writtenWidth()
// bits wide by itself. Next to an operator it needs parentheses, or braces if it
// is a word.
std::string toSva(const Term& term, const std::vector<automaton::InterfaceSignal>& signals);

}  // namespace egraph
}  // namespace smart

#endif  // SMART_EGRAPH_SVAEXPR_H
