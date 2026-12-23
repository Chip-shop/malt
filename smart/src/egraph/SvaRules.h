// SvaRules: equalities between SvaExpr expressions, as rewrite rules.
//
// Each holds for all values of its variables, in every cycle that has as many
// before it as the two sides look back, and so whatever the traces are. In a
// first cycle, where `$past` is 0, those that move `$past` over ==, <=, ! or ~,
// or take it from a constant, do not. A sum that can wrap keeps its width, or is
// shown not to. The rules are not complete: two expressions in different classes
// may still be equal, but those in one class are.

#ifndef SMART_EGRAPH_SVARULES_H
#define SMART_EGRAPH_SVARULES_H

#include "SvaExpr.h"

#include <vector>

namespace smart {
namespace egraph {

// An e-graph for SvaExpr terms; a class's fact is a width its value fits.
EGraph svaEGraph();
const std::vector<Rule>& svaRules();

// For extraction: the size of the text. Looking back costs more than anything
// else, so an expression does only if all its equals do.
std::uint64_t svaCost(const Node& node);

}  // namespace egraph
}  // namespace smart

#endif  // SMART_EGRAPH_SVARULES_H
