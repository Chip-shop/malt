// Mus: the MSA/MUS machinery and the assertion minimiser, on libcvc5.
//
// Port of minimal_satisfiable_assignment.py + minimise_assertions.py
// (+ the parts of utils.py they lean on). Behaviour, not code: the algorithms
// below are the same ones, expressed against the cvc5 C++ API.
//
// What it is for: after a round of synthesis, `runtime/SygusResult.sl` holds
// the invariants found so far. getMus() asks which variables those invariants
// still leave UNDERSPECIFIED — that set is the pool the next round's blocks
// are drawn from, which is what makes blockified mode converge instead of
// re-mining the same corner. minimiseAssertions() drops invariants that the
// others already imply, so the pool keeps shrinking.

#ifndef SMART_MUS_MUS_H
#define SMART_MUS_MUS_H

#include <functional>
#include <map>
#include <optional>
#include <set>
#include <string>
#include <vector>

namespace smart {
namespace mus {

// Whether a set of elements, given by increasing index, has some property.
// Monotone: if a set has it, so has every larger one.
using MonotonePredicate = std::function<bool(const std::vector<int>& subset)>;

// A minimal set with the property: without any one of its elements it does not
// have it. Elements are given up in the order of `order`, which lists every
// one of them once, so the last ones are the most likely to stay. `holds` must
// be true of the whole set, and is asked once for each element. It may answer
// false where it cannot tell; the set is then only less small.
std::vector<int> minimalSubset(std::vector<int> order, const MonotonePredicate& holds);

// The counterexample (the path of its trace) a child module still has when only
// the interface signals `freed` may take any value and the surrounding design
// drives all the others, or none.
using CutOracle = std::function<std::optional<std::string>(const std::vector<int>& freed)>;

struct CausalCut {
    std::vector<int> signals;    // minimal: the design prevents the violation by any one
    std::string counterexample;  // with just these free
};

// The signals a counterexample found with all of `order` free is really about.
// The others keep the values the design gives them, so the new counterexample
// has no accidental ones. Signals are given up in the order of `order`. None
// when the oracle does not refute the whole of it.
std::optional<CausalCut> minimalCausalCut(const std::vector<int>& order, const CutOracle& refute);

struct MusResult {
    // Variables from `variablesFile` that the assertions do NOT pin down.
    std::set<std::string> underspecified;
    // A satisfying assignment for the ones they do, as printed by cvc5.
    std::map<std::string, std::string> assignments;
    // How many independent assertion groups were analysed, and whether any of
    // them ran out of time (the result is still usable, just less minimal).
    int groups = 0;
    bool timedOut = false;
};

// `variablesFile`: one variable name per line (runtime/variables.txt).
// `sygusResultFile`: the accumulated `.sl` define-funs (runtime/SygusResult.sl).
MusResult getMus(const std::string& variablesFile,
                 const std::string& sygusResultFile, int timeoutSeconds);

struct MinimiseResult {
    std::vector<std::string> keptDefinitions;  // the define-fun lines kept
    std::size_t before = 0;
    std::size_t after = 0;
};

// Rewrite `outSl` with the subset of `inSl`'s define-funs that implies all of
// them. In-place is allowed (inSl == outSl), which is how the pipeline uses it.
MinimiseResult minimiseAssertions(const std::string& inSl, const std::string& outSl,
                                  int timeoutSeconds);

}  // namespace mus
}  // namespace smart

#endif  // SMART_MUS_MUS_H
