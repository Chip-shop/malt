#include "SatAutomatonLearner.h"

#include <algorithm>
#include <array>
#include <limits>
#include <map>
#include <numeric>
#include <optional>
#include <stdexcept>
#include <tuple>
#include <unordered_map>

// CaDiCaL's C interface. MALT already links libcadical.a for cvc5, whose
// install ships the archive without a header, so the few functions used here
// are declared the way ccadical.h declares them.
extern "C" {
typedef struct CCaDiCaL CCaDiCaL;
CCaDiCaL* ccadical_init(void);
void ccadical_release(CCaDiCaL*);
void ccadical_set_option(CCaDiCaL*, const char* name, int value);
void ccadical_add(CCaDiCaL*, int literal);
void ccadical_assume(CCaDiCaL*, int literal);
int ccadical_solve(CCaDiCaL*);
int ccadical_val(CCaDiCaL*, int literal);
int ccadical_failed(CCaDiCaL*, int literal);
void ccadical_limit(CCaDiCaL*, const char* name, int limit);
void ccadical_set_terminate(CCaDiCaL*, void* state, int (*terminate)(void* state));
}

namespace smart {
namespace automaton {
namespace {

using Clause = std::vector<int>;

constexpr int kAnyCost = std::numeric_limits<int>::max();
// How often the solver may ask whether to stop before a search gives way to
// others, at first. Unlike time, this does not depend on the machine.
constexpr long kPatience = 3000;
struct OutOfPatience {};
constexpr int kProbe = 16000;  // conflicts for a question that may stay open
constexpr int kKinds = static_cast<int>(Atom::Kind::SumAtMostConst) + 1;

class Solver {
public:
    Solver() : solver_(ccadical_init()) {
        // Most variables select a literal for a guard. Trying "no" first gives
        // small models.
        ccadical_set_option(solver_, "phase", 0);
        ccadical_set_option(solver_, "quiet", 1);
    }
    ~Solver() { ccadical_release(solver_); }
    Solver(const Solver&) = delete;
    Solver& operator=(const Solver&) = delete;

    int newVariable() { return ++variables_; }
    void add(const Clause& clause) {
        for (const int literal : clause) ccadical_add(solver_, literal);
        ccadical_add(solver_, 0);
    }
    enum class Answer { No, Yes, GaveUp };
    // Gives up after `conflicts` conflicts, if positive. Throws Timeout when
    // the deadline passes first, and OutOfPatience when `patience`, counted
    // down, is used up.
    Answer solve(const std::vector<int>& assumptions, const Deadline& deadline, int conflicts,
                 long& patience) {
        if (patience <= 0) throw OutOfPatience{};
        if (conflicts > 0) ccadical_limit(solver_, "conflicts", conflicts);
        std::pair<const Deadline&, long&> limits(deadline, patience);
        ccadical_set_terminate(solver_, &limits, [](void* state) {
            const auto& [end, left] = *static_cast<decltype(limits)*>(state);
            return static_cast<int>(--left <= 0 || end.passed());
        });
        for (const int literal : assumptions) ccadical_assume(solver_, literal);
        const int status = ccadical_solve(solver_);
        ccadical_set_terminate(solver_, nullptr, nullptr);
        if (status != 0) return status == 10 ? Answer::Yes : Answer::No;
        deadline.check();
        if (patience <= 0) throw OutOfPatience{};
        return Answer::GaveUp;
    }
    // After a No: whether the proof used this assumption.
    bool failed(int assumption) { return ccadical_failed(solver_, assumption) != 0; }
    bool value(int variable) { return ccadical_val(solver_, variable) > 0; }

private:
    CCaDiCaL* solver_;
    int variables_ = 0;
};

}  // namespace

class SatAutomatonLearner::Tier {
public:
    // `pinned`: see SatAutomatonLearner. `previous`: the last kind of predicate
    // the tier before this one has.
    Tier(const TraceSet& traces, const std::vector<bool>& pinned, const LearnerOptions& options,
         Atom::Kind previous, Atom::Kind last, Effort& effort)
        : traces_(traces), pinned_(pinned), options_(options), previous_(previous),
          predicates_(traces, upTo(options.predicates, last)), effort_(effort) {}

    using Conflict = std::optional<std::pair<std::size_t, std::size_t>>;
    // Take in the traces added since the last call. If a negative trace is now
    // the start of a positive one, as far as this tier's predicates can see
    // whatever bounds are offered, the result names the two, positive first, and
    // solve() must not be called.
    Conflict absorbTraces(const Deadline& deadline);

    // Whether it has predicates that the tier before does not.
    bool addsPredicates() const {
        for (int p = 0; p < predicates_.size(); ++p)
            if (predicates_.atom(p).kind > previous_) return true;
        return false;
    }

    // Whether an automaton with exactly this many states separates the traces,
    // fewer being refuted. If so, and if that costs no more than `most`,
    // `result` has a cheapest one.
    bool solve(int states, int most, const Deadline& deadline, LearnResult& result);

    // Whether it has taken in all traces, and can tell them apart.
    bool isReady() const { return absorbedSteps_ == traces_.stepCount() && !conflict_; }
    const ObsEquivPredicates& predicates() const { return predicates_; }
    std::vector<int> telling(std::size_t most, const Deadline& deadline) const;

    void describe(LearnResult& result) const {
        result.candidates = predicates_.candidates();
        result.predicates = predicates_.size();
        result.letters = static_cast<int>(letters_.size());
        result.boundsDropped = predicates_.boundsDropped();
    }

private:
    class Encoding;

    static PredicateOptions upTo(PredicateOptions options, Atom::Kind last) {
        options.maxKind = std::min(options.maxKind, last);
        return options;
    }
    void project(const Deadline& deadline);  // the traces onto letters and nodes
    void restart();  // forget conclusions drawn from fewer predicates
    bool activateWrong(const SafetyAutomaton& automaton, const Deadline& deadline);

    const TraceSet& traces_;
    const std::vector<bool>& pinned_;
    const LearnerOptions& options_;
    const Atom::Kind previous_;
    ObsEquivPredicates predicates_;

    // A letter is a class of cycles no predicate tells apart, stood for by one
    // of them. The runs over letters form a prefix tree. Letters and nodes are
    // never removed; a trace whose cycles get split just moves to a new path.
    struct Node { int parent, letter; };
    std::vector<std::size_t> letters_;  // a representative cycle each
    std::vector<Node> nodes_;
    std::vector<int> ends_;  // each trace's last node
    std::size_t absorbedSteps_ = 0;
    Conflict conflict_;  // among the absorbed traces
    // The traces given to the solver: those some smallest automaton for the
    // others got wrong.
    std::vector<std::size_t> active_;

    int states_ = 1;  // fewer are refuted
    int minCost_ = 0;  // with states_ states; cheaper is refuted
    bool probing_ = true;  // with states_ states, see solve()
    Effort& effort_;
    std::unique_ptr<Encoding> encoding_;  // for states_
    // A smallest one for all traces of the last call, if that found one.
    std::unique_ptr<SafetyAutomaton> last_;
};

// The SAT problem "is there a separating automaton with this many states?".
//
// Every guard has a fixed number of cubes, and a cube a selection variable for
// each literal. The bounds on one quantity are ordered, x <= 3 implies x <= 7,
// so of those a cube needs one at most: their selection variables form a chain
// from tighter to looser, and the tightest one that holds is the literal. A
// letter then concerns one bound per quantity, not all. `fires` says whether a cube holds on a letter; `next` gives a
// state's successor on a letter; `at` gives the state after each node of the
// prefix tree. All of these are definitions and so stay true whatever is added
// later. What the traces demand is assumed, not asserted: that a positive
// trace's last node is not dead, and that a negative one's is. Only the active
// traces are encoded.
//
// Renaming the states other than 0 gives (states - 1)! copies of an automaton,
// of which a canonical one is asked for: numbered as a breadth-first search
// from state 0 finds the states, taking letters in the order of their slots.
// But a state's number also decides which of two edges wins, and a cheapest
// automaton may depend on that. Which state goes before which is therefore a
// choice of its own, `swapped`, and automaton() numbers the states by it.
class SatAutomatonLearner::Tier::Encoding {
public:
    Encoding(int states, const LearnerOptions& options, Effort& effort)
        : states_(states), options_(options), effort_(effort) {
        cubes_.resize((1 + states + states * states) * options.cubesPerGuard);
        for (auto& cube : cubes_) cube.enabled = solver_.newVariable();
        for (std::size_t c = 0; c < cubes_.size(); ++c) {
            cubes_[c].count = {cubes_[c].enabled};
            // Interchangeable cubes are used in order; diagonal edges never.
            if (c % options.cubesPerGuard != 0)
                solver_.add({-cubes_[c].enabled, cubes_[c - 1].enabled});
        }
        for (int q = 0; q < states; ++q)
            for (const int c : cubesOf(edge(q, q))) solver_.add({-cubes_[c].enabled});
        if (states == 1)  // violations[0] only takes what `always` has no room for
            solver_.add({-cubes_[cubesOf(violation(0)).front()].enabled,
                         cubes_[cubesOf(0).back()].enabled});
        for (auto& off : kindOff_) off = solver_.newVariable();
        if (options.recurrent) requireRecurrence();
        // Fewer states are refuted, so every state is reached, unless it is there
        // for the sake of recurrence.
        if (options.canonicalStates && !options.recurrent && states > 2) numberStates();
    }

    // Take in the new predicates, and what the active traces run through. Of
    // no more use after a Timeout.
    void extend(const Tier& tier, const Deadline& deadline) {
        addAtoms(tier, deadline);
        slots_.resize(tier.letters_.size(), -1);
        at_.resize(tier.nodes_.size());
        demands_.clear();
        for (const std::size_t t : tier.active_) {
            std::vector<int> path;
            for (int n = tier.ends_[t]; n >= 0 && at_[n].empty(); n = tier.nodes_[n].parent)
                path.push_back(n);
            for (auto n = path.rbegin(); n != path.rend(); ++n) {
                deadline.check();
                addNode(tier, *n);
            }
            const int dead = at_[tier.ends_[t]][states_];
            demands_.push_back(tier.traces_.traces()[t].positive ? -dead : dead);
            const int before = tier.nodes_[tier.ends_[t]].parent;
            if (tier.pinned_[t] && before >= 0) demands_.push_back(-at_[before][states_]);
        }
        if (states_ == 1) orderCubes(tier);
        if (!swapped_.empty()) closeRows();
        std::sort(demands_.begin(), demands_.end());
        demands_.erase(std::unique(demands_.begin(), demands_.end()), demands_.end());
    }

    // Whether an automaton exists, at any cost, if that is not too hard to tell.
    // Leaves one in the model on a Yes.
    Solver::Answer exists(const Deadline& deadline) { return solve({}, deadline, kProbe); }

    enum class Found { None, OnlyCostlier, Cheapest };
    // Whether an automaton exists; leaves a cheapest one in the model, unless it
    // costs more than `most`. No automaton costs less than `knownMin`.
    //
    // Costs are tried upwards: with a tight bound the solver refutes quickly,
    // while a cheaper automaton under a loose one takes it long to find. A
    // refutation that did not need the bound refutes the state count. As the
    // solver may use the bound without need, the question without a bound is
    // put too, for a slowly growing number of conflicts, until it is answered.
    // It is not when few costs are of interest.
    Found minimise(int knownMin, int most, const Deadline& deadline) {
        using Answer = Solver::Answer;
        int upper = -1;  // the cost of some automaton, once one is known
        int conflicts = 1000;
        for (int cost = knownMin;; ++cost) {
            minCost_ = cost;
            if (cost > most) return Found::OnlyCostlier;
            if (upper < 0 && most == kAnyCost) {
                const auto any = solve({}, deadline, conflicts);
                if (any == Answer::No) return Found::None;
                if (any == Answer::Yes) upper = modelCost();
                conflicts += std::min(conflicts / 4, std::numeric_limits<int>::max() - conflicts);
            }
            if (cost == upper) break;
            const int bound = atMost(cost);
            if (solve({bound}, deadline) == Answer::Yes) break;
            if (!solver_.failed(bound)) return Found::None;
        }
        // Among the cheapest, do without the least simple kinds of predicate, unless
        // it takes long to tell whether that is possible.
        std::vector<int> fixed{atMost(minCost_)};
        for (int kind = kKinds - 1; kind > 0; --kind) {
            fixed.push_back(kindOff_[kind]);
            if (usesKind(kind) && solve(fixed, deadline, kProbe) != Answer::Yes) fixed.pop_back();
        }
        return Found::Cheapest;
    }

    int minCost() const { return minCost_; }  // also when minimise() was cut short

    SafetyAutomaton automaton() const {
        SafetyAutomaton result;
        const auto guard = [&](int index) {
            std::vector<std::vector<std::pair<int, bool>>> used;
            for (const int c : cubesOf(index))
                if (model_[c].first) used.push_back(model_[c].second);
            std::sort(used.begin(), used.end());
            Guard cubes;
            for (const auto& literals : used) {
                cubes.emplace_back();
                for (const auto& [atom, positive] : literals)
                    cubes.back().push_back({atoms_[atom], positive});
            }
            return cubes;
        };
        result.states = states_;
        result.always = guard(0);
        result.violations.resize(states_);
        result.edges.assign(states_, std::vector<Guard>(states_));
        for (int q = 0; q < states_; ++q) {
            result.violations[rank_[q]] = guard(violation(q));
            for (int r = 0; r < states_; ++r) result.edges[rank_[q]][rank_[r]] = guard(edge(q, r));
        }
        return result;
    }

private:
    struct CubeVariables {
        int enabled = 0;
        std::vector<std::array<int, 2>> select;  // per atom: negated, plain
        std::vector<std::array<int, 2>> bounds;  // per family: any one selected
        std::vector<int> fires;                  // per slot, i.e. encoded letter
        // Per slot: "a literal added later is why this cube does not fire".
        // Ruled out by assuming complete_, which each new batch replaces.
        std::vector<int> later;
        std::vector<int> count;  // count[i]: more than i of the variables hold
    };

    // Every state has a path of guards in use to one that rejects.
    void requireRecurrence() {
        const auto used = [&](int guard) { return cubes_[cubesOf(guard).front()].enabled; };
        std::vector<int> near(states_);  // within so many steps, which grow
        for (int q = 0; q < states_; ++q) {
            near[q] = solver_.newVariable();
            solver_.add({-near[q], used(states_ == 1 ? 0 : violation(q))});
        }
        for (int steps = 1; steps < states_; ++steps) {
            const auto nearer = near;
            for (int q = 0; q < states_; ++q) {
                near[q] = solver_.newVariable();
                std::vector<int> ways = {-near[q], nearer[q]};
                for (int r = 0; r < states_; ++r) {
                    if (r == q) continue;
                    ways.push_back(solver_.newVariable());
                    solver_.add({-ways.back(), used(edge(q, r))});
                    solver_.add({-ways.back(), nearer[r]});
                }
                solver_.add(ways);
            }
        }
        for (const int reached : near) solver_.add({reached});
    }

    int kindOf(const Atom& atom) const {
        return static_cast<int>(options_.standsFor.empty() ? atom.kind : options_.standsFor[atom.a]);
    }
    int pairOf(int q, int r) const { return q * states_ + r; }

    // The variables for a canonical numbering, and what holds for any letters.
    // Reading next[q][letter] row by row, state r + 1 may not occur before r has,
    // and row r not begin before.
    void numberStates() {
        const auto pairs = static_cast<std::size_t>(states_ * states_);
        swapped_.resize(pairs);
        inRow_.resize(pairs);
        soFar_.resize(pairs);
        before_.resize(pairs);
        for (int q = 1; q < states_; ++q)
            for (int r = q + 1; r < states_; ++r) swapped_[pairOf(q, r)] = solver_.newVariable();
        for (int q = 1; q < states_; ++q)  // no cycles
            for (int r = q + 1; r < states_; ++r)
                for (int s = r + 1; s < states_; ++s)
                    for (const int sign : {1, -1})
                        solver_.add({sign * swapped_[pairOf(q, r)], sign * swapped_[pairOf(r, s)],
                                     -sign * swapped_[pairOf(q, s)]});
        for (int q = 0; q < states_; ++q) {
            for (int r = 1; r < states_; ++r) {
                inRow_[pairOf(q, r)] = solver_.newVariable();
                before_[pairOf(q, r)] = solver_.newVariable();  // in a row above q
                Clause above{-before_[pairOf(q, r)]};
                for (int p = 0; p < q; ++p) above.push_back(inRow_[pairOf(p, r)]);
                solver_.add(above);
            }
            if (q > 0) solver_.add({before_[pairOf(q, q)]});
        }
    }

    // The rows go on with one more letter.
    void extendRows(std::size_t slot) {
        for (int q = 0; q < states_; ++q) {
            const auto& next = next_[slot * states_ + q];
            for (int r = 2; r < states_; ++r) {
                Clause clause{-next[r], before_[pairOf(q, r - 1)]};
                if (slot > 0) clause.push_back(soFar_[pairOf(q, r - 1)]);
                solver_.add(clause);
            }
            for (int r = 1; r < states_; ++r) {
                const int now = solver_.newVariable();
                Clause clause{-now, next[r]};
                if (slot > 0) clause.push_back(soFar_[pairOf(q, r)]);
                solver_.add(clause);
                soFar_[pairOf(q, r)] = now;
            }
        }
    }

    // What a row has is what it has by now, until there are more letters.
    void closeRows() {
        if (closedAt_ == letters_.size()) return;
        closedAt_ = letters_.size();
        closed_ = solver_.newVariable();
        for (int q = 0; q < states_; ++q)
            for (int r = 1; r < states_; ++r)
                solver_.add({-closed_, -inRow_[pairOf(q, r)], soFar_[pairOf(q, r)]});
    }

    bool isBlamed(int signal) const {
        return std::count(options_.blamed.begin(), options_.blamed.end(), signal) != 0;
    }
    int violation(int q) const { return 1 + q; }
    int edge(int q, int r) const { return 1 + states_ + q * states_ + r; }
    std::vector<int> cubesOf(int guard) const {
        std::vector<int> result(options_.cubesPerGuard);
        for (int d = 0; d < options_.cubesPerGuard; ++d)
            result[d] = guard * options_.cubesPerGuard + d;
        return result;
    }

    // The atoms that bound one signal or sum, by increasing constant.
    struct Family {
        Atom::Kind kind;
        int a, b;
        std::vector<int> atoms;
    };
    static bool isBound(const Atom& atom) {
        return atom.kind == Atom::Kind::AtMostConst || atom.kind == Atom::Kind::SumAtMostConst;
    }

    using Literals = std::vector<std::pair<int, int>>;  // atom, polarity

    // The literals from atom `from` on that keep a cube from firing on the
    // letter. A history atom in a first cycle does so in either polarity. Of a
    // family, the loosest bound the letter breaks stands for the tighter ones.
    Literals falseLiterals(const Tier& tier, std::size_t letter,
                           int from) const {
        const auto step = tier.letters_[letter];
        const auto value = [&](int p) { return tier.predicates_.value(p, step); };
        Literals result;
        for (int p = from; p < static_cast<int>(atoms_.size()); ++p) {
            if (isBound(atoms_[p])) continue;
            const bool undefined = atoms_[p].isHistory() && tier.traces_.isFirst(step);
            if (value(p) || undefined) result.emplace_back(p, 0);
            if (!value(p) || undefined) result.emplace_back(p, 1);
        }
        for (const auto& family : families_) {
            // x <= c is false on a prefix of the family, x > c on the rest.
            const auto rest = std::partition_point(family.atoms.begin(), family.atoms.end(),
                                                   [&](int p) { return !value(p); });
            if (rest != family.atoms.begin() && *(rest - 1) >= from) result.emplace_back(*(rest - 1), 1);
            if (rest != family.atoms.end() && *rest >= from) result.emplace_back(*rest, 0);
        }
        return result;
    }

    // Puts the atom into its family; the family's index.
    std::size_t place(int p) {
        const Atom& atom = atoms_[p];
        std::size_t f = 0;
        while (f < families_.size() &&
               !(families_[f].kind == atom.kind && families_[f].a == atom.a && families_[f].b == atom.b))
            ++f;
        if (f == families_.size()) families_.push_back({atom.kind, atom.a, atom.b, {}});
        auto& members = families_[f].atoms;
        const auto smaller = [&](int x, int y) {  // constants of equal length, high limb last
            const auto &c = atoms_[x].constant, &d = atoms_[y].constant;
            return std::lexicographical_compare(c.rbegin(), c.rend(), d.rbegin(), d.rend());
        };
        members.insert(std::lower_bound(members.begin(), members.end(), p, smaller), p);
        return f;
    }

    void addAtoms(const Tier& tier, const Deadline& deadline) {
        const int oldCount = static_cast<int>(atoms_.size());
        const int count = tier.predicates_.size();
        if (count == oldCount && complete_ != 0) return;
        const std::size_t oldFamilies = families_.size();
        std::vector<std::size_t> familyOf(count);
        for (int p = oldCount; p < count; ++p) {
            atoms_.push_back(tier.predicates_.atom(p));
            if (isBound(atoms_[p])) familyOf[p] = place(p);
        }
        complete_ = solver_.newVariable();
        std::vector<Literals> reasons;
        for (const int letter : letters_) {
            deadline.check();
            reasons.push_back(falseLiterals(tier, letter, oldCount));
        }

        for (std::size_t c = 0; c < cubes_.size(); ++c) {
            deadline.check();
            auto& cube = cubes_[c];
            std::vector<int> added;  // what counts as a literal
            const auto addPair = [&](int kind) {
                std::array<int, 2> pair{solver_.newVariable(), solver_.newVariable()};
                for (const int variable : pair) {
                    solver_.add({-variable, cube.enabled});
                    solver_.add({-kindOff_[kind], -variable});
                    added.push_back(variable);
                }
                return pair;
            };
            for (std::size_t f = oldFamilies; f < families_.size(); ++f)
                cube.bounds.push_back(addPair(static_cast<int>(families_[f].kind)));
            for (int p = oldCount; p < count; ++p) {
                if (!isBound(atoms_[p])) {
                    cube.select.push_back(addPair(kindOf(atoms_[p])));
                    // A cube that never holds is no way out of a state.
                    if (options_.recurrent)
                        solver_.add({-cube.select[p][0], -cube.select[p][1]});
                    continue;
                }
                cube.select.push_back({solver_.newVariable(), solver_.newVariable()});
                for (int polarity = 0; polarity < 2; ++polarity)
                    solver_.add({-cube.select[p][polarity], cube.bounds[familyOf[p]][polarity]});
            }
            const int rejecting = edge(0, 0) * options_.cubesPerGuard;  // the first ones
            if (!options_.blamed.empty() && c < static_cast<std::size_t>(rejecting)) {
                Clause reads{-cube.enabled, -complete_};
                for (int p = 0; p < count; ++p)
                    if (isBlamed(atoms_[p].a) || isBlamed(atoms_[p].b))
                        reads.insert(reads.end(), cube.select[p].begin(), cube.select[p].end());
                solver_.add(reads);
            }
            // Chain each new bound to its neighbours, old or new.
            for (const auto& family : families_) {
                for (std::size_t i = 1; i < family.atoms.size(); ++i) {
                    const int low = family.atoms[i - 1], high = family.atoms[i];
                    if (low < oldCount && high < oldCount) continue;
                    solver_.add({-cube.select[low][1], cube.select[high][1]});
                    solver_.add({-cube.select[high][0], cube.select[low][0]});
                }
            }
            // One more than the cap shows, so that it can be forbidden.
            const std::size_t cap = options_.literalsPerCube + 2;
            cube.count = merge(cube.count, countTree(added, 0, added.size(), cap), cap);
            if (cube.count.size() == cap) solver_.add({-cube.count.back()});
            for (std::size_t slot = 0; slot < letters_.size(); ++slot)
                explain(cube, slot, reasons[slot], {-cube.later[slot]});
        }
        costs_.clear();
    }

    // Finish the clause `why`, which gives the reasons a cube may have not to
    // fire on a letter, with these literals.
    void explain(CubeVariables& cube, std::size_t slot, const Literals& reasons, Clause why) {
        for (const auto& [atom, polarity] : reasons) {
            solver_.add({-cube.fires[slot], -cube.select[atom][polarity]});
            why.push_back(cube.select[atom][polarity]);
        }
        cube.later[slot] = solver_.newVariable();
        why.push_back(cube.later[slot]);
        solver_.add(why);
        solver_.add({-cube.later[slot], -complete_});
    }

    void addLetter(const Tier& tier, int letter) {
        const std::size_t slot = letters_.size();
        slots_[letter] = static_cast<int>(slot);
        letters_.push_back(letter);
        const auto reasons = falseLiterals(tier, letter, 0);
        for (auto& cube : cubes_) {
            cube.fires.push_back(solver_.newVariable());
            cube.later.push_back(0);
            solver_.add({-cube.fires[slot], cube.enabled});
            explain(cube, slot, reasons, {cube.fires[slot], -cube.enabled});
        }
        const int dead = states_;
        for (int q = 0; q < states_; ++q) {
            const auto next = oneOf(states_ + 1);
            // Reached only by letters some cube of these guards fires on. Then the
            // state does not stay, nor go where the edge loses to this one.
            const auto define = [&](std::vector<int> guards, int target) {
                Clause some{-next[target]};
                for (const int guard : guards) {
                    for (const int c : cubesOf(guard)) {
                        const int fires = cubes_[c].fires[slot];
                        some.push_back(fires);
                        if (target == dead) solver_.add({-fires, next[dead]});
                        else solver_.add({-fires, -next[q]});
                        for (int r = 0; target != dead && r < states_; ++r) {
                            if (r == q || r == target) continue;
                            Clause clause{-fires, -next[r]};
                            if (wins(r, target, clause)) solver_.add(clause);
                        }
                    }
                }
                solver_.add(some);
            };
            define({0, violation(q)}, dead);
            for (int r = 0; r < states_; ++r)
                if (r != q) define({edge(q, r)}, r);
            next_.push_back(next);
        }
        if (!swapped_.empty()) extendRows(slot);
    }

    // Adds to the clause that the edge to q wins over the one to r. False if it
    // always does.
    bool wins(int q, int r, Clause& clause) const {
        const int low = std::min(q, r), high = std::max(q, r);
        if (swapped_.empty() || low == 0) return q > r;
        clause.push_back(q < r ? -swapped_[pairOf(low, high)] : swapped_[pairOf(low, high)]);
        return true;
    }

    void addNode(const Tier& tier, int index) {
        const Node node = tier.nodes_[index];
        if (slots_[node.letter] < 0) addLetter(tier, node.letter);
        const auto* next = &next_[slots_[node.letter] * states_];
        if (node.parent < 0) {  // the first cycle, read in state 0
            at_[index] = next[0];
            return;
        }
        const auto before = at_[node.parent];
        const auto after = oneOf(states_ + 1);
        for (int q = 0; q < states_; ++q)
            for (int r = 0; r <= states_; ++r) solver_.add({-before[q], -next[q][r], after[r]});
        solver_.add({-before[states_], after[states_]});
        at_[index] = after;
    }

    // One state's cubes are interchangeable, across its two guards too: any
    // automaton has its like in which the first negative trace is rejected by
    // the first cube, the second by one of the first two, and so on. Without
    // this, the solver refutes every order of the cubes by itself.
    void orderCubes(const Tier& tier) {
        std::size_t allowed = 0;
        for (const std::size_t t : tier.active_) {
            if (tier.traces_.traces()[t].positive) continue;
            if (++allowed == cubesOf(0).size() * 2) return;
            Clause some{-solver_.newVariable()};
            demands_.push_back(-some.front());
            for (int n = tier.ends_[t]; n >= 0; n = tier.nodes_[n].parent)
                for (std::size_t c = 0; c < allowed; ++c)
                    some.push_back(cubes_[c].fires[slots_[tier.nodes_[n].letter]]);
            solver_.add(some);
        }
    }

    // Fresh variables of which exactly one holds.
    std::vector<int> oneOf(int count) {
        std::vector<int> variables(count);
        for (auto& variable : variables) variable = solver_.newVariable();
        solver_.add(variables);
        for (int i = 0; i < count; ++i)
            for (int j = i + 1; j < count; ++j) solver_.add({-variables[i], -variables[j]});
        return variables;
    }

    // Totaliser: unary counts, forced upwards only, cut off at `cap` outputs.
    std::vector<int> merge(const std::vector<int>& a, const std::vector<int>& b,
                           std::size_t cap) {
        if (a.empty()) return b;
        if (b.empty()) return a;
        std::vector<int> sum(std::min(cap, a.size() + b.size()));
        for (auto& output : sum) output = solver_.newVariable();
        for (std::size_t i = 0; i <= a.size(); ++i) {
            for (std::size_t j = 0; j <= b.size(); ++j) {
                if (i + j == 0) continue;
                Clause clause{sum[std::min(i + j, sum.size()) - 1]};
                if (i > 0) clause.push_back(-a[i - 1]);
                if (j > 0) clause.push_back(-b[j - 1]);
                solver_.add(clause);
            }
        }
        return sum;
    }
    std::vector<int> countTree(const std::vector<int>& inputs, std::size_t begin,
                               std::size_t end, std::size_t cap) {
        if (end - begin <= 1) return {inputs.begin() + begin, inputs.begin() + end};
        const auto middle = begin + (end - begin) / 2;
        return merge(countTree(inputs, begin, middle, cap), countTree(inputs, middle, end, cap),
                     cap);
    }

    // The assumption "all cubes and literals together number at most `cost`".
    int atMost(int cost) {
        const std::size_t need = cost + 1;
        if (costs_.size() < need) {
            costs_.clear();
            for (const auto& cube : cubes_) costs_ = merge(costs_, cube.count, need);
            // Fewer variables than that: nothing to rule out.
            while (costs_.size() < need) costs_.push_back(solver_.newVariable());
        }
        return -costs_[cost];
    }

    // On a Yes, model_ holds the automaton.
    Solver::Answer solve(std::vector<int> assumptions, const Deadline& deadline,
                         int conflicts = 0) {
        assumptions.push_back(complete_);
        if (closed_ != 0) assumptions.push_back(closed_);
        assumptions.insert(assumptions.end(), demands_.begin(), demands_.end());
        ++effort_.solverCalls;
        const auto answer = solver_.solve(assumptions, deadline, conflicts, effort_.patience);
        if (answer != Solver::Answer::Yes) return answer;
        rank_.assign(states_, 0);
        for (int q = 0; q < states_; ++q) {
            for (int r = 0; r < states_; ++r) {
                if (r == q) continue;
                const int low = std::min(q, r), high = std::max(q, r);
                const bool swapped = !swapped_.empty() && low > 0 && solver_.value(swapped_[pairOf(low, high)]);
                rank_[q] += (r < q) != swapped;
            }
        }
        model_.assign(cubes_.size(), {});
        for (std::size_t c = 0; c < cubes_.size(); ++c) {
            model_[c].first = solver_.value(cubes_[c].enabled);
            const auto selected = [&](int p, int polarity) {
                return solver_.value(cubes_[c].select[p][polarity]);
            };
            auto& literals = model_[c].second;
            for (int p = 0; p < static_cast<int>(atoms_.size()); ++p)
                for (int polarity = 0; !isBound(atoms_[p]) && polarity < 2; ++polarity)
                    if (selected(p, polarity)) literals.emplace_back(p, polarity == 1);
            for (const auto& family : families_) {  // the tightest of each chain
                const auto& members = family.atoms;
                const auto high = std::find_if(members.begin(), members.end(),
                                               [&](int p) { return selected(p, 1); });
                if (high != members.end()) literals.emplace_back(*high, true);
                const auto low = std::find_if(members.rbegin(), members.rend(),
                                              [&](int p) { return selected(p, 0); });
                if (low != members.rend()) literals.emplace_back(*low, false);
            }
        }
        return answer;
    }
    int modelCost() const {
        int cost = 0;
        for (const auto& [enabled, literals] : model_)
            cost += enabled + static_cast<int>(literals.size());
        return cost;
    }
    bool usesKind(int kind) const {
        for (const auto& cube : model_)
            for (const auto& literal : cube.second)
                if (kindOf(atoms_[literal.first]) == kind) return true;
        return false;
    }

    int states_;
    LearnerOptions options_;
    Solver solver_;
    std::vector<Atom> atoms_;
    std::vector<Family> families_;
    std::vector<CubeVariables> cubes_;  // guards in order, cubesPerGuard each
    std::array<int, kKinds> kindOff_{};
    int complete_ = 0;
    std::vector<int> slots_;              // per letter: its slot, or -1
    std::vector<int> letters_;            // per slot: its letter
    std::vector<std::vector<int>> next_;  // [slot * states + q]: a state or dead
    std::vector<std::vector<int>> at_;    // per node: a state or dead, or empty
    std::vector<int> demands_;
    std::vector<int> costs_;

    // For a canonical numbering, and empty without: by pair of states q and r.
    std::vector<int> swapped_;  // q < r, but the edge to r wins
    std::vector<int> inRow_;    // some letter leads from q to r
    std::vector<int> soFar_;    // one of those so far does
    std::vector<int> before_;   // some letter leads to r from a state below q
    int closed_ = 0;            // assume it: there are no letters but those so far
    std::size_t closedAt_ = 0;

    // Per cube: whether it is used, and its literals.
    std::vector<std::pair<bool, std::vector<std::pair<int, bool>>>> model_;
    std::vector<int> rank_;  // per state: its number in the automaton
    int minCost_ = 0;
    Effort& effort_;
};

SatAutomatonLearner::Tier::Conflict SatAutomatonLearner::Tier::absorbTraces(const Deadline& deadline) {
    if (absorbedSteps_ == traces_.stepCount()) return conflict_;
    if (options_.rebuild) {
        predicates_.clear();
        letters_.clear();
        nodes_.clear();
        active_.clear();
        restart();
    }
    if (predicates_.refresh(deadline)) restart();  // smaller automata may exist after all
    project(deadline);

    // Negative traces that look like the start of a positive one. If they are
    // not, a bound was left out that tells the two apart: put it back. Each
    // round does so for good for at least one pair.
    const std::size_t absorbed = absorbedSteps_;
    absorbedSteps_ = 0;  // until it is done
    conflict_.reset();
    for (bool again = true; again;) {
        again = false;
        // The trace through each node, if any, that must not be rejected there.
        std::vector<int> positiveThrough(nodes_.size(), -1);
        for (std::size_t t = 0; t < ends_.size(); ++t)
            if (traces_.traces()[t].positive || pinned_[t])
                for (int n = pinned_[t] ? nodes_[ends_[t]].parent : ends_[t];
                     n >= 0 && positiveThrough[n] < 0; n = nodes_[n].parent)
                    positiveThrough[n] = static_cast<int>(t);
        for (std::size_t t = 0; t < ends_.size() && !conflict_; ++t) {
            if (traces_.traces()[t].positive || positiveThrough[ends_[t]] < 0) continue;
            const auto positive = static_cast<std::size_t>(positiveThrough[ends_[t]]);
            restart();
            if (predicates_.separate(traces_.traces()[positive], traces_.traces()[t], deadline))
                again = true;
            else
                conflict_ = std::make_pair(positive, t);
        }
        if (conflict_) break;
        if (again) project(deadline);
    }
    absorbedSteps_ = absorbed;
    return conflict_;
}

void SatAutomatonLearner::Tier::restart() {
    states_ = 1;
    minCost_ = 0;
    probing_ = true;
    encoding_.reset();
    last_.reset();
}

void SatAutomatonLearner::Tier::project(const Deadline& deadline) {
    absorbedSteps_ = 0;  // until it is done
    bool history = false;
    for (int p = 0; p < predicates_.size(); ++p)
        history = history || predicates_.atom(p).isHistory();
    // What each step looks like, a bit for each predicate.
    const std::size_t width = static_cast<std::size_t>(predicates_.size()) / 64 + 1;
    std::vector<std::vector<std::uint64_t>> looks(traces_.stepCount(), std::vector<std::uint64_t>(width));
    for (int p = 0; p < predicates_.size(); ++p) {
        deadline.check();
        for (std::size_t step = 0; step < looks.size(); ++step)
            looks[step][p / 64] |= std::uint64_t{predicates_.value(p, step)} << (p % 64);
    }
    if (history)
        for (const auto& trace : traces_.traces())
            if (trace.begin < trace.end)
                looks[trace.begin].back() |= std::uint64_t{1} << (predicates_.size() % 64);
    std::map<std::vector<std::uint64_t>, int> letterOf;
    for (std::size_t i = 0; i < letters_.size(); ++i)
        letterOf.emplace(looks[letters_[i]], static_cast<int>(i));
    std::map<std::pair<int, int>, int> nodeOf;
    for (std::size_t i = 0; i < nodes_.size(); ++i)
        nodeOf.emplace(std::make_pair(nodes_[i].parent, nodes_[i].letter), static_cast<int>(i));

    ends_.clear();
    for (const auto& trace : traces_.traces()) {
        deadline.check();
        int node = -1;
        for (std::size_t step = trace.begin; step < trace.end; ++step) {
            const auto letter = letterOf.emplace(looks[step], static_cast<int>(letters_.size()));
            if (letter.second) letters_.push_back(step);
            const Node child{node, letter.first->second};
            const auto found = nodeOf.emplace(std::make_pair(child.parent, child.letter),
                                              static_cast<int>(nodes_.size()));
            if (found.second) nodes_.push_back(child);
            node = found.first->second;
        }
        ends_.push_back(node);
    }
    absorbedSteps_ = traces_.stepCount();
}

// Replays every trace, on the traces' own values rather than on letters, and
// activates the shortest positive and negative one the automaton gets wrong.
// False if there is none.
bool SatAutomatonLearner::Tier::activateWrong(const SafetyAutomaton& automaton,
                                              const Deadline& deadline) {
    std::array<std::optional<std::size_t>, 2> wrong;
    const auto length = [&](std::size_t t) {
        return traces_.traces()[t].end - traces_.traces()[t].begin;
    };
    for (std::size_t t = 0; t < ends_.size(); ++t) {
        deadline.check();
        const auto& trace = traces_.traces()[t];
        auto& shortest = wrong[trace.positive];
        if (shortest && length(*shortest) <= length(t)) continue;
        const auto at = automaton.firstViolation(traces_, traces_.steps(trace));
        if (at.has_value() == trace.positive || (pinned_[t] && *at + 1 < length(t))) shortest = t;
    }
    for (const auto& t : wrong) {
        if (!t) continue;
        if (std::find(active_.begin(), active_.end(), *t) != active_.end())
            throw std::logic_error("the learned automaton fails a trace it was learned from");
        active_.push_back(*t);
    }
    return wrong[0] || wrong[1];
}

// Up to `most` predicates that tell the ends of negative traces from what
// positive ones do, the most telling first. Each is the one that, with those
// before it, explains most negative traces: their last few cycles look like
// nothing in a positive trace. That is worth less the more stretches of that
// length in positive traces look like nothing in another one, since a predicate
// without meaning makes everything look new. A trace counts by the length that
// explains it best, as some rules show in two cycles and others in many.
std::vector<int> SatAutomatonLearner::Tier::telling(std::size_t most, const Deadline& deadline) const {
    constexpr int kBits = 9;  // of a cycle's look in a key: at most 8 predicates, plus one
    constexpr std::size_t kSteps = 4096;  // enough positive cycles to judge by
    const int count = predicates_.size();
    std::vector<std::uint64_t> looks(traces_.stepCount());
    std::unordered_map<std::uint64_t, int> owner;  // of a stretch: a trace, or -1 for several
    std::vector<std::pair<std::uint64_t, int>> seen;
    std::vector<std::size_t> fresh;  // negative traces
    const auto score = [&](int p) {
        deadline.check();
        std::vector<double> explained(ends_.size());
        for (const int length : {1, 2, 4, 7}) {
            const std::uint64_t mask = (std::uint64_t{1} << (kBits * length)) - 1;
            owner.clear();
            seen.clear();
            fresh.clear();
            for (const bool positive : {true, false}) {
                for (std::size_t t = 0; t < ends_.size() && (!positive || seen.size() < kSteps); ++t) {
                    const auto& trace = traces_.traces()[t];
                    if (trace.positive != positive) continue;
                    std::uint64_t key = 0;
                    for (std::size_t step = trace.begin; step < trace.end; ++step) {
                        key = (key << kBits | (looks[step] * 2 + predicates_.value(p, step) + 1)) & mask;
                        if (!positive) continue;
                        const auto found = owner.emplace(key, static_cast<int>(t)).first;
                        if (found->second != static_cast<int>(t)) found->second = -1;
                        seen.emplace_back(key, static_cast<int>(t));
                    }
                    if (!positive && owner.count(key) == 0) fresh.push_back(t);
                }
            }
            const auto own = std::count_if(seen.begin(), seen.end(),
                                           [&](const auto& s) { return owner[s.first] == s.second; });
            const double worth = 1 - static_cast<double>(own) / std::max<std::size_t>(seen.size(), 1);
            for (const auto t : fresh) explained[t] = std::max(explained[t], worth);
        }
        return std::accumulate(explained.begin(), explained.end(), 0.0);
    };

    std::vector<int> result, left(count);
    for (int p = 0; p < count; ++p) left[p] = p;
    while (result.size() < most && !left.empty()) {
        std::vector<std::pair<double, int>> order;
        for (const int p : left) order.emplace_back(-score(p), p);
        std::sort(order.begin(), order.end());
        const int first = order.front().second;
        result.push_back(first);
        for (std::size_t step = 0; step < looks.size(); ++step)
            looks[step] = looks[step] * 2 + predicates_.value(first, step);
        // Of those that compare the same with a constant, a few go on.
        std::map<std::tuple<Atom::Kind, int, int>, int> alike;
        left.clear();
        for (const auto& entry : order) {
            const Atom& atom = predicates_.atom(entry.second);
            if (entry.second != first &&
                (atom.constant.empty() || ++alike[{atom.kind, atom.a, atom.b}] <= 4))
                left.push_back(entry.second);
        }
        std::sort(left.begin(), left.end());
    }
    return result;
}

bool SatAutomatonLearner::Tier::solve(int states, int most, const Deadline& deadline,
                                      LearnResult& result) {
    // Traces only ever raise the minimum, so a smallest automaton for some of
    // them that agrees with all of them is a smallest one for all, and one
    // from an earlier call that still agrees is still a smallest one.
    const auto separated = [&](const SafetyAutomaton& automaton) {
        result.status = LearnStatus::Separated;
        result.automaton = automaton;
        result.cost = minCost_;
        result.activeTraces = active_.size();
        return true;
    };
    if (states_ > states) return false;
    if (last_ && !activateWrong(*last_, deadline)) return minCost_ <= most && separated(*last_);
    last_.reset();
    while (states_ == states) {
        // A Timeout in extend() leaves an encoding half built, so that one is
        // dropped; in minimise() it only ends a solver call.
        auto encoding = encoding_ ? std::move(encoding_)
                                  : std::make_unique<Encoding>(states_, options_, effort_);
        encoding->extend(*this, deadline);
        encoding_ = std::move(encoding);
        // That an automaton exists is mostly far easier to tell than what a
        // cheapest one costs. So get to know the traces by asking only that, until
        // some automaton is right on all of them or the answer takes long: many
        // predicates of no meaning tell any few traces apart.
        auto exists = Solver::Answer::GaveUp;
        if (probing_ && states_ > 1 && most == kAnyCost) {
            exists = encoding_->exists(deadline);
            if (exists == Solver::Answer::Yes && activateWrong(encoding_->automaton(), deadline)) continue;
            probing_ = false;
        }
        auto found = Encoding::Found::None;
        try {
            if (exists != Solver::Answer::No) found = encoding_->minimise(minCost_, most, deadline);
        } catch (...) {  // out of time or patience
            minCost_ = encoding_->minCost();
            throw;
        }
        if (found == Encoding::Found::None) {
            ++states_;
            minCost_ = 0;
            probing_ = true;
            encoding_.reset();
            return false;
        }
        minCost_ = encoding_->minCost();
        if (found == Encoding::Found::OnlyCostlier) return false;
        auto automaton = encoding_->automaton();
        if (activateWrong(automaton, deadline)) continue;
        last_ = std::make_unique<SafetyAutomaton>(std::move(automaton));
        return separated(*last_);
    }
    return false;
}

SatAutomatonLearner::SatAutomatonLearner(std::vector<InterfaceSignal> signals,
                                         LearnerOptions options)
    : traces_(std::move(signals)), options_(options) {
    if (options.maxStates < 1 || options.cubesPerGuard < 1 || options.literalsPerCube < 1)
        throw std::invalid_argument("the learner needs at least one state, cube and literal");
    using Kind = Atom::Kind;
    Kind previous = Kind::True;
    const auto add = [&](Kind last) {
        tiers_.push_back(std::make_unique<Tier>(traces_, pinned_, options_, previous, last, effort_));
        previous = last;
    };
    if (options.tiers) {
        add(Kind::Less);
        add(Kind::EqualConst);
    }
    add(Kind::SumAtMostConst);
}

SatAutomatonLearner::~SatAutomatonLearner() = default;

void SatAutomatonLearner::addNegativeTrace(std::vector<Step> steps, std::size_t badCycle) {
    if (badCycle >= steps.size()) throw std::invalid_argument("the trace has no such cycle");
    steps.resize(badCycle + 1);
    addNegativeTrace(steps);
    pinned_.back() = true;
}

LearnResult SatAutomatonLearner::learn(const Worth& worth) {
    effort_.solverCalls = 0;
    LearnResult result;
    try {
        const auto deadline = options_.timeoutMs > 0
                                  ? Deadline(std::chrono::milliseconds(options_.timeoutMs))
                                  : Deadline();
        const auto all = [&] { search(deadline, worth, result); };
        // One state is worth more than any focus. The search for it may be held up
        // in a tier that lacks the right predicate.
        const auto one = [&] {
            auto& last = *tiers_.back();
            if (last.absorbTraces(deadline) || !last.solve(1, kAnyCost, deadline, result)) return;
            last.describe(result);
            result.tier = static_cast<int>(tiers_.size()) - 1;
            result.focus = result.predicates;
        };
        bool focus = options_.focus && !worth;
        for (long patience = kPatience;; patience *= 2) {
            if (within(focus ? patience : std::numeric_limits<long>::max(), all)) break;
            if (tiers_.size() > 1) within(patience, one);
            if (result.focus > 0) break;
            focus = searchFocused(patience, deadline, result);
            if (result.focus > 0) break;
        }
    } catch (const Timeout&) {
        result.status = LearnStatus::TimedOut;
    }
    result.solverCalls = effort_.solverCalls;
    return result;
}

// False if the search was cut short. The next one goes on where it stopped.
bool SatAutomatonLearner::within(long patience, const std::function<void()>& search) {
    effort_.patience = patience;
    try {
        search();
    } catch (const OutOfPatience&) {
        return false;
    }
    return true;
}

// Searches for an automaton over the most telling predicates alone: the first
// one, the first two, and so on, each a learner that has the predicates for its
// signals. If one is found, result.focus says so. False if all are refuted.
bool SatAutomatonLearner::searchFocused(long patience, const Deadline& deadline, LearnResult& result) {
    if (focusedSteps_ != traces_.stepCount()) {
        focused_.clear();
        const auto tier = std::find_if(tiers_.rbegin(), tiers_.rend(),
                                       [](const auto& t) { return t->isReady(); });
        if (tier == tiers_.rend()) return false;
        const auto& predicates = (*tier)->predicates();
        const auto telling = (*tier)->telling(8, deadline);
        for (std::size_t most = 1; most <= telling.size(); most += most < 4 ? 1 : 2) {
            // Those that follow from the chosen ones tell no more cycles apart, but may
            // say it more shortly.
            std::vector<int> chosen(telling.begin(), telling.begin() + most);
            std::vector<std::uint8_t> looks(traces_.stepCount());
            for (std::size_t step = 0; step < looks.size(); ++step)
                for (const int p : chosen) looks[step] = looks[step] * 2 + predicates.value(p, step);
            for (int p = 0; p < predicates.size(); ++p) {
                if (!predicates.atom(p).constant.empty() ||
                    std::count(chosen.begin(), chosen.end(), p) != 0) continue;
                std::array<bool, 256> with[2] = {};
                for (std::size_t step = 0; step < looks.size(); ++step)
                    with[predicates.value(p, step)][looks[step]] = true;
                bool follows = true;
                for (int look = 0; look < 256; ++look) follows = follows && !(with[0][look] && with[1][look]);
                if (follows) chosen.push_back(p);
            }
            const std::size_t size = chosen.size();
            Focus focus;
            std::vector<InterfaceSignal> signals;
            LearnerOptions options = options_;
            options.focus = options.tiers = false;
            options.predicates = {};
            options.predicates.maxKind = Atom::Kind::Past;
            options.predicates.onlyLikeWords = true;  // so not whether two of them are equal
            options.blamed.clear();
            for (std::size_t i = 0; i < size; ++i) {
                const Atom& atom = predicates.atom(chosen[i]);
                for (const int s : options_.blamed)
                    if (s == atom.a || s == atom.b) options.blamed.push_back(static_cast<int>(i));
                focus.atoms.push_back(atom);
                options.standsFor.push_back(atom.kind);
                signals.push_back({"", 1, false, atom.isHistory()});
            }
            if (options.blamed.empty() && !options_.blamed.empty()) continue;
            focus.learner = std::make_unique<SatAutomatonLearner>(signals, options);
            for (std::size_t t = 0; t < traces_.traces().size(); ++t) {
                const auto& trace = traces_.traces()[t];
                std::vector<Step> steps(trace.end - trace.begin, Step(size));
                for (std::size_t step = trace.begin; step < trace.end; ++step)
                    for (std::size_t i = 0; i < size; ++i)
                        steps[step - trace.begin][i] = predicates.value(chosen[i], step);
                focus.learner->traces_.add(trace.positive, steps);
                focus.learner->pinned_.push_back(pinned_[t]);
            }
            focused_.push_back(std::move(focus));
        }
        focusedSteps_ = traces_.stepCount();
    }
    for (auto focus = focused_.begin(); focus != focused_.end();) {
        LearnResult found;
        focus->learner->effort_.solverCalls = 0;
        const bool done = focus->learner->within(
            patience, [&] { focus->learner->search(deadline, {}, found); });
        effort_.solverCalls += focus->learner->effort_.solverCalls;
        if (!done) {
            ++focus;
        } else if (found.status != LearnStatus::Separated) {
            focus = focused_.erase(focus);
        } else {
            const auto rename = [&](Guard& guard) {
                for (auto& cube : guard)
                    for (auto& literal : cube) literal.atom = focus->atoms[literal.atom.a];
            };
            rename(found.automaton.always);
            for (auto& guard : found.automaton.violations) rename(guard);
            for (auto& row : found.automaton.edges)
                for (auto& guard : row) rename(guard);
            result.status = found.status;
            result.automaton = std::move(found.automaton);
            result.cost = found.cost;
            result.activeTraces = found.activeTraces;
            result.focus = static_cast<int>(focus->atoms.size());
            return true;
        }
    }
    return !focused_.empty();
}

void SatAutomatonLearner::search(const Deadline& deadline, const Worth& worth, LearnResult& result) {
    // A tier takes in the traces when it is first asked, as most searches end
    // before the last one. It is of use if it tells the traces apart, and by
    // more than the tier before has.
    const int count = static_cast<int>(tiers_.size());
    std::vector<std::optional<bool>> useful(tiers_.size());
    const int heaviest = options_.maxStates + options_.tierWeight * (count - 1);
    for (int weight = 1; weight <= heaviest; ++weight) {
        for (int t = 0; t < count; ++t) {
            const int states = weight - options_.tierWeight * t;
            if (states < 1 || states > options_.maxStates) continue;
            const int most = worth ? worth(states, t) : kAnyCost;
            if (most <= 0) continue;
            auto& tier = *tiers_[t];
            if (!useful[t]) {
                const auto conflict = tier.absorbTraces(deadline);
                tier.describe(result);
                if (conflict && t + 1 == count) {
                    result.status = LearnStatus::Indistinguishable;
                    result.conflict = *conflict;
                    return;
                }
                useful[t] = !conflict && (t == 0 || tier.addsPredicates());
            }
            if (!*useful[t] || !tier.solve(states, most, deadline, result)) continue;
            result.tier = t;
            tier.describe(result);
            return;
        }
    }
    result.status = LearnStatus::BoundExceeded;
}

}  // namespace automaton
}  // namespace smart
