// EGraph: many equal expressions at once, stored as classes of nodes.
//
// A node is an operator over classes, and a class holds nodes known to denote
// the same value. Congruence is kept: nodes with the same operator and equal
// children are in one class. Classes only ever merge; what was once found equal
// stays equal. Nothing here knows what the operators mean, see SvaRules.

#ifndef SMART_EGRAPH_EGRAPH_H
#define SMART_EGRAPH_EGRAPH_H

#include <array>
#include <cstddef>
#include <cstdint>
#include <functional>
#include <memory>
#include <optional>
#include <string>
#include <unordered_map>
#include <vector>

namespace smart {
namespace egraph {

using ClassId = std::uint32_t;
using Data = std::vector<std::uint64_t>;  // what an operator has besides operands
constexpr int kMaxArity = 2;

// An expression by itself, outside of any e-graph.
struct Term;
using TermPtr = std::shared_ptr<const Term>;
struct Term {
    int op = 0;
    Data data;
    std::vector<TermPtr> children;
};
// A total order by structure, for ties: -1, 0 or 1.
int compare(const Term& a, const Term& b);

struct Node {
    int op = 0;
    int arity = 0;
    std::array<ClassId, kMaxArity> children{};
    Data data;

    bool operator==(const Node& other) const {
        return op == other.op && arity == other.arity && children == other.children &&
               data == other.data;
    }
};

// What a rule looks for: a variable, which matches any class and the same one
// each time, or an operator over patterns.
struct Pattern {
    int variable = -1;  // if not negative, the rest is unused
    int op = 0;
    std::vector<Pattern> children;
    Data data;          // the node's must equal this, or
    int boundData = -1;  // if not negative, is bound to Match::data[boundData]
};
constexpr int kMaxVariables = 3, kMaxBoundData = 2;

struct Match {
    ClassId root = 0;
    std::array<ClassId, kMaxVariables> classes{};
    std::array<Data, kMaxBoundData> data;
};

class EGraph;

struct Rule {
    std::string name;
    Pattern left;
    // The class equal to the match's root, if the rule applies.
    std::function<std::optional<ClassId>(EGraph&, const Match&)> right;
};

struct SaturationLimits {
    int iterations = 30;
    std::size_t nodes = 200000;
};

class EGraph {
public:
    // A fact about each class: a number such that less says more. It is the
    // least `analyse` gives for any of the class's nodes, which may ask for the
    // facts of the node's children and must not grow when those get less.
    using Analysis = std::function<int(const EGraph&, const Node&)>;
    // A class with a node of operator `literalOp` keeps no other: nothing
    // simpler is to be found, and rules need not look into the rest.
    EGraph(Analysis analyse, int literalOp);

    ClassId add(Node node);
    ClassId add(const Term& term);
    // Takes effect on other nodes at the next rebuild().
    void merge(ClassId a, ClassId b);
    // Restore congruence and the facts. Throws std::logic_error if two
    // different literals have become equal, which only a wrong rule can do.
    void rebuild();

    ClassId find(ClassId id) const;
    int fact(ClassId id) const { return classes_[find(id)].fact; }
    // The class's literal, or null.
    const Data* literal(ClassId id) const;

    // Apply the rules until they find nothing more, or a limit is reached; true
    // if nothing more was found. Only looks at what has changed since the last
    // call, so every call must be given the same rules.
    bool saturate(const std::vector<Rule>& rules, const SaturationLimits& limits = {});

    // The cost of a node without its children, at least 1.
    using Cost = std::function<std::uint64_t(const Node&)>;
    struct Extracted {
        std::uint64_t cost = 0;
        TermPtr term;
    };
    // The cheapest expression of each class, by class id; the least one of
    // those by compare(), so that it does not depend on the order in which
    // the e-graph was built. For ids that find() gives; others are null.
    std::vector<Extracted> extractAll(const Cost& cost) const;
    Extracted extract(ClassId id, const Cost& cost) const { return extractAll(cost)[find(id)]; }

    std::size_t nodeCount() const { return index_.size(); }
    std::size_t classCount() const { return classCount_; }
    // Every node with its class, those next to a literal too. After rebuild().
    void forEachNode(const std::function<void(const Node&, ClassId)>& visit) const;

private:
    struct Hash { std::size_t operator()(const Node& node) const; };
    struct Class {
        std::vector<int> nodes;    // sorted by operator after rebuild()
        std::vector<int> parents;  // nodes with this class as a child
        int fact = 0;
    };

    void canonicalise(Node& node) const;
    void lowerFact(ClassId id, int fact);
    std::vector<ClassId> takeChanged(int levels);
    void match(const Rule& rule, ClassId root, std::vector<std::pair<const Rule*, Match>>& found) const;
    using Goals = std::vector<std::pair<const Pattern*, ClassId>>;
    void match(Goals goals, Match soFar, const std::function<void(const Match&)>& yield) const;

    Analysis analyse_;
    int literalOp_;
    std::vector<Node> nodes_;     // merged duplicates stay, without a use
    std::vector<ClassId> owner_;  // the class of each node; to be passed to find()
    std::vector<bool> alive_;
    std::unordered_map<Node, int, Hash> index_;  // the live nodes
    std::vector<ClassId> parent_;                // the union-find forest
    std::vector<Class> classes_;
    std::size_t classCount_ = 0;
    std::vector<int> moved_;         // nodes with a child whose id has changed
    std::vector<ClassId> lowered_;   // classes whose parents' facts may be too high
    std::vector<ClassId> untidy_;    // classes whose node lists rebuild() must tidy
    std::vector<ClassId> changed_;   // classes saturate() has yet to look at
};

}  // namespace egraph
}  // namespace smart

#endif  // SMART_EGRAPH_EGRAPH_H
