#include "EGraph.h"

#include <algorithm>
#include <stdexcept>
#include <tuple>

namespace smart {
namespace egraph {
namespace {

int sign(bool less, bool greater) { return less ? -1 : greater ? 1 : 0; }

template <typename T>
void sortUnique(std::vector<T>& values) {
    std::sort(values.begin(), values.end());
    values.erase(std::unique(values.begin(), values.end()), values.end());
}

int height(const Pattern& pattern) {
    int below = 0;
    for (const auto& child : pattern.children) below = std::max(below, height(child));
    return below + 1;
}

}  // namespace

int compare(const Term& a, const Term& b) {
    if (&a == &b) return 0;
    const auto head = [](const Term& t) { return std::make_tuple(t.op, t.data.size(), t.children.size()); };
    if (head(a) != head(b)) return sign(head(a) < head(b), true);
    // Limbs are low first: the highest that differs decides.
    for (std::size_t i = a.data.size(); i-- > 0;)
        if (a.data[i] != b.data[i]) return sign(a.data[i] < b.data[i], true);
    for (std::size_t i = 0; i < a.children.size(); ++i)
        if (const int order = compare(*a.children[i], *b.children[i])) return order;
    return 0;
}

std::size_t EGraph::Hash::operator()(const Node& node) const {
    std::uint64_t hash = static_cast<std::uint64_t>(node.op) + 1;
    const auto mix = [&](std::uint64_t value) {  // splitmix64's finaliser
        hash = (hash ^ value) + 0x9e3779b97f4a7c15u;
        hash = (hash ^ (hash >> 30)) * 0xbf58476d1ce4e5b9u;
        hash = (hash ^ (hash >> 27)) * 0x94d049bb133111ebu;
        hash ^= hash >> 31;
    };
    for (int i = 0; i < node.arity; ++i) mix(node.children[i]);
    for (const auto word : node.data) mix(word);
    return static_cast<std::size_t>(hash);
}

EGraph::EGraph(Analysis analyse, int literalOp)
    : analyse_(std::move(analyse)), literalOp_(literalOp) {}

ClassId EGraph::find(ClassId id) const {
    while (parent_[id] != id) id = parent_[id];
    return id;
}

void EGraph::canonicalise(Node& node) const {
    for (int i = 0; i < node.arity; ++i) node.children[i] = find(node.children[i]);
}

ClassId EGraph::add(Node node) {
    canonicalise(node);
    const auto known = index_.find(node);
    if (known != index_.end()) return find(owner_[known->second]);

    const auto id = static_cast<ClassId>(classes_.size());
    const int index = static_cast<int>(nodes_.size());
    const int fact = analyse_(*this, node);
    for (int i = 0; i < node.arity; ++i)
        if (i == 0 || node.children[i] != node.children[0])
            classes_[node.children[i]].parents.push_back(index);
    index_.emplace(node, index);
    nodes_.push_back(std::move(node));
    owner_.push_back(id);
    alive_.push_back(true);
    parent_.push_back(id);
    classes_.push_back({{index}, {}, fact});
    ++classCount_;
    changed_.push_back(id);
    return id;
}

ClassId EGraph::add(const Term& term) {
    if (term.children.size() > kMaxArity) throw std::invalid_argument("too many operands");
    Node node;
    node.op = term.op;
    node.data = term.data;
    for (const auto& child : term.children) node.children[node.arity++] = add(*child);
    return add(std::move(node));
}

void EGraph::merge(ClassId a, ClassId b) {
    a = find(a);
    b = find(b);
    if (a == b) return;
    // The one with fewer parents moves: only those have to be looked up again.
    if (classes_[a].parents.size() < classes_[b].parents.size()) std::swap(a, b);
    Class& winner = classes_[a];
    Class loser = std::move(classes_[b]);
    classes_[b] = {};
    parent_[b] = a;
    --classCount_;
    if (winner.fact != loser.fact) lowered_.push_back(a);
    winner.fact = std::min(winner.fact, loser.fact);
    moved_.insert(moved_.end(), loser.parents.begin(), loser.parents.end());
    winner.nodes.insert(winner.nodes.end(), loser.nodes.begin(), loser.nodes.end());
    winner.parents.insert(winner.parents.end(), loser.parents.begin(), loser.parents.end());
    untidy_.push_back(a);
    changed_.push_back(a);
}

void EGraph::lowerFact(ClassId id, int fact) {
    if (fact >= classes_[id].fact) return;
    classes_[id].fact = fact;
    lowered_.push_back(id);
    changed_.push_back(id);
}

void EGraph::rebuild() {
    while (!moved_.empty() || !lowered_.empty()) {
        auto moved = std::move(moved_);
        moved_.clear();
        sortUnique(moved);
        for (const int n : moved) {
            if (!alive_[n]) continue;
            index_.erase(nodes_[n]);
            canonicalise(nodes_[n]);
            const auto [same, fresh] = index_.emplace(nodes_[n], n);
            untidy_.push_back(owner_[n]);
            if (fresh) continue;
            alive_[n] = false;
            merge(owner_[same->second], owner_[n]);
        }
        auto lowered = std::move(lowered_);
        lowered_.clear();
        for (auto& id : lowered) id = find(id);
        sortUnique(lowered);
        for (const ClassId id : lowered) {
            // Lowering a fact adds no parents, so the list stays put.
            for (const int n : classes_[find(id)].parents)
                if (alive_[n]) lowerFact(find(owner_[n]), analyse_(*this, nodes_[n]));
        }
    }

    for (auto& id : untidy_) id = find(id);
    sortUnique(untidy_);
    for (const ClassId id : untidy_) {
        auto& nodes = classes_[id].nodes;
        sortUnique(nodes);
        nodes.erase(std::remove_if(nodes.begin(), nodes.end(), [&](int n) { return !alive_[n]; }),
                    nodes.end());
        std::stable_sort(nodes.begin(), nodes.end(),
                         [&](int x, int y) { return nodes_[x].op < nodes_[y].op; });
        const auto isLiteral = [&](int n) { return nodes_[n].op == literalOp_; };
        const auto literals = std::count_if(nodes.begin(), nodes.end(), isLiteral);
        if (literals > 1) throw std::logic_error("two different literals are in one class");
        if (literals == 1) nodes = {*std::find_if(nodes.begin(), nodes.end(), isLiteral)};
        auto& parents = classes_[id].parents;
        sortUnique(parents);
        parents.erase(std::remove_if(parents.begin(), parents.end(),
                                     [&](int n) { return !alive_[n]; }), parents.end());
    }
    untidy_.clear();
}

const Data* EGraph::literal(ClassId id) const {
    for (const int n : classes_[find(id)].nodes)
        if (nodes_[n].op == literalOp_) return &nodes_[n].data;
    return nullptr;
}

// The changed classes and those up to `levels` above them: all in which a
// pattern one higher than that can have come to match.
std::vector<ClassId> EGraph::takeChanged(int levels) {
    std::vector<ClassId> all = std::move(changed_);
    changed_.clear();
    for (auto& id : all) id = find(id);
    sortUnique(all);
    std::vector<bool> seen(classes_.size());
    for (const ClassId id : all) seen[id] = true;
    for (std::size_t begin = 0, end = all.size(); levels > 0; --levels) {
        for (std::size_t i = begin; i < end; ++i) {
            for (const int n : classes_[all[i]].parents) {
                const ClassId above = find(owner_[n]);
                if (!seen[above]) all.push_back(above);
                seen[above] = true;
            }
        }
        begin = end;
        end = all.size();
    }
    std::sort(all.begin(), all.end());
    return all;
}

void EGraph::match(Goals goals, Match soFar, const std::function<void(const Match&)>& yield) const {
    constexpr ClassId unbound = ~ClassId{0};
    while (!goals.empty()) {
        const auto [pattern, id] = goals.back();
        goals.pop_back();
        if (pattern->variable >= 0) {
            ClassId& bound = soFar.classes[pattern->variable];
            if (bound != unbound && bound != id) return;
            bound = id;
            continue;
        }
        for (const int n : classes_[id].nodes) {
            const Node& node = nodes_[n];
            if (node.op != pattern->op) continue;
            Match next = soFar;
            if (pattern->boundData < 0) {
                if (node.data != pattern->data) continue;
            } else {
                Data& bound = next.data[pattern->boundData];  // no operator has empty data to bind
                if (!bound.empty() && bound != node.data) continue;
                bound = node.data;
            }
            Goals rest = goals;
            for (int i = node.arity; i-- > 0;) rest.emplace_back(&pattern->children[i], node.children[i]);
            match(std::move(rest), std::move(next), yield);
        }
        return;
    }
    yield(soFar);
}

void EGraph::match(const Rule& rule, ClassId root,
                   std::vector<std::pair<const Rule*, Match>>& found) const {
    Match start;
    start.root = root;
    start.classes.fill(~ClassId{0});
    match({{&rule.left, root}}, start, [&](const Match& match) { found.emplace_back(&rule, match); });
}

bool EGraph::saturate(const std::vector<Rule>& rules, const SaturationLimits& limits) {
    int levels = 0;
    std::unordered_map<int, std::vector<const Rule*>> byOp;
    for (const auto& rule : rules) {
        levels = std::max(levels, height(rule.left) - 1);
        byOp[rule.left.op].push_back(&rule);
    }
    rebuild();
    for (int iteration = 0; !changed_.empty(); ++iteration) {
        if (iteration == limits.iterations || nodeCount() >= limits.nodes) return false;
        const auto roots = takeChanged(levels);
        std::vector<std::pair<const Rule*, Match>> found;
        for (const ClassId root : roots) {
            int last = -1;
            for (const int n : classes_[root].nodes) {  // sorted by operator
                if (nodes_[n].op == last) continue;
                last = nodes_[n].op;
                const auto candidates = byOp.find(last);
                if (candidates == byOp.end()) continue;
                for (const Rule* rule : candidates->second) match(*rule, root, found);
            }
        }
        for (const auto& [rule, match] : found) {
            if (nodeCount() >= limits.nodes) {  // the rest is for another call
                changed_.insert(changed_.end(), roots.begin(), roots.end());
                break;
            }
            if (const auto equal = rule->right(*this, match)) merge(match.root, *equal);
        }
        rebuild();
    }
    return true;
}

std::vector<EGraph::Extracted> EGraph::extractAll(const Cost& cost) const {
    std::vector<Extracted> best(classes_.size());
    std::vector<std::uint64_t> own(nodes_.size(), 0);
    // Whether the node over its children's best is before the term.
    const auto before = [&](const Node& node, const Term& term) {
        Term candidate{node.op, node.data, {}};
        for (int i = 0; i < node.arity; ++i)
            candidate.children.push_back(best[node.children[i]].term);
        return compare(candidate, term) < 0;
    };
    // Costs grow from child to parent, so this ends.
    for (bool changed = true; changed;) {
        changed = false;
        for (ClassId id = 0; id < classes_.size(); ++id) {
            for (const int n : classes_[id].nodes) {
                const Node& node = nodes_[n];
                if (own[n] == 0) own[n] = cost(node);
                std::uint64_t total = own[n];
                bool known = true;
                for (int i = 0; i < node.arity; ++i) {
                    known = known && best[node.children[i]].term != nullptr;
                    total += best[node.children[i]].cost;
                }
                Extracted& current = best[id];
                if (!known || (current.term != nullptr &&
                               (total > current.cost ||
                                (total == current.cost && !before(node, *current.term)))))
                    continue;
                auto term = std::make_shared<Term>();
                term->op = node.op;
                term->data = node.data;
                for (int i = 0; i < node.arity; ++i)
                    term->children.push_back(best[node.children[i]].term);
                current = {total, std::move(term)};
                changed = true;
            }
        }
    }
    return best;
}

void EGraph::forEachNode(const std::function<void(const Node&, ClassId)>& visit) const {
    for (std::size_t n = 0; n < nodes_.size(); ++n)
        if (alive_[n]) visit(nodes_[n], find(owner_[n]));
}

}  // namespace egraph
}  // namespace smart
