#include "SvaPredicatePool.h"

#include <algorithm>
#include <map>
#include <stdexcept>
#include <unordered_map>

namespace smart {
namespace egraph {
namespace {

using automaton::TraceSet;

// Values of terms over all cycles of a trace set. Terms from one extraction
// share their parts, and each is computed once.
class Evaluator {
public:
    explicit Evaluator(const TraceSet& traces)
        : traces_(traces), words_((traces.stepCount() + 63) / 64) {}

    const Planes& operator()(const TermPtr& term) {
        const auto known = values_.find(term);
        if (known != values_.end()) return known->second;
        const Planes none;
        const auto child = [&](std::size_t i) -> const Planes& {
            return i < term->children.size() ? (*this)(term->children[i]) : none;
        };
        const Planes &a = child(0), &b = child(1);
        auto value = term->op == Var ? signalPlanes(traces_, static_cast<int>(term->data[0]))
                                     : apply(term->op, term->data, a, b, words_);
        return values_.emplace(term, std::move(value)).first->second;
    }
    Plane truth(const TermPtr& term) {
        const Planes& value = (*this)(term);
        return value.empty() ? Plane(words_) : value.front();
    }

private:
    const TraceSet& traces_;
    std::size_t words_;
    std::unordered_map<TermPtr, Planes> values_;  // references into it stay valid
};

Plane cyclesWhere(const TraceSet& traces, bool (*holds)(const TraceSet&, std::size_t)) {
    Plane plane((traces.stepCount() + 63) / 64);
    for (std::size_t step = 0; step < traces.stepCount(); ++step)
        plane[step / 64] |= static_cast<std::uint64_t>(holds(traces, step)) << (step % 64);
    return plane;
}

// a, or its complement, where b holds.
Plane both(Plane a, const Plane& b, bool complement = false) {
    for (std::size_t w = 0; w < a.size(); ++w) a[w] = (complement ? ~a[w] : a[w]) & b[w];
    return a;
}
bool any(const Plane& plane) {
    return std::any_of(plane.begin(), plane.end(), [](std::uint64_t word) { return word != 0; });
}

// The greatest value in the given cycles, or the least one.
Natural extreme(const Planes& value, Plane cycles, bool greatest) {
    Natural result((value.size() + 63) / 64);
    for (std::size_t bit = value.size(); bit-- > 0;) {
        auto better = both(value[bit], cycles, !greatest);
        const bool some = any(better);
        if (some) cycles = std::move(better);
        if (some == greatest) result[bit / 64] |= std::uint64_t{1} << (bit % 64);
    }
    while (!result.empty() && result.back() == 0) result.pop_back();
    return result;
}

bool less(const Natural& a, const Natural& b) { return !fold(Less, {}, a, b).empty(); }

std::vector<Plane> guards(Evaluator& evaluate, const TraceSet& traces, std::size_t words) {
    std::vector<Plane> result{Plane(words, ~std::uint64_t{0})};
    for (std::size_t s = 0; s < traces.signals().size(); ++s) {
        if (traces.signals()[s].width != 1) continue;
        const auto signal = evaluate.truth(var(static_cast<int>(s), 1, traces.signals()[s].isSigned));
        result.push_back(signal);
        result.push_back(both(signal, result.front(), true));
    }
    return result;
}

}  // namespace

SvaPredicatePool::SvaPredicatePool(std::vector<automaton::InterfaceSignal> signals, PoolOptions options)
    : signals_(std::move(signals)), options_(std::move(options)), graph_(svaEGraph()) {
    for (const auto& signal : signals_)
        if (signal.isHistory) throw std::invalid_argument("'" + signal.name + "' is no plain signal");
    growWords();
    growRelations();
    growJunctions();
}

ClassId SvaPredicatePool::add(int op, Data data, std::vector<ClassId> children) {
    Node node;
    node.op = op;
    node.data = std::move(data);
    for (const ClassId child : children) node.children[node.arity++] = child;
    return graph_.add(std::move(node));
}

bool SvaPredicatePool::saturate() {
    const bool done = graph_.saturate(svaRules(), options_.limits);
    census_.complete = census_.complete && done;
    return done;
}

std::size_t SvaPredicatePool::distinct(std::vector<ClassId> ids) const {
    for (auto& id : ids) id = graph_.find(id);
    std::sort(ids.begin(), ids.end());
    return static_cast<std::size_t>(std::unique(ids.begin(), ids.end()) - ids.begin());
}

void SvaPredicatePool::growWords() {
    const int most = options_.wordSize;
    words_.resize(static_cast<std::size_t>(most) + 1);
    // Expressions of each size, up to a depth: sums, and all others.
    using Counts = std::vector<std::uint64_t>;
    Counts leaves(words_.size()), slices(words_.size());
    std::vector<Entry> start;
    for (std::size_t s = 0; s < signals_.size(); ++s) {
        const auto& signal = signals_[s];
        const auto id = graph_.add(*var(static_cast<int>(s), signal.width, signal.isSigned));
        if (signal.width == 1) bits_.push_back(id);
        if (signal.width == 1 && !options_.bitsInWords) continue;
        start.push_back({id, 1, 0, signal.width, false});
        for (const auto& production : options_.words)
            for (int bits = 1; production.op == Slice && bits < signal.width; bits *= 2)
                for (int lo = 0; lo + bits <= signal.width; lo += bits)
                    start.push_back({add(Slice, {static_cast<std::uint64_t>(lo + bits - 1),
                                                 static_cast<std::uint64_t>(lo)}, {id}),
                                     2, 1, signal.width, false});
    }
    for (const auto& entry : start)
        if (entry.size <= most) ++(entry.depth == 0 ? leaves : slices)[static_cast<std::size_t>(entry.size)];

    std::vector<ClassId> all;
    std::map<ClassId, std::vector<Entry>> known;
    for (int size = 1; size <= most; ++size) {
        std::vector<Entry> grown;
        const auto grow = [&](const auto& production, const Entry& x, const Entry* y, std::uint64_t k) {
            const bool sum = production.op == AddWide;
            if (!sum && (x.isSum || (y != nullptr && y->isSum))) return;
            Entry entry{0, size, std::max(x.depth, y == nullptr ? 0 : y->depth) + 1,
                        std::max(x.width, y == nullptr ? bitLength(natural(k)) : y->width), sum};
            if (entry.depth > options_.wordDepth) return;
            Data data;
            if (production.op == Add || production.op == BitNot)
                data.push_back(static_cast<std::uint64_t>(entry.width));
            entry.id = arity(production.op) == 1 ? add(production.op, data, {x.id})
                     : add(production.op, data, {x.id, y == nullptr ? add(Const, natural(k), {}) : y->id});
            grown.push_back(entry);
        };
        for (const auto& entry : start)
            if (entry.size == size && entry.depth <= options_.wordDepth) grown.push_back(entry);
        for (const auto& production : options_.words) {
            if (production.op == Slice) continue;
            if (arity(production.op) == 1) {
                if (size > 1)
                    for (const auto& x : words_[size - 1]) grow(production, x, nullptr, 0);
                continue;
            }
            // All of them commute.
            for (int i = 1; i <= size - 1 - i; ++i)
                for (const auto& x : words_[i])
                    for (const auto& y : words_[size - 1 - i]) grow(production, x, &y, 0);
            if (size > 2)
                for (const auto& x : words_[size - 2])
                    for (const auto k : production.constants) grow(production, x, nullptr, k);
        }
        const bool done = saturate();
        for (auto& entry : grown) {
            entry.id = graph_.find(entry.id);
            all.push_back(entry.id);
            auto& others = known[entry.id];
            // Whatever is made from this one is made from that one as well.
            const auto covers = [&](const Entry& other) {
                return other.depth <= entry.depth && other.width == entry.width &&
                       other.isSum <= entry.isSum;
            };
            if (std::any_of(others.begin(), others.end(), covers)) continue;
            others.push_back(entry);
            words_[size].push_back(entry);
        }
        if (!done) break;
    }
    census_.wordClasses = distinct(all);

    Counts plain = leaves, sums(words_.size());
    for (int depth = 1; depth <= options_.wordDepth; ++depth) {
        Counts nextPlain = leaves, nextSums(words_.size());
        for (std::size_t s = 0; s < words_.size(); ++s) nextPlain[s] += slices[s];
        for (const auto& production : options_.words) {
            if (production.op == Slice) continue;
            const bool sum = production.op == AddWide;
            const auto from = [&](std::size_t s) { return plain[s] + (sum ? sums[s] : 0); };
            for (std::size_t s = 2; s < words_.size(); ++s) {
                std::uint64_t count = 0;
                if (arity(production.op) == 1) {
                    count = from(s - 1);
                } else {
                    for (std::size_t i = 1; i + 1 < s; ++i) count += from(i) * from(s - 1 - i);
                    count += 2 * production.constants.size() * from(s - 2);
                }
                (sum ? nextSums : nextPlain)[s] += count;
            }
        }
        plain = std::move(nextPlain);
        sums = std::move(nextSums);
    }
    for (std::size_t s = 0; s < words_.size(); ++s) {
        written_.push_back(plain[s] + sums[s]);
        census_.words += written_.back();
    }
}

void SvaPredicatePool::growRelations() {
    std::vector<ClassId> ids;
    for (int i = 1; i < static_cast<int>(words_.size()); ++i) {
        for (int j = 1; j < static_cast<int>(words_.size()); ++j) {
            for (const int extra : {1, 2}) {  // the second word as it is, or as $past of it
                if (i + j + extra > options_.relationSize || (extra == 2 && !options_.previous)) continue;
                census_.relations += 3 * written_[i] * written_[j];
                for (const auto& x : words_[i]) {
                    for (const auto& y : words_[j]) {
                        const ClassId right = extra == 1 ? y.id : add(Prev, {}, {y.id});
                        for (const int op : {Equal, AtMost, Less}) ids.push_back(add(op, {}, {x.id, right}));
                    }
                }
            }
        }
    }
    saturate();
    census_.relationClasses = distinct(ids);
    offer(ids);
}

void SvaPredicatePool::growJunctions() {
    const auto most = static_cast<std::size_t>(std::max(1, options_.junctionSize));
    std::vector<std::vector<ClassId>> bySize(most + 1);
    std::vector<std::uint64_t> written(most + 1);
    bySize[1] = bits_;
    written[1] = bits_.size();
    std::vector<ClassId> all = bits_;
    for (std::size_t size = 2; size <= most; ++size) {
        std::vector<ClassId> grown;
        for (const ClassId x : bySize[size - 1]) grown.push_back(add(Not, {}, {x}));
        written[size] = written[size - 1];
        for (std::size_t i = 1; i + 1 < size; ++i) {
            written[size] += 3 * written[i] * written[size - 1 - i];
            for (const ClassId x : bySize[i])
                for (const ClassId y : bySize[size - 1 - i])
                    for (const int op : {And, Or, Differ}) grown.push_back(add(op, {}, {x, y}));
        }
        const bool done = saturate();
        for (auto& id : all) id = graph_.find(id);
        std::sort(all.begin(), all.end());
        for (const ClassId id : grown) {
            const ClassId now = graph_.find(id);
            if (!std::binary_search(all.begin(), all.end(), now)) bySize[size].push_back(now);
        }
        auto& fresh = bySize[size];
        std::sort(fresh.begin(), fresh.end());
        fresh.erase(std::unique(fresh.begin(), fresh.end()), fresh.end());
        all.insert(all.end(), fresh.begin(), fresh.end());
        if (!done) break;
    }
    for (const auto count : written) census_.junctions += count;
    census_.junctionClasses = distinct(all);
    offer(all);
}

void SvaPredicatePool::offer(const std::vector<ClassId>& ids) {
    std::vector<std::pair<ClassId, ClassId>> pairs;  // with the negation
    for (const auto& predicate : predicates_)
        pairs.emplace_back(predicate.id, add(Not, {}, {predicate.id}));
    for (const ClassId id : ids) pairs.emplace_back(id, add(Not, {}, {id}));
    saturate();
    const auto best = graph_.extractAll(svaCost);
    std::unordered_map<ClassId, bool> taken;
    const std::size_t before = predicates_.size();
    for (std::size_t i = 0; i < pairs.size(); ++i) {
        ClassId id = graph_.find(pairs[i].first), negation = graph_.find(pairs[i].second);
        const bool fresh = taken.emplace(id, true).second && taken.emplace(negation, true).second;
        if (i < before || !fresh || graph_.literal(id) != nullptr) continue;
        const auto &one = best[id], &other = best[negation];
        if (other.cost < one.cost || (other.cost == one.cost && compare(*other.term, *one.term) < 0))
            std::swap(id, negation);
        const auto& [cost, term] = best[id];
        if (lookBack(*term) <= 1)
            predicates_.push_back({id, term, cost, toSva(*term, signals_), lookBack(*term) == 1});
    }
}

void SvaPredicatePool::refresh(const TraceSet& traces) {
    Evaluator evaluate(traces);
    const auto positive = cyclesWhere(traces, [](const TraceSet& t, std::size_t s) { return t.isPositive(s); });
    const auto negative = cyclesWhere(traces, [](const TraceSet& t, std::size_t s) { return !t.isPositive(s); });
    std::vector<std::pair<Plane, Plane>> cycles;
    for (const auto& guard : guards(evaluate, traces, positive.size())) {
        cycles.emplace_back(both(guard, positive), both(guard, negative));
        if (!any(cycles.back().first) || !any(cycles.back().second)) cycles.pop_back();
    }

    std::vector<ClassId> words, ids;
    for (const auto& entries : words_)
        for (const auto& entry : entries) words.push_back(graph_.find(entry.id));
    std::sort(words.begin(), words.end());
    words.erase(std::unique(words.begin(), words.end()), words.end());
    const auto best = graph_.extractAll(svaCost);
    for (const ClassId word : words) {
        const Planes& value = evaluate(best[word].term);
        for (const auto& [in, out] : cycles) {
            const auto least = extreme(value, in, false), greatest = extreme(value, in, true);
            const bool below = less(extreme(value, out, false), least);
            const bool above = less(greatest, extreme(value, out, true));
            if (above) ids.push_back(add(AtMost, {}, {word, add(Const, greatest, {})}));
            if (below) ids.push_back(add(AtMost, {}, {add(Const, least, {}), word}));
            if (least == greatest && (above || below))
                ids.push_back(add(Equal, {}, {word, add(Const, least, {})}));
        }
    }
    offer(ids);
}

std::vector<int> SvaPredicatePool::select(const TraceSet& traces, std::size_t most) const {
    const std::size_t words = (traces.stepCount() + 63) / 64;
    Evaluator evaluate(traces);
    const auto positive = cyclesWhere(traces, [](const TraceSet& t, std::size_t s) { return t.isPositive(s); });
    const auto later = cyclesWhere(traces, [](const TraceSet& t, std::size_t s) { return !t.isFirst(s); });
    const auto when = guards(evaluate, traces, words);
    std::vector<std::size_t> traceOf;
    for (std::size_t t = 0; t < traces.traces().size(); ++t)
        traceOf.resize(traces.traces()[t].end, t);

    struct Candidate {
        int predicate;
        std::uint64_t cost;
        std::vector<bool> fails;  // per trace
        std::size_t count;
    };
    std::vector<Candidate> candidates;
    for (std::size_t p = 0; p < predicates_.size(); ++p) {
        const auto holds = evaluate.truth(predicates_[p].term);
        for (std::size_t g = 0; g < when.size(); ++g) {
            const auto guard = predicates_[p].isHistory ? both(when[g], later) : when[g];
            for (const bool complement : {true, false}) {
                auto broken = both(holds, guard, complement);
                if (words > 0 && traces.stepCount() % 64 != 0)
                    broken.back() &= (std::uint64_t{1} << (traces.stepCount() % 64)) - 1;
                if (!any(broken) || any(both(broken, positive))) continue;
                Candidate candidate{static_cast<int>(p), predicates_[p].cost + (g == 0 ? 0 : 2),
                                    std::vector<bool>(traces.traces().size()), 0};
                for (std::size_t step = 0; step < traceOf.size(); ++step)
                    if (broken[step / 64] >> (step % 64) & 1) candidate.fails[traceOf[step]] = true;
                candidate.count = static_cast<std::size_t>(
                    std::count(candidate.fails.begin(), candidate.fails.end(), true));
                candidates.push_back(std::move(candidate));
            }
        }
    }
    std::stable_sort(candidates.begin(), candidates.end(), [](const Candidate& x, const Candidate& y) {
        return x.cost != y.cost ? x.cost < y.cost : x.count > y.count;
    });
    std::vector<Candidate> kept;
    for (auto& candidate : candidates) {
        const bool covered = std::any_of(kept.begin(), kept.end(), [&](const Candidate& other) {
            for (std::size_t t = 0; t < candidate.fails.size(); ++t)
                if (candidate.fails[t] && !other.fails[t]) return false;
            return true;
        });
        if (!covered) kept.push_back(std::move(candidate));
    }
    std::stable_sort(kept.begin(), kept.end(),
                     [](const Candidate& x, const Candidate& y) { return x.count > y.count; });
    std::vector<int> chosen;
    for (const auto& candidate : kept) {
        if (chosen.size() == most) break;
        // The learner has the signals themselves already.
        if (predicates_[candidate.predicate].term->op != Var &&
            std::find(chosen.begin(), chosen.end(), candidate.predicate) == chosen.end())
            chosen.push_back(candidate.predicate);
    }
    return chosen;
}

Plane SvaPredicatePool::values(const TraceSet& traces, int predicate) const {
    return Evaluator(traces).truth(predicates_[predicate].term);
}

std::vector<automaton::InterfaceSignal> SvaPredicatePool::signalsWith(const std::vector<int>& chosen) const {
    auto result = signals_;
    for (const int p : chosen) result.push_back({predicates_[p].text, 1, false, predicates_[p].isHistory});
    return result;
}

std::vector<automaton::Step> SvaPredicatePool::extend(const std::vector<automaton::Step>& trace,
                                                      const std::vector<int>& chosen) const {
    TraceSet single(signals_);
    single.add(true, trace);
    auto result = trace;
    for (const int p : chosen) {
        const auto holds = values(single, p);
        for (std::size_t t = 0; t < trace.size(); ++t) result[t].push_back(holds[t / 64] >> (t % 64) & 1);
    }
    return result;
}

PoolResult learn(SvaPredicatePool& pool, const TraceSet& traces, const automaton::LearnerOptions& options,
                 std::size_t most) {
    pool.refresh(traces);
    const auto chosen = pool.select(traces, most);
    PoolResult result{pool.signalsWith(chosen), {}};
    automaton::SatAutomatonLearner learner(result.signals, options);
    for (const auto& trace : traces.traces()) {
        const auto steps = pool.extend(traces.steps(trace), chosen);
        if (trace.positive) learner.addPositiveTrace(steps);
        else learner.addNegativeTrace(steps);
    }
    result.result = learner.learn();
    return result;
}

}  // namespace egraph
}  // namespace smart
