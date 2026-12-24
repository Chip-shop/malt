#include "SvaPredicatePool.h"

#include <algorithm>
#include <chrono>
#include <functional>
#include <map>
#include <optional>
#include <stdexcept>
#include <unordered_map>

namespace smart {
namespace egraph {
namespace {

using automaton::TraceSet;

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

// The cycles in which each guard holds: none at all, then the 1-bit signals and
// their negations.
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
        if (s >= options_.wordSignals || (signal.width == 1 && !options_.bitsInWords)) continue;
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
    for (const auto count : written) census_.junctions += (options_.previous ? 2 : 1) * count;
    if (options_.previous) {
        for (std::size_t i = 0, count = all.size(); i < count; ++i) all.push_back(add(Prev, {}, {all[i]}));
        saturate();
    }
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

std::vector<std::pair<int, bool>> SvaPredicatePool::insert(const std::vector<TermPtr>& terms) {
    std::vector<ClassId> ids;
    for (const auto& term : terms) {
        ids.push_back(graph_.add(*term));
        // !!x is x. Not left to the rules, which a full e-graph no longer applies.
        const Term* inner = term.get();
        while (inner->op == Not) inner = inner->children[0].get();
        const ClassId x = graph_.add(*inner);
        graph_.merge(x, add(Not, {}, {add(Not, {}, {x})}));
    }
    offer(ids);
    std::vector<std::pair<int, bool>> result;
    for (const ClassId id : ids) {
        const ClassId itself = graph_.find(id), negation = add(Not, {}, {id});
        const auto found = std::find_if(predicates_.begin(), predicates_.end(), [&](const Predicate& p) {
            return graph_.find(p.id) == itself || graph_.find(p.id) == negation;
        });
        if (found == predicates_.end()) throw std::invalid_argument("not a predicate of two cycles");
        result.emplace_back(static_cast<int>(found - predicates_.begin()), graph_.find(found->id) == itself);
    }
    return result;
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
    struct When {
        Plane cycles;
        int predicate;  // the one that says so, or -1
        std::uint64_t cost;
    };
    std::vector<When> when;
    for (auto& cycles : guards(evaluate, traces, words)) when.push_back({std::move(cycles), -1, when.empty() ? 0u : 2u});
    const auto isPast = [&](std::size_t p) { return predicates_[p].term->op == Prev; };
    for (std::size_t p = 0; p < predicates_.size(); ++p)
        if (isPast(p))
            for (const bool complement : {false, true})
                when.push_back({both(evaluate.truth(predicates_[p].term), later, complement),
                                static_cast<int>(p), predicates_[p].cost});
    std::vector<std::size_t> traceOf;
    for (std::size_t t = 0; t < traces.traces().size(); ++t)
        traceOf.resize(traces.traces()[t].end, t);

    struct Candidate {
        int predicate, guard;
        std::uint64_t cost;
        std::vector<bool> fails;  // per trace
        std::size_t count;
    };
    std::vector<Candidate> candidates;
    for (std::size_t p = 0; p < predicates_.size(); ++p) {
        const auto holds = evaluate.truth(predicates_[p].term);
        for (const auto& [cycles, reason, price] : when) {
            if (isPast(p) && reason >= 0) continue;  // the same without $past says more
            const auto guard = predicates_[p].isHistory ? both(cycles, later) : cycles;
            for (const bool complement : {true, false}) {
                auto broken = both(holds, guard, complement);
                if (words > 0 && traces.stepCount() % 64 != 0)
                    broken.back() &= (std::uint64_t{1} << (traces.stepCount() % 64)) - 1;
                if (!any(broken) || any(both(broken, positive))) continue;
                Candidate candidate{static_cast<int>(p), reason, predicates_[p].cost + price,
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
        std::vector<int> fresh;
        for (const int p : {candidate.guard, candidate.predicate})
            // The learner has the signals themselves already.
            if (p >= 0 && predicates_[p].term->op != Var && std::find(chosen.begin(), chosen.end(), p) == chosen.end())
                fresh.push_back(p);
        if (chosen.size() + fresh.size() > most) break;
        chosen.insert(chosen.end(), fresh.begin(), fresh.end());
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

namespace {

// The traces with the chosen predicates as further signals.
TraceSet extended(const SvaPredicatePool& pool, const TraceSet& traces, const std::vector<int>& chosen) {
    TraceSet result(pool.signalsWith(chosen));
    std::vector<Plane> values;
    for (const int p : chosen) values.push_back(pool.values(traces, p));
    for (const auto& trace : traces.traces()) {
        auto steps = traces.steps(trace);
        for (std::size_t t = 0; t < steps.size(); ++t)
            for (const auto& value : values)
                steps[t].push_back(value[(trace.begin + t) / 64] >> ((trace.begin + t) % 64) & 1);
        result.add(trace.positive, steps);
    }
    return result;
}

// The traces of these signals alone, and an automaton over them as one over all.
TraceSet only(const TraceSet& traces, const std::vector<int>& signals) {
    std::vector<automaton::InterfaceSignal> kept;
    for (const int s : signals) kept.push_back(traces.signals()[static_cast<std::size_t>(s)]);
    TraceSet result(std::move(kept));
    for (const auto& trace : traces.traces()) {
        std::vector<automaton::Step> steps(trace.end - trace.begin);
        for (std::size_t t = 0; t < steps.size(); ++t)
            for (const int s : signals)  // of one bit
                steps[t].push_back(traces.column(traces.limbOffset(s))[trace.begin + t]);
        result.add(trace.positive, steps);
    }
    return result;
}
void renumber(automaton::SafetyAutomaton& automaton, const std::vector<int>& signals) {
    const auto change = [&](automaton::Guard& guard) {
        for (auto& cube : guard)
            for (auto& literal : cube)
                for (int* s : {&literal.atom.a, &literal.atom.b})
                    if (*s >= 0) *s = signals[static_cast<std::size_t>(*s)];
    };
    change(automaton.always);
    for (auto& guard : automaton.violations) change(guard);
    for (auto& row : automaton.edges)
        for (auto& guard : row) change(guard);
}

automaton::LearnResult learnFrom(const TraceSet& traces, const automaton::LearnerOptions& options) {
    automaton::SatAutomatonLearner learner(traces.signals(), options);
    for (const auto& trace : traces.traces()) {
        if (trace.positive) learner.addPositiveTrace(traces.steps(trace));
        else learner.addNegativeTrace(traces.steps(trace));
    }
    return learner.learn();
}

}  // namespace

PoolResult learn(SvaPredicatePool& pool, const TraceSet& traces, const automaton::LearnerOptions& options,
                 std::size_t most) {
    pool.refresh(traces);
    const auto chosen = pool.select(traces, most);
    return {pool.signalsWith(chosen), learnFrom(extended(pool, traces, chosen), options)};
}

// --- without an e-graph of everything -----------------------------------------

namespace {

struct Hash {
    std::size_t operator()(const Plane& plane) const {
        std::uint64_t hash = plane.size();
        for (const auto word : plane) hash = (hash ^ word ^ (hash >> 32)) * 0x9e3779b97f4a7c15u;
        return static_cast<std::size_t>(hash ^ (hash >> 32));
    }
};

std::size_t ones(const Plane& plane, std::size_t end) {
    std::size_t count = 0;
    for (std::size_t w = 0; w < end; ++w) count += static_cast<std::size_t>(__builtin_popcountll(plane[w]));
    return count;
}
bool within(const Plane& a, const Plane& b) {  // an empty one is all 0
    for (std::size_t w = 0; w < a.size(); ++w)
        if (a[w] & ~(b.empty() ? 0 : b[w])) return false;
    return true;
}
Natural fromBits(const std::vector<bool>& bits) {
    Natural value((bits.size() + 63) / 64);
    for (std::size_t i = 0; i < bits.size(); ++i) value[i / 64] |= std::uint64_t{bits[i]} << (i % 64);
    while (!value.empty() && value.back() == 0) value.pop_back();
    return value;
}

constexpr std::size_t kMostValues = std::size_t{1} << 25;  // 256 MB
constexpr std::size_t kLittle = 50000;                     // comparisons, about 1 ms

// The search for clauses. A clause fails where its guard holds and its predicate does
// not: nowhere in a positive trace, and somewhere in some negative one.
//
// Cycles are in blocks of 64, those of the positive traces first, so that most clauses
// are given up after one block. A word is its bits in the first block, then those in
// the second, and so on.
class ClauseSearch {
public:
    ClauseSearch(const TraceSet& traces, const LazyOptions& options, const automaton::Deadline& deadline);

    struct Clause {
        enum Kind { Junction, Relation, Offset, Bound, Masked } kind;
        int guard;             // of guards_
        int x, y = -1;         // a junction, or words
        bool past = false;     // y is of the cycle before
        int op = Equal;        // y op x, if swapped
        bool swapped = false;
        Natural mask{}, constant{};  // read off the traces
        int size = 0;
        std::size_t support = 0;  // positive cycles in which the guard holds
        Plane rulesOut{};         // negative traces
        std::size_t count = 0;    // of them
    };

    // The smallest rule of at most `most` clauses, by their sizes and an `&&` between
    // each two, or none. Throws Timeout if there is none by then.
    std::optional<std::vector<Clause>> solve(std::size_t most);
    // The guard, null if there is none, and the predicate.
    std::pair<TermPtr, TermPtr> terms(const Clause& clause) const;
    // None is ruled out as much by one as small. Those that rule out most come first.
    std::vector<Clause> best() const;
    LazyLearner::Census census;

private:
    struct Junction {
        TermPtr term;
        Plane holds;
    };
    struct Guard {
        int junction;  // or -1: always
        bool past;
        std::size_t support;
        Plane holds;
    };
    struct Word {  // an atom, or word `rest` plus atom `last`
        TermPtr term;
        int rest, last;
        int bits;
        std::size_t at;  // in values_
    };
    using Sizes = std::vector<std::vector<int>>;  // indices by size
    struct View {
        const std::uint64_t* value;
        int bits;
        const std::uint64_t* block(std::size_t b) const { return value + b * static_cast<std::size_t>(bits); }
    };
    View view(int word) const {
        const Word& w = words_[static_cast<std::size_t>(word)];
        return {values_.data() + w.at, w.bits};
    }
    TermPtr term(int word) const;
    static const std::vector<int>& at(const Sizes& sizes, int size) {
        static const std::vector<int> none;
        return size >= 0 && size < static_cast<int>(sizes.size()) ? sizes[static_cast<std::size_t>(size)] : none;
    }
    // The guards that leave so much for `|->` and themselves.
    const std::vector<int>& guardsFor(int rest) const { return at(guardsBySize_, rest == 0 ? 0 : rest == 1 ? -1 : rest - 1); }

    void growJunctions(int size);
    void addJunction(TermPtr term, Plane holds, int size);
    void growWords(int size);
    void addAtom(TermPtr term, const Planes& planes, int size);  // in block order
    void addWord(TermPtr term, int rest, int last, int bits, int size);  // value in scratch_
    Planes planesOf(int word) const;

    void lookAt(int size);
    void junctions(int size);
    View previous(View word);  // $past of it, until the next call
    template <typename Look>
    void pairs(int size, bool past, Look look);
    void compare(const Clause& form, View x, View y, const std::vector<int>& guards);
    void offset(const Clause& form, View x, View y, const std::vector<int>& guards);
    void bound(const Clause& form, const std::vector<int>& guards);
    void masked(const Clause& form, const std::vector<int>& guards);
    std::uint64_t when(const Guard& guard, bool past, std::size_t b) const {
        return guard.holds[b] & (past ? later_[b] : ~std::uint64_t{0});
    }
    // The negative traces with a cycle where the guard and `broken` hold; empty if none.
    template <typename Broken>
    Plane ruledOut(const Guard& guard, bool past, Broken broken) const;
    void keep(Clause clause, Plane rulesOut);
    void settle(int size);
    bool cover(std::size_t most);
    bool spend(std::size_t count) {  // false if the budget is over
        census.compared += count;
        spent_ += count;
        if (values_.size() > kMostValues) spent_ = std::max(spent_, allowed_ + 1);
        if (++ticks_ % 1024 == 0) deadline_.check();
        return spent_ <= allowed_;
    }

    const TraceSet& traces_;
    const LazyOptions& options_;
    const automaton::Deadline& deadline_;
    std::size_t positive_ = 0, blocks_ = 0;  // the first positive_ blocks are of positive traces
    std::vector<std::size_t> place_;         // of each cycle of traces_: 64 * block + bit
    Plane real_, later_;                     // places in use, and those not first in a trace
    std::vector<std::size_t> traceAt_;       // of places from block positive_ on
    std::size_t negatives_ = 0;

    std::vector<Junction> junctions_;
    std::vector<Guard> guards_;
    std::vector<Word> words_;
    std::vector<int> atoms_;
    Sizes junctionsBySize_, guardsBySize_, wordsBySize_, atomsBySize_;  // the last of atoms_
    std::vector<std::uint64_t> values_, scratch_, past_, less_, equal_;
    std::unordered_map<Plane, int, Hash> knownJunctions_, knownAtoms_;

    std::vector<Clause> kept_, fresh_;
    std::unordered_map<Plane, std::size_t, Hash> freshBy_;  // by what they rule out
    std::vector<int> rule_;  // of kept_
    int ruleSize_ = 0;       // 0 if there is none yet
    std::size_t spent_ = 0, allowed_ = 0, ticks_ = 0;
};

ClauseSearch::ClauseSearch(const TraceSet& traces, const LazyOptions& options, const automaton::Deadline& deadline)
    : traces_(traces), options_(options), deadline_(deadline), place_(traces.stepCount()) {
    std::size_t next = 0;
    for (const bool positive : {true, false}) {
        for (const auto& trace : traces.traces()) {
            if (trace.positive != positive) continue;
            for (std::size_t step = trace.begin; step < trace.end; ++step) place_[step] = next++;
            if (!positive) traceAt_.resize(next - 64 * positive_, negatives_++);
        }
        next = (next + 63) / 64 * 64;
        (positive ? positive_ : blocks_) = next / 64;
        if (!positive) traceAt_.resize(next - 64 * positive_);
    }
    real_.resize(blocks_);
    later_.resize(blocks_);
    for (std::size_t step = 0; step < place_.size(); ++step) {
        const auto bit = std::uint64_t{1} << (place_[step] % 64);
        real_[place_[step] / 64] |= bit;
        if (!traces.isFirst(step)) later_[place_[step] / 64] |= bit;
    }
    less_.resize(blocks_);
    equal_.resize(blocks_);
    for (Sizes* sizes : {&junctionsBySize_, &guardsBySize_, &wordsBySize_, &atomsBySize_})
        sizes->resize(static_cast<std::size_t>(std::max(1, options.clauseSize)) + 1);
    guards_.push_back({-1, false, ones(real_, positive_), real_});
    guardsBySize_[0].push_back(0);
}

// --- what clauses are made of

void ClauseSearch::addJunction(TermPtr term, Plane holds, int size) {
    if (!any(holds) || holds == real_) return;
    const int index = static_cast<int>(junctions_.size());
    if (!knownJunctions_.emplace(holds, index).second) return;
    junctions_.push_back({std::move(term), std::move(holds)});
    junctionsBySize_[static_cast<std::size_t>(size)].push_back(index);
}

void ClauseSearch::growJunctions(int size) {
    const auto holds = [&](int j) -> const Junction& { return junctions_[static_cast<std::size_t>(j)]; };
    if (size == 1) {
        for (std::size_t s = 0; s < traces_.signals().size(); ++s) {
            const auto& signal = traces_.signals()[s];
            if (signal.width != 1) continue;
            Plane plane(blocks_);
            const auto& column = traces_.column(traces_.limbOffset(static_cast<int>(s)));
            for (std::size_t step = 0; step < column.size(); ++step)
                plane[place_[step] / 64] |= (column[step] & 1) << (place_[step] % 64);
            addJunction(var(static_cast<int>(s), 1, signal.isSigned), std::move(plane), 1);
        }
    } else if (size <= options_.junctionSize) {
        for (const int j : at(junctionsBySize_, size - 1))
            addJunction(unary(Not, holds(j).term), both(holds(j).holds, real_, true), size);
        for (int i = 1; i <= size - 1 - i; ++i) {
            for (const int a : at(junctionsBySize_, i)) {
                for (const int b : at(junctionsBySize_, size - 1 - i)) {
                    if (2 * i == size - 1 && b <= a) continue;
                    if (!spend(3)) return;
                    for (const Op op : {And, Or, Differ}) {
                        Plane plane = holds(a).holds;
                        for (std::size_t w = 0; w < blocks_; ++w) {
                            const auto other = holds(b).holds[w];
                            plane[w] = op == And ? plane[w] & other : op == Or ? plane[w] | other : plane[w] ^ other;
                        }
                        addJunction(binary(op, holds(a).term, holds(b).term), std::move(plane), size);
                    }
                }
            }
        }
    }
    // As guards, also of the cycle before. One that never holds is no use.
    const auto add = [&](int j, bool past) {
        Plane plane = holds(j).holds;
        for (std::size_t w = blocks_; past && w-- > 0;)
            plane[w] = (plane[w] << 1 | (w > 0 ? plane[w - 1] >> 63 : 0)) & later_[w];
        const auto support = ones(plane, positive_);
        if (support == 0) return;
        guardsBySize_[static_cast<std::size_t>(size)].push_back(static_cast<int>(guards_.size()));
        guards_.push_back({j, past, support, std::move(plane)});
    };
    for (const int j : at(junctionsBySize_, size)) add(j, false);
    for (const int j : at(junctionsBySize_, size - 1)) add(j, true);
}

TermPtr ClauseSearch::term(int word) const {
    const Word& w = words_[static_cast<std::size_t>(word)];
    if (w.term != nullptr) return w.term;
    return binary(AddWide, term(w.rest), term(atoms_[static_cast<std::size_t>(w.last)]));
}

Planes ClauseSearch::planesOf(int word) const {
    const View w = view(word);
    Planes planes(static_cast<std::size_t>(w.bits), Plane(blocks_));
    for (std::size_t bit = 0; bit < planes.size(); ++bit)
        for (std::size_t b = 0; b < blocks_; ++b) planes[bit][b] = w.block(b)[bit];
    return planes;
}

void ClauseSearch::addAtom(TermPtr term, const Planes& planes, int size) {
    scratch_.resize(planes.size() * blocks_);
    for (std::size_t bit = 0; bit < planes.size(); ++bit)
        for (std::size_t b = 0; b < blocks_; ++b) scratch_[b * planes.size() + bit] = planes[bit][b] & real_[b];
    addWord(std::move(term), -1, static_cast<int>(atoms_.size()), static_cast<int>(planes.size()), size);
}

void ClauseSearch::addWord(TermPtr term, int rest, int last, int bits, int size) {
    const auto stride = static_cast<std::size_t>(bits);
    const auto isZero = [&](int bit) {
        for (std::size_t b = 0; b < blocks_; ++b)
            if (scratch_[b * stride + static_cast<std::size_t>(bit)] != 0) return false;
        return true;
    };
    int used = bits;
    while (used > 0 && isZero(used - 1)) --used;
    if (used == 0) return;
    const std::size_t from = values_.size();
    for (std::size_t b = 0; b < blocks_; ++b) {
        const auto* block = scratch_.data() + b * stride;
        values_.insert(values_.end(), block, block + used);
    }
    const int index = static_cast<int>(words_.size());
    if (term != nullptr) {  // no two sums are the same but for what their atoms are
        Plane key(values_.begin() + static_cast<std::ptrdiff_t>(from), values_.end());
        if (!knownAtoms_.emplace(std::move(key), index).second) {
            values_.resize(from);
            return;
        }
        atomsBySize_[static_cast<std::size_t>(size)].push_back(static_cast<int>(atoms_.size()));
        atoms_.push_back(index);
    }
    words_.push_back({std::move(term), rest, last, used, from});
    wordsBySize_[static_cast<std::size_t>(size)].push_back(index);
}

void ClauseSearch::growWords(int size) {
    const auto atom = [&](int a) { return atoms_[static_cast<std::size_t>(a)]; };
    if (size == 1) {
        for (std::size_t s = 0; s < traces_.signals().size(); ++s) {
            const auto& signal = traces_.signals()[s];
            if (signal.width == 1) continue;
            const auto inOrder = signalPlanes(traces_, static_cast<int>(s));
            Planes planes(inOrder.size(), Plane(blocks_));
            for (std::size_t bit = 0; bit < planes.size(); ++bit)
                for (std::size_t step = 0; step < place_.size(); ++step)
                    planes[bit][place_[step] / 64] |= (inOrder[bit][step / 64] >> (step % 64) & 1) << (place_[step] % 64);
            addAtom(var(static_cast<int>(s), signal.width, signal.isSigned), planes, 1);
        }
    }
    for (const auto& production : options_.words) {
        const Op op = production.op;
        if (op == AddWide) continue;
        const auto make = [&](const TermPtr& made, int a, const Planes& b) {
            addAtom(made, apply(op, made->data, planesOf(atom(a)), b, blocks_), size);
        };
        if (op == Slice) {
            for (const int a : size == 2 ? at(atomsBySize_, 1) : std::vector<int>{}) {
                const TermPtr whole = term(atom(a));
                for (int bits = 1; bits < writtenWidth(*whole); bits *= 2)
                    for (int lo = 0; lo + bits <= writtenWidth(*whole); lo += bits)
                        make(slice(whole, lo + bits - 1, lo), a, {});
            }
        } else if (arity(op) == 1) {
            const auto from = at(atomsBySize_, size - 1);
            for (const int a : from) make(unary(op, term(atom(a))), a, {});
        } else {
            for (const auto k : production.constants)
                for (const int a : at(atomsBySize_, size - 2))
                    make(binary(op, term(atom(a)), constant(k)), a, constantPlanes(natural(k), blocks_));
            for (int i = 1; i <= size - 1 - i; ++i)
                for (const int a : at(atomsBySize_, i))
                    for (const int b : at(atomsBySize_, size - 1 - i)) {
                        if (2 * i == size - 1 && b <= a) continue;
                        if (!spend(16)) return;
                        make(binary(op, term(atom(a)), term(atom(b))), a, planesOf(atom(b)));
                    }
        }
    }
    const bool sums = std::any_of(options_.words.begin(), options_.words.end(),
                                  [](const auto& production) { return production.op == AddWide; });
    // The atoms of a sum are in order, so each one is made once.
    for (int i = 1; sums && i < size - 1; ++i) {
        for (const int last : at(atomsBySize_, i)) {
            for (const int rest : at(wordsBySize_, size - 1 - i)) {
                if (words_[static_cast<std::size_t>(rest)].last > last) continue;
                if (!spend(4)) return;
                View a = view(rest), b = view(atom(last));
                if (a.bits < b.bits) std::swap(a, b);
                scratch_.resize(blocks_ * static_cast<std::size_t>(a.bits + 1));
                auto* out = scratch_.data();
                for (std::size_t w = 0; w < blocks_; ++w) {
                    const auto *x = a.block(w), *y = b.block(w);
                    std::uint64_t carry = 0;
                    for (int bit = 0; bit < a.bits; ++bit) {
                        const auto p = x[bit], q = bit < b.bits ? y[bit] : 0;
                        *out++ = p ^ q ^ carry;
                        carry = (p & q) | (carry & (p ^ q));
                    }
                    *out++ = carry;
                }
                addWord(nullptr, rest, last, a.bits + 1, size);
            }
        }
    }
}

// --- the clauses of one size

template <typename Broken>
Plane ClauseSearch::ruledOut(const Guard& guard, bool past, Broken broken) const {
    Plane result;
    for (std::size_t b = positive_; b < blocks_; ++b)
        for (auto left = when(guard, past, b) & broken(b); left != 0; left &= left - 1) {
            result.resize((negatives_ + 63) / 64);
            const auto trace = traceAt_[(b - positive_) * 64 + static_cast<std::size_t>(__builtin_ctzll(left))];
            result[trace / 64] |= std::uint64_t{1} << (trace % 64);
        }
    return result;
}

// Among those of the same size that rule out the same, one without a constant read off
// the traces, and one whose guard holds more often in them, is less likely to be chance.
void ClauseSearch::keep(Clause clause, Plane rulesOut) {
    if (rulesOut.empty()) return;
    clause.support = guards_[static_cast<std::size_t>(clause.guard)].support;
    const auto [same, isNew] = freshBy_.emplace(rulesOut, fresh_.size());
    if (isNew) {
        clause.count = ones(rulesOut, rulesOut.size());
        clause.rulesOut = std::move(rulesOut);
        fresh_.push_back(std::move(clause));
        return;
    }
    Clause& other = fresh_[same->second];
    const auto rank = [](const Clause& c) { return std::make_pair(c.kind < Clause::Offset, c.support); };
    if (rank(clause) <= rank(other)) return;
    clause.count = other.count;
    clause.rulesOut = std::move(other.rulesOut);
    other = std::move(clause);
}

void ClauseSearch::junctions(int size) {
    for (int own = 1; own <= size; ++own) {
        for (const int g : guardsFor(size - own)) {
            const Guard& guard = guards_[static_cast<std::size_t>(g)];
            if (!spend(at(junctionsBySize_, own).size() / 4 + 1)) return;
            for (const int j : at(junctionsBySize_, own)) {
                const Plane& holds = junctions_[static_cast<std::size_t>(j)].holds;
                std::size_t b = 0;
                while (b < positive_ && (guard.holds[b] & ~holds[b]) == 0) ++b;
                if (b < positive_) continue;
                keep({Clause::Junction, g, j}, ruledOut(guard, false, [&](std::size_t w) { return ~holds[w]; }));
            }
        }
    }
}

ClauseSearch::View ClauseSearch::previous(View word) {
    const auto stride = static_cast<std::size_t>(word.bits);
    past_.resize(blocks_ * stride);
    for (std::size_t w = 0; w < past_.size(); ++w)
        past_[w] = (word.value[w] << 1 | (w >= stride ? word.value[w - stride] >> 63 : 0)) & later_[w / stride];
    return {past_.data(), word.bits};
}

// Two words of this size together, the second one also as $past of it.
template <typename Look>
void ClauseSearch::pairs(int size, bool past, Look look) {
    for (int j = 1; j < size; ++j) {
        const int i = size - j;
        if (!past && i > j) continue;
        for (const int y : at(wordsBySize_, j)) {
            const View right = past ? previous(view(y)) : view(y);
            for (const int x : at(wordsBySize_, i)) {
                if (!past && i == j && x >= y) break;
                if (!look(x, y, view(x), right)) return;
            }
        }
    }
}

void ClauseSearch::compare(const Clause& form, View x, View y, const std::vector<int>& guards) {
    std::size_t ready = 0;
    const auto compute = [&](std::size_t end) {
        for (; ready < end; ++ready) {
            const auto *a = x.block(ready), *b = y.block(ready);
            std::uint64_t less = 0, equal = ~std::uint64_t{0};
            int bit = 0;
            for (; bit < std::min(x.bits, y.bits); ++bit) {
                const auto differ = a[bit] ^ b[bit];
                less = (b[bit] & differ) | (less & ~differ);
                equal &= ~differ;
            }
            for (int i = bit; i < x.bits; ++i) less &= ~a[i], equal &= ~a[i];
            for (int i = bit; i < y.bits; ++i) less |= b[i], equal &= ~b[i];
            less_[ready] = less;
            equal_[ready] = equal;
        }
    };
    constexpr int kLess = 1, kEqual = 2, kGreater = 4;
    const bool isStable = form.op == Stable;
    for (const int g : guards) {
        const Guard& guard = guards_[static_cast<std::size_t>(g)];
        int seen = 0;  // how the two compare in positive cycles
        for (std::size_t b = 0; b < positive_ && seen != (kLess | kEqual | kGreater); ++b) {
            const auto cycles = when(guard, form.past, b);
            compute(b + 1);
            seen |= ((cycles & less_[b]) != 0 ? kLess : 0) | ((cycles & equal_[b]) != 0 ? kEqual : 0) |
                    ((cycles & ~(less_[b] | equal_[b])) != 0 ? kGreater : 0);
        }
        if (seen == 0 || seen == (kLess | kEqual | kGreater) || (isStable && seen != kEqual)) continue;
        compute(blocks_);
        const auto without = [&](int allowed) {
            return ruledOut(guard, form.past, [&, allowed](std::size_t b) {
                return ((allowed & kLess) != 0 ? 0 : less_[b]) | ((allowed & kEqual) != 0 ? 0 : equal_[b]) |
                       ((allowed & kGreater) != 0 ? 0 : ~(less_[b] | equal_[b]));
            });
        };
        auto rulesOut = without(seen);
        // That they were never equal says little if no negative trace depends on it.
        if (rulesOut.empty()) continue;
        if ((seen == kLess || seen == kGreater) && without(seen | kEqual) == rulesOut) seen |= kEqual;
        Clause clause = form;
        clause.guard = g;
        if (!isStable)
            clause.op = seen == kEqual ? Equal : seen == (kLess | kGreater) ? Differ : (seen & kEqual) != 0 ? AtMost : Less;
        clause.swapped = (seen & kLess) == 0;
        keep(std::move(clause), std::move(rulesOut));
    }
}

void ClauseSearch::offset(const Clause& form, View x, View y, const std::vector<int>& guards) {
    // x - y in a block, compared bit by bit with what it is in the first cycle.
    std::vector<bool> first;
    std::uint64_t negative = 0;
    const int bits = std::max(x.bits, y.bits);
    const auto differs = [&](std::size_t b, std::uint64_t cycles, bool isFirst) {
        std::uint64_t borrow = 0, result = 0;
        for (int bit = 0; bit < bits; ++bit) {
            const auto p = bit < x.bits ? x.block(b)[bit] : 0, q = bit < y.bits ? y.block(b)[bit] : 0;
            const auto difference = p ^ q ^ borrow;
            borrow = (~p & q) | (borrow & ~(p ^ q));
            if (isFirst) first[static_cast<std::size_t>(bit)] = difference >> __builtin_ctzll(cycles) & 1;
            result |= first[static_cast<std::size_t>(bit)] ? ~difference : difference;
            if (isFirst && (result & cycles) != 0) return result;
        }
        if (isFirst) negative = borrow >> __builtin_ctzll(cycles) & 1 ? ~std::uint64_t{0} : 0;
        return result | (borrow ^ negative);
    };
    for (const int g : guards) {
        const Guard& guard = guards_[static_cast<std::size_t>(g)];
        first.assign(static_cast<std::size_t>(bits), false);
        bool isFirst = true, same = true;
        for (std::size_t b = 0; b < positive_ && same; ++b) {
            const auto cycles = when(guard, form.past, b);
            if (cycles == 0) continue;
            same = (differs(b, cycles, isFirst) & cycles) == 0;
            isFirst = false;
        }
        if (isFirst || !same) continue;
        const Natural difference = fromBits(first);
        if (difference.empty()) continue;
        const Data width{static_cast<std::uint64_t>(bits)};
        auto rulesOut = ruledOut(guard, form.past, [&](std::size_t b) { return differs(b, 0, false); });
        if (rulesOut.empty()) continue;
        Clause clause = form;
        clause.guard = g;
        clause.swapped = negative != 0;
        clause.constant = negative == 0 ? difference
                        : fold(Add, width, fold(BitNot, width, difference, {}), natural(1));
        keep(std::move(clause), std::move(rulesOut));
    }
}

void ClauseSearch::bound(const Clause& form, const std::vector<int>& guards) {
    const View x = view(form.x);
    for (const int g : guards) {
        const Guard& guard = guards_[static_cast<std::size_t>(g)];
        std::vector<bool> ends[2];  // the least value, and the greatest
        for (const bool greatest : {false, true}) {
            auto& end = ends[greatest];
            end.resize(static_cast<std::size_t>(x.bits));
            Plane cycles(guard.holds.begin(), guard.holds.begin() + static_cast<std::ptrdiff_t>(positive_));
            for (int bit = x.bits; bit-- > 0;) {
                std::uint64_t some = 0;
                for (std::size_t b = 0; b < positive_; ++b)
                    some |= cycles[b] & (greatest ? x.block(b)[bit] : ~x.block(b)[bit]);
                end[static_cast<std::size_t>(bit)] = (some != 0) == greatest;
                for (std::size_t b = 0; some != 0 && b < positive_; ++b)
                    cycles[b] &= greatest ? x.block(b)[bit] : ~x.block(b)[bit];
            }
        }
        const auto beyond = [&](bool greatest) {
            return ruledOut(guard, false, [&](std::size_t b) {
                std::uint64_t result = 0;
                for (int bit = 0; bit < x.bits; ++bit) {
                    const auto value = greatest ? x.block(b)[bit] : ~x.block(b)[bit];
                    result = ends[greatest][static_cast<std::size_t>(bit)] == greatest ? result & value : result | value;
                }
                return result;
            });
        };
        const Plane below = beyond(false), above = beyond(true);
        const auto offer = [&](int op, bool greatest, const Plane& rulesOut) {
            if (rulesOut.empty()) return;
            Clause clause = form;
            clause.guard = g;
            clause.op = op;
            clause.swapped = !greatest;
            clause.constant = fromBits(ends[greatest]);
            keep(std::move(clause), rulesOut);
        };
        offer(AtMost, true, above);
        offer(AtMost, false, below);
        if (ends[0] == ends[1] && !within(above, below) && !within(below, above)) {
            Plane either = above;
            for (std::size_t w = 0; w < either.size(); ++w) either[w] |= below[w];
            offer(Equal, true, either);
        }
    }
}

// The bits that never change in positive cycles, but do in others.
void ClauseSearch::masked(const Clause& form, const std::vector<int>& guards) {
    const View x = view(form.x);
    for (const int g : guards) {
        const Guard& guard = guards_[static_cast<std::size_t>(g)];
        std::vector<bool> mask(static_cast<std::size_t>(x.bits)), value = mask;
        for (int bit = 0; bit < x.bits; ++bit) {
            const auto i = static_cast<std::size_t>(bit);
            bool zero = false, one = false, others[2] = {false, false};
            for (std::size_t b = 0; b < blocks_ && !(zero && one); ++b) {
                const auto now = x.block(b)[bit], cycles = b < positive_ ? guard.holds[b] : 0;
                one = one || (now & cycles) != 0;
                zero = zero || (~now & cycles) != 0;
                others[1] = others[1] || now != 0;
                others[0] = others[0] || (~now & real_[b]) != 0;
            }
            mask[i] = zero != one && others[zero];
            value[i] = mask[i] && one;
        }
        Clause clause = form;
        clause.guard = g;
        clause.mask = fromBits(mask);
        clause.constant = fromBits(value);
        if (clause.mask.empty()) continue;
        keep(std::move(clause), ruledOut(guard, false, [&](std::size_t b) {
            std::uint64_t result = 0;
            for (int bit = 0; bit < x.bits; ++bit)
                if (mask[static_cast<std::size_t>(bit)])
                    result |= value[static_cast<std::size_t>(bit)] ? ~x.block(b)[bit] : x.block(b)[bit];
            return result;
        }));
    }
}

void ClauseSearch::lookAt(int size) {
    growJunctions(size);
    growWords(size - 1);
    junctions(size);
    for (int own = 2; own <= size; ++own) {  // the predicate's
        const auto& guards = guardsFor(size - own);
        if (guards.empty()) continue;
        const std::size_t price = guards.size();
        Clause form{Clause::Relation, 0, 0};
        for (const int x : at(wordsBySize_, own - 2)) {
            if (!spend(8 * price)) return;
            bound({Clause::Bound, 0, x}, guards);
        }
        for (const int x : at(wordsBySize_, own - 4)) {
            if (!spend(8 * price)) return;
            masked({Clause::Masked, 0, x}, guards);
        }
        for (const bool past : {false, true}) {
            form = {Clause::Relation, 0, 0, 0, past};
            pairs(own - 1 - past, past, [&](int x, int y, View a, View b) {
                form.x = x, form.y = y;
                compare(form, a, b, guards);
                return spend(price);
            });
            form.kind = Clause::Offset;
            pairs(own - 3 - past, past, [&](int x, int y, View a, View b) {
                form.x = x, form.y = y;
                offset(form, a, b, guards);
                return spend(price);
            });
        }
        form = {Clause::Relation, 0, 0, 0, true, Stable};
        for (const int x : own % 2 == 0 ? at(wordsBySize_, own / 2) : std::vector<int>{}) {
            form.x = form.y = x;
            compare(form, view(x), previous(view(x)), guards);
            if (!spend(price)) return;
        }
        if (spent_ > allowed_) return;
    }
}

// --- the rule

void ClauseSearch::settle(int size) {
    std::stable_sort(fresh_.begin(), fresh_.end(), [](const Clause& a, const Clause& b) { return a.count > b.count; });
    for (auto& clause : fresh_) {
        if (std::any_of(kept_.begin(), kept_.end(), [&](const Clause& c) { return within(clause.rulesOut, c.rulesOut); }))
            continue;
        clause.size = size;
        kept_.push_back(std::move(clause));
    }
    fresh_.clear();
    freshBy_.clear();
}

// Make rule_ a smaller one if there is one. True if there is a rule.
bool ClauseSearch::cover(std::size_t most) {
    std::vector<std::vector<int>> by(negatives_);  // the clauses that rule out each trace
    for (std::size_t c = 0; c < kept_.size(); ++c)
        for (std::size_t t = 0; t < negatives_; ++t)
            if (kept_[c].rulesOut[t / 64] >> (t % 64) & 1) by[t].push_back(static_cast<int>(c));
    std::size_t nodes = 0;
    std::vector<int> chosen;
    const std::function<void(const Plane&, int)> extend = [&](const Plane& left, int size) {
        int rarest = -1;
        for (std::size_t t = 0; t < negatives_; ++t)
            if ((left[t / 64] >> (t % 64) & 1) != 0 &&
                (rarest < 0 || by[t].size() < by[static_cast<std::size_t>(rarest)].size()))
                rarest = static_cast<int>(t);
        if (rarest < 0) {
            rule_ = chosen;
            ruleSize_ = size;
            return;
        }
        if (chosen.size() == most) return;
        for (const int c : by[static_cast<std::size_t>(rarest)]) {  // by size
            const Clause& clause = kept_[static_cast<std::size_t>(c)];
            const int now = size + clause.size + (chosen.empty() ? 0 : 1);
            if (ruleSize_ > 0 && now >= ruleSize_) return;
            if (++nodes > 100000) {
                census.complete = false;
                return;
            }
            chosen.push_back(c);
            extend(both(clause.rulesOut, left, true), now);
            chosen.pop_back();
        }
    };
    Plane all((negatives_ + 63) / 64);
    for (std::size_t t = 0; t < negatives_; ++t) all[t / 64] |= std::uint64_t{1} << (t % 64);
    extend(all, 0);
    return ruleSize_ > 0;
}

std::optional<std::vector<ClauseSearch::Clause>> ClauseSearch::solve(std::size_t most) {
    if (negatives_ == 0) return std::vector<Clause>{};
    std::size_t before = 0;  // spent when a rule was found
    try {
        for (int size = 1; size <= options_.clauseSize && (ruleSize_ == 0 || size < ruleSize_); ++size) {
            spent_ = 0;
            // Having one, spend no more on each size than four times what that took.
            allowed_ = before == 0 ? options_.budget : std::min(options_.budget, std::max(kLittle, 4 * before));
            lookAt(size);
            const bool some = !fresh_.empty();
            settle(size);
            census.size = size;
            census.clauses = kept_.size();
            if (some && cover(most) && before == 0) before = census.compared;
            if (spent_ > allowed_) {
                census.complete = false;
                break;
            }
        }
    } catch (const automaton::Timeout&) {
        if (ruleSize_ == 0) throw;
        census.complete = false;
    }
    if (ruleSize_ == 0) return std::nullopt;
    std::sort(rule_.begin(), rule_.end());
    std::vector<Clause> result;
    for (const int c : rule_) result.push_back(kept_[static_cast<std::size_t>(c)]);
    return result;
}

std::vector<ClauseSearch::Clause> ClauseSearch::best() const {
    auto result = kept_;
    std::stable_sort(result.begin(), result.end(), [](const Clause& a, const Clause& b) { return a.count > b.count; });
    return result;
}

std::pair<TermPtr, TermPtr> ClauseSearch::terms(const Clause& clause) const {
    const Guard& guard = guards_[static_cast<std::size_t>(clause.guard)];
    TermPtr condition;
    if (guard.junction >= 0) condition = junctions_[static_cast<std::size_t>(guard.junction)].term;
    if (guard.past) condition = unary(Prev, condition);
    if (clause.kind == Clause::Junction) return {condition, junctions_[static_cast<std::size_t>(clause.x)].term};
    const auto number = [](const Natural& value) { return constant(std::max(1, bitLength(value)), value); };
    TermPtr x = term(clause.x), y;
    if (clause.op == Stable) return {condition, unary(Stable, x)};
    if (clause.kind == Clause::Masked) x = binary(BitAnd, x, number(clause.mask));
    y = clause.y >= 0 ? term(clause.y) : number(clause.constant);
    if (clause.kind == Clause::Offset) {
        TermPtr& less = clause.swapped ? x : y;
        less = binary(AddWide, less, number(clause.constant));
    }
    if (clause.past) y = unary(Prev, y);
    if (clause.swapped) std::swap(x, y);
    return {condition, binary(static_cast<Op>(clause.op), x, y)};
}

PoolOptions noGrammar(const SaturationLimits& limits) {
    PoolOptions options;
    options.words.clear();
    options.wordSize = options.relationSize = options.junctionSize = 0;
    options.previous = false;
    options.limits = limits;
    return options;
}

}  // namespace

LazyLearner::LazyLearner(std::vector<automaton::InterfaceSignal> signals, LazyOptions options)
    : options_(std::move(options)), pool_(std::move(signals), noGrammar(options_.limits)) {}

PoolResult LazyLearner::learn(const TraceSet& traces, const automaton::LearnerOptions& options, std::size_t most) {
    using Clock = std::chrono::steady_clock;
    const auto start = Clock::now();
    const auto left = [&] {  // of the time, in ms
        const auto spent = std::chrono::duration_cast<std::chrono::milliseconds>(Clock::now() - start).count();
        return std::max(1, options.timeoutMs - static_cast<int>(spent));
    };
    const auto separates = [&](const PoolResult& learned) {
        const TraceSet all = extended(pool_, traces, chosen_);
        return std::all_of(all.traces().begin(), all.traces().end(), [&](const TraceSet::Trace& trace) {
            return learned.result.automaton.firstViolation(all, all.steps(trace)).has_value() != trace.positive;
        });
    };
    if (last_.result.status == automaton::LearnStatus::Separated && separates(last_)) return last_;

    // Predicates to be signals of the automaton: the index of the signal that is it, or
    // of the one that is its negation.
    const auto& signals = traces.signals();
    chosen_.clear();
    const auto use = [&](const std::vector<TermPtr>& terms) {
        std::vector<automaton::Literal> literals;
        for (const auto& [p, holds] : pool_.insert(terms)) {
            const auto& predicate = pool_.predicates()[static_cast<std::size_t>(p)];
            automaton::Literal literal;
            literal.positive = holds;
            if (predicate.isHistory) literal.atom.kind = automaton::Atom::Kind::Past;
            if (predicate.term->op == Var) {  // a signal already
                literal.atom.a = static_cast<int>(predicate.term->data[0]);
            } else {
                const auto at = std::find(chosen_.begin(), chosen_.end(), p);
                literal.atom.a = static_cast<int>(signals.size()) + static_cast<int>(at - chosen_.begin());
                if (at == chosen_.end()) chosen_.push_back(p);
            }
            literals.push_back(std::move(literal));
        }
        return literals;
    };

    const automaton::Deadline deadline = options.timeoutMs > 0
        ? automaton::Deadline(std::chrono::milliseconds(options.timeoutMs)) : automaton::Deadline();
    ClauseSearch search(traces, options_, deadline);
    PoolResult found;
    std::optional<std::vector<ClauseSearch::Clause>> rule;
    try {
        rule = search.solve(2 * static_cast<std::size_t>(options.cubesPerGuard));
    } catch (const automaton::Timeout&) {
        found.result.status = automaton::LearnStatus::TimedOut;
    }
    census_ = search.census;
    if (rule) {
        auto& automaton = found.result.automaton;
        automaton.violations.resize(1);
        automaton.edges.assign(1, std::vector<automaton::Guard>(1));
        for (const auto& clause : *rule) {
            const auto [guard, predicate] = search.terms(clause);
            auto cube = use(guard == nullptr ? std::vector<TermPtr>{predicate} : std::vector<TermPtr>{guard, predicate});
            cube.back().positive = !cube.back().positive;
            found.result.cost += 1 + static_cast<int>(cube.size());
            automaton.always.push_back(std::move(cube));
        }
        found.result.status = automaton::LearnStatus::Separated;
    } else if (found.result.status != automaton::LearnStatus::TimedOut) {
        auto limited = options;
        // First without words, if that can do.
        std::vector<int> bits;
        for (std::size_t s = 0; s < signals.size(); ++s)
            if (signals[s].width == 1) bits.push_back(static_cast<int>(s));
        if (!bits.empty()) {
            if (options.timeoutMs > 0) limited.timeoutMs = std::max(1, left() / 2);
            found.result = learnFrom(only(traces, bits), limited);
            renumber(found.result.automaton, bits);
        }
        if (found.result.status != automaton::LearnStatus::Separated) {
            std::vector<TermPtr> parts;
            for (const auto& clause : search.best()) {
                const auto [guard, predicate] = search.terms(clause);
                if (parts.size() + 2 > most) break;
                if (guard != nullptr) parts.push_back(guard);
                parts.push_back(predicate);
            }
            use(parts);
            if (options.timeoutMs > 0) limited.timeoutMs = left();
            found.result = learnFrom(extended(pool_, traces, chosen_), limited);
        }
    }
    found.result.candidates = static_cast<std::size_t>(census_.compared);
    found.signals = pool_.signalsWith(chosen_);
    if (rule && !separates(found)) throw std::logic_error("the rule fails a trace it was learned from");
    last_ = found;
    return found;
}

}  // namespace egraph
}  // namespace smart
