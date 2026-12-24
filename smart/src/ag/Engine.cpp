#include "Engine.h"

#include "Mus.h"
#include "VcdTraceReader.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <filesystem>
#include <future>
#include <map>
#include <mutex>
#include <numeric>
#include <set>
#include <sstream>
#include <tuple>

namespace smart {
namespace ag {
namespace {

using automaton::LearnStatus;
using Clock = std::chrono::steady_clock;

std::vector<const automaton::Cube*> cubesOf(const automaton::SafetyAutomaton& automaton) {
    std::vector<const automaton::Cube*> cubes;
    const auto add = [&](const automaton::Guard& guard) {
        for (const auto& cube : guard) cubes.push_back(&cube);
    };
    add(automaton.always);
    for (const auto& guard : automaton.violations) add(guard);
    for (const auto& row : automaton.edges)
        for (const auto& guard : row) add(guard);
    return cubes;
}

int signalSize(const Interface& interface, const Fact& fact) {
    int size = 0;
    for (const int i : fact.alphabet) {
        const auto& signal = interface.signals[i];
        size += (signal.output == fact.output ? 1 : 3) + signal.width / 16;
    }
    return size;
}

// Calls work(0), ..., work(count - 1) on so many threads.
void parallel(int threads, std::size_t count, const std::function<void(std::size_t)>& work) {
    std::atomic<std::size_t> next{0};
    std::vector<std::future<void>> workers;
    for (int i = 0; i < threads; ++i)
        workers.push_back(std::async(std::launch::async, [&] {
            for (std::size_t n = next++; n < count; n = next++) work(n);
        }));
    for (auto& worker : workers) worker.get();
}

// The size of an expression, in the units of Engine::size: operators, constants by
// their bits, and values of the previous cycle. The signals count elsewhere.
int sizeOf(const egraph::Term& term, int signals) {
    if (term.op == egraph::Var) return static_cast<int>(term.data[0]) >= signals;
    if (term.op == egraph::Const) {
        const int bits = egraph::bitLength(term.data);
        return 1 + bits * bits / 64;
    }
    int size = 1;
    for (const auto& child : term.children) size += sizeOf(*child, signals);
    return size;
}
void collectVariables(const egraph::Term& term, std::set<int>& variables) {
    if (term.op == egraph::Var) variables.insert(static_cast<int>(term.data[0]));
    for (const auto& child : term.children) collectVariables(*child, variables);
}
// Whether the learner has this predicate itself: a comparison of signals, or of
// one or the sum of two with a constant.
bool isOrdinary(const egraph::Term& term) {
    const auto isLeaf = [](const egraph::Term& t) { return t.op == egraph::Var || t.op == egraph::Const; };
    const auto isSum = [&](const egraph::Term& t) {
        return t.op == egraph::AddWide && isLeaf(*t.children[0]) && isLeaf(*t.children[1]);
    };
    if (term.op == egraph::Not) return isOrdinary(*term.children[0]);
    if (term.op != egraph::Equal && term.op != egraph::Differ && term.op != egraph::AtMost && term.op != egraph::Less)
        return isLeaf(term);
    const auto &a = *term.children[0], &b = *term.children[1];
    return (isLeaf(a) && isLeaf(b)) || (isSum(a) && b.op == egraph::Const) || (isSum(b) && a.op == egraph::Const);
}
// An operator, a comparison, and a constant. Smaller ones are tried later.
constexpr int kSmallestGrown = 4;

constexpr int kLemmaHop = 1000;  // each lemma one less, as it may use the earlier ones

// One line for the log: the properties, or the moves of the state register.
std::string text(const Interface& interface, const Fact& fact) {
    std::string monitor, all, moves;
    for (const auto& property : readable(interface, fact, false, &monitor))
        all += (all.empty() ? "" : "  AND  ") + property;
    std::istringstream lines(monitor);
    for (std::string line; std::getline(lines, line);)
        if (line.find("'d") != std::string::npos && line.find(": ") != std::string::npos)
            moves += line.substr(line.find_first_not_of(' ')) + " ";
    return (fact.output ? "child: " : "environment: ") + all +
           (moves.empty() ? "" : "  [" + moves + "]");
}

}  // namespace

Engine::Engine(ModelChecker& checker, Interface interface, std::vector<std::string> foreign,
               EngineOptions options, Log log)
    : checker_(checker), interface_(std::move(interface)), foreign_(std::move(foreign)),
      options_(std::move(options)), log_(std::move(log)) {}

std::vector<Fact> Engine::facts() const {
    auto facts = lemmas_;
    for (const auto& candidate : conjectures_) facts.push_back(candidate.fact);
    return facts;
}

Question Engine::goal(const std::vector<Fact>& facts, std::vector<std::string> cuts,
                      const Frozen& frozen) const {
    return {monitorSource(checker_.design(), interface_, facts, true, frozen), goal_, std::move(cuts)};
}

Question Engine::obligation(const std::vector<Fact>& facts, std::size_t index,
                            std::vector<std::string> cuts, const Frozen& frozen) const {
    return {monitorSource(checker_.design(), interface_, facts, false, frozen),
            checker_.design().top + "." + kMonitorInstance + "." + obligationName(index),
            std::move(cuts)};
}

Frozen Engine::constantSignals() const {
    Frozen frozen;
    std::ptrdiff_t offset = 0;
    for (std::size_t i = 0; i < interface_.signals.size(); ++i) {
        const auto limbs = automaton::limbCount(interface_.signals[i].width);
        std::set<automaton::Step> values;
        for (const auto& trace : real_)
            for (const auto& step : trace)
                values.emplace(step.begin() + offset, step.begin() + offset + limbs);
        if (values.size() == 1) frozen.push_back({static_cast<int>(i), *values.begin()});
        offset += limbs;
    }
    return frozen;
}

Trace Engine::read(const std::string& waveform) const {
    std::vector<automaton::VcdSlice> slices;
    const auto& design = checker_.design();
    // From the monitor: EBMC writes the ports' own packed arrays element 0 first.
    for (std::size_t i = 0; i < interface_.signals.size(); ++i)
        slices.push_back({design.top + "." + kMonitorInstance + "." + probeName(i),
                          interface_.signals[i].width, 0});
    automaton::VcdSampling sampling;
    if (!design.reset.empty()) sampling.reset = design.top + "." + design.reset;
    sampling.resetActiveHigh = design.resetActiveHigh;
    auto trace = automaton::VcdTraceReader(waveform).read(slices, sampling);
    std::error_code ignored;
    std::filesystem::remove(waveform, ignored);
    return trace;
}

bool Engine::accepts(const Fact& fact, const Trace& trace) const {
    return !fact.automaton.firstViolation(
        automaton::TraceSet(automatonSignals(interface_, fact.alphabet, fact.predicates)),
        project(interface_, trace, fact.alphabet, fact.predicates));
}

int Engine::size(const Fact& fact) const {
    using Kind = automaton::Atom::Kind;
    const int signals = static_cast<int>(fact.alphabet.size());
    int size = signalSize(interface_, fact) + fact.automaton.states;
    for (const auto* cube : cubesOf(fact.automaton)) {
        ++size;
        for (const auto& [atom, positive] : *cube) {
            if (atom.a >= 2 * signals) {
                size += 1 + sizeOf(*fact.predicates[atom.a - 2 * signals], signals);
                continue;
            }
            // A previous value counts one more, unless compared with the signal's present one.
            size += atom.b < 0 ? 1 + (atom.a >= signals)
                               : 2 + (atom.a % signals != atom.b % signals && atom.b >= signals);
            // A constant. Hardly any design cares about one of 2^32 values.
            const int width = interface_.signals[fact.alphabet[atom.a % signals]].width;
            if (atom.kind >= Kind::AtMostConst) size += 1 + width * width / 64;
        }
    }
    return size;
}

std::optional<std::pair<int, automaton::SafetyAutomaton>> Engine::learn(
    const Fact& fact, automaton::SatAutomatonLearner& learner, int most) const {
    std::optional<std::pair<int, automaton::SafetyAutomaton>> best;
    const int signals = signalSize(interface_, fact);
    // Fewer states with a constant or more without one: either may be smaller.
    for (int tier = 0; tier < 3; ++tier) {
        auto result = learner.learn([&](int states, int t) {
            // A cube and a literal to enter each state but the first, and to
            // reject; two more with a constant, three with one of a sum.
            if (t != tier || signals + 3 * states + (tier > 0 ? tier + 1 : 0) > most) return 0;
            return most - signals - states - tier;  // size() counts each cube and literal
        });
        if (result.status != LearnStatus::Separated) continue;
        auto learned = fact;
        learned.automaton = std::move(result.automaton);
        const int cost = size(learned);
        if (cost > most) continue;
        most = cost - 1;
        best = {cost, std::move(learned.automaton)};
    }
    return best;
}

std::vector<int> Engine::widthsOf(const std::vector<int>& alphabet) const {
    std::vector<int> widths;
    for (const int i : alphabet) widths.push_back(interface_.signals[i].width);
    return widths;
}

void Engine::preparePools(const std::vector<Learner*>& learners) {
    using Entry = std::pair<const std::vector<int>, std::unique_ptr<const egraph::SvaPredicatePool>>;
    std::vector<Entry*> missing;
    for (const auto* learner : learners) {
        const auto entry = pools_.emplace(widthsOf(learner->alphabet), nullptr);
        if (entry.second) missing.push_back(&*entry.first);
    }
    parallel(options_.jobs, missing.size(), [&](std::size_t n) {
        const auto& widths = missing[n]->first;
        std::vector<automaton::InterfaceSignal> signals;
        for (const char* const suffix : {"", "_past"})
            for (std::size_t i = 0; i < widths.size(); ++i)
                signals.push_back({"x" + std::to_string(i) + suffix, widths[i]});
        // The more words, the fewer kinds of expression over them. Conjunctions
        // and the past are the automaton's business.
        const auto words = std::count_if(widths.begin(), widths.end(), [](int w) { return w > 1; });
        egraph::PoolOptions options;
        options.previous = false;
        options.junctionSize = 1;
        options.wordSignals = words == 1 ? signals.size() : widths.size();
        options.wordSize = words == 4 ? 7 : 5;
        options.relationSize = words == 4 ? 0 : 5;
        if (words > 2) options.words = {{egraph::AddWide, {}}};
        missing[n]->second = std::make_unique<const egraph::SvaPredicatePool>(std::move(signals), options);
    });
}

std::optional<std::pair<int, Fact>> Engine::learnGrown(Fact fact, const Learner& own) const {
    auto pool = *pools_.at(widthsOf(own.alphabet));
    constexpr std::size_t kPredicates = 16;
    const auto& traces = own.learner->traces();
    const int signals = static_cast<int>(own.alphabet.size());
    pool.refresh(traces);
    const auto chosen = pool.select(traces, kPredicates);
    if (chosen.empty()) return std::nullopt;

    auto options = options_.learner;
    options.maxStates = 2;
    options.predicates.maxKind = automaton::Atom::Kind::Less;
    const auto isBlamed = [&](int variable) {
        return variable < signals && interface_.signals[own.alphabet[variable]].output == fact.output;
    };
    for (int i = 0; i < signals; ++i)
        if (isBlamed(i)) options.blamed.push_back(i);
    std::vector<egraph::TermPtr> terms;
    for (const int p : chosen) {
        std::set<int> variables;
        terms.push_back(pool.predicates()[p].term);
        collectVariables(*terms.back(), variables);
        if (std::any_of(variables.begin(), variables.end(), isBlamed))
            options.blamed.push_back(2 * signals + static_cast<int>(terms.size()) - 1);
    }
    automaton::SatAutomatonLearner learner(pool.signalsWith(chosen), options);
    for (const auto& trace : traces.traces()) {
        const auto steps = pool.extend(traces.steps(trace), chosen);
        if (trace.positive) learner.addPositiveTrace(steps);
        else learner.addNegativeTrace(steps);
    }
    const int most = options_.maxSize - signalSize(interface_, fact);
    auto result = learner.learn([&](int states, int) { return most - states; });
    if (result.status != LearnStatus::Separated) return std::nullopt;

    // Only the predicates it reads stay.
    fact.automaton = std::move(result.automaton);
    std::map<int, int> renamed;
    const auto rename = [&](automaton::Guard& guard) {
        for (auto& cube : guard)
            for (auto& literal : cube) {
                if (literal.atom.a < 2 * signals) continue;
                const auto entry = renamed.emplace(literal.atom.a, 2 * signals + static_cast<int>(renamed.size()));
                if (entry.second) fact.predicates.push_back(terms[literal.atom.a - 2 * signals]);
                literal.atom.a = entry.first->second;
            }
    };
    rename(fact.automaton.always);
    for (auto& guard : fact.automaton.violations) rename(guard);
    for (auto& row : fact.automaton.edges)
        for (auto& guard : row) rename(guard);
    if (std::all_of(fact.predicates.begin(), fact.predicates.end(),
                    [](const egraph::TermPtr& term) { return isOrdinary(*term); }))
        return std::nullopt;  // the learner alone finds that too
    const int cost = size(fact);
    return std::make_pair(cost, std::move(fact));
}

std::vector<Engine::Learner> Engine::makeLearners(bool output) const {
    std::vector<std::vector<int>> alphabets = {{}};
    std::size_t from = 0;
    for (int size = 1; size <= options_.maxAlphabet; ++size) {
        const std::size_t to = alphabets.size();
        for (; from < to; ++from)
            for (int i = alphabets[from].empty() ? 0 : alphabets[from].back() + 1;
                 i < static_cast<int>(interface_.signals.size()); ++i) {
                alphabets.push_back(alphabets[from]);
                alphabets.back().push_back(i);
            }
    }
    std::vector<Learner> learners;
    for (auto& alphabet : alphabets)
        if (std::any_of(alphabet.begin(), alphabet.end(),
                        [&](int i) { return interface_.signals[i].output == output; })) {
            learners.emplace_back();
            learners.back().alphabet = std::move(alphabet);
        }
    return learners;
}

std::vector<Fact> Engine::learnFacts(Candidate& candidate, int most, std::size_t few) {
    const auto begin = Clock::now();
    auto& learners = candidate.learners;
    if (learners.empty()) learners = makeLearners(candidate.fact.output);

    std::vector<std::pair<int, Fact>> found;  // by size
    std::mutex mutex;
    std::vector<char> done(learners.size()), grown(learners.size());
    int size = std::max(candidate.size, 6);
    // Whether there can be a fact over these signals of this size, with a literal
    // of at least size `more` besides one for each signal but the first.
    const auto possible = [&](const Learner& own, int more) {
        auto fact = candidate.fact;
        fact.alphabet = own.alphabet;
        // A state, a cube, and each signal in a literal.
        if (signalSize(interface_, fact) + 1 + static_cast<int>(own.alphabet.size()) + more > size)
            return false;
        // The other signals behave as their owner makes them, so a lemma that the
        // counterexample breaks reads one of the freed ones.
        return !candidate.lemma ||
               std::all_of(candidate.negatives.begin(), candidate.negatives.end(), [&](const Spurious& negative) {
                   return std::any_of(own.alphabet.begin(), own.alphabet.end(), [&](int i) {
                       return std::count(negative.freed.begin(), negative.freed.end(), i) != 0;
                   });
               });
    };
    const auto keep = [&](int cost, Fact fact) {
        // One that does not read all its signals has a smaller twin.
        std::set<int> read;
        for (const auto* cube : cubesOf(fact.automaton))
            for (const auto& literal : *cube)
                for (const int i : {literal.atom.a, literal.atom.b})
                    if (i >= 0 && i < 2 * static_cast<int>(fact.alphabet.size())) read.insert(i);
        for (const auto& term : fact.predicates) collectVariables(*term, read);
        std::set<int> signals;
        for (const int i : read) signals.insert(i % static_cast<int>(fact.alphabet.size()));
        if (signals.size() != fact.alphabet.size()) return;
        if (open_.count(text(interface_, fact)) != 0) return;
        const std::lock_guard<std::mutex> lock(mutex);
        found.push_back({cost, std::move(fact)});
    };
    const auto work = [&](std::size_t t) {
        auto& own = learners[t];
        if (done[t] || !possible(own, 1)) return;
        auto fact = candidate.fact;
        fact.alphabet = own.alphabet;
        fact.predicates.clear();
        if (own.learner == nullptr) {
            auto options = options_.learner;
            for (std::size_t i = 0; i < own.alphabet.size(); ++i)
                if (interface_.signals[own.alphabet[i]].output == fact.output)
                    options.blamed.push_back(static_cast<int>(i));
            own.learner = std::make_unique<automaton::SatAutomatonLearner>(
                automatonSignals(interface_, own.alphabet), options);
        }
        for (; own.negatives < candidate.negatives.size(); ++own.negatives)
            own.learner->addNegativeTrace(
                project(interface_, candidate.negatives[own.negatives].trace, own.alphabet));
        const auto add = [&](std::size_t& seen, const std::vector<Trace>& traces) {
            for (; seen < traces.size(); ++seen)
                own.learner->addPositiveTrace(project(interface_, traces[seen], own.alphabet));
        };
        add(own.real, real_);
        add(own.positives, candidate.positives);
        auto learned = learn(fact, *own.learner, size);
        if (!learned) return;
        fact.automaton = std::move(learned->second);
        done[t] = true;
        keep(learned->first, std::move(fact));
    };
    // The same with grown predicates.
    const auto grow = [&] {
        std::vector<Learner*> chosen;
        for (auto& own : learners)
            if (!grown[&own - learners.data()] && possible(own, kSmallestGrown) &&
                std::any_of(own.alphabet.begin(), own.alphabet.end(),
                            [&](int i) { return interface_.signals[i].width > 1; }))
                chosen.push_back(&own);
        preparePools(chosen);
        parallel(options_.jobs, chosen.size(), [&](std::size_t n) {
            auto& own = *chosen[n];
            const auto steps = own.learner->traces().stepCount();
            if (own.grownFrom != steps) {
                auto fact = candidate.fact;
                fact.alphabet = own.alphabet;
                fact.predicates.clear();
                own.grown = learnGrown(std::move(fact), own);
                own.grownFrom = steps;
            }
            if (!own.grown || own.grown->first > size) return;
            grown[&own - learners.data()] = true;
            keep(own.grown->first, own.grown->second);
        });
    };
    // With a limit on the size that grows, most searches are never begun.
    for (int last = most; size <= last && found.size() < few; size += 2) {
        parallel(options_.jobs, learners.size(), work);
        if (options_.grow && found.size() < few) grow();
        if (!found.empty()) last = std::min(last, size + 2);
    }

    std::sort(found.begin(), found.end(), [](const auto& x, const auto& y) {
        return std::tie(x.first, x.second.alphabet) < std::tie(y.first, y.second.alphabet);
    });
    std::vector<Fact> facts;
    for (auto& [rank, fact] : found) facts.push_back(std::move(fact));
    if (!found.empty()) candidate.size = found.front().first;
    ++outcome_.rounds;
    outcome_.learnerMs += std::chrono::duration<double, std::milli>(Clock::now() - begin).count();
    return facts;
}

bool Engine::relearn(Candidate& candidate, int most) {
    const auto facts = learnFacts(candidate, std::min(most, options_.maxSize));
    if (!facts.empty()) candidate.fact = facts.front();
    return !facts.empty();
}

Engine::Reality Engine::askReality(int length) {
    if (conjectures_.empty()) return Reality::Agrees;
    const auto contract =
        checker_.design().top + "." + kMonitorInstance + "." + kContractName;
    const auto waveform = checker_.refute(
        {monitorSource(checker_.design(), interface_, facts(), false), contract, {}}, length);
    if (!waveform) return Reality::Agrees;
    real_.push_back(read(*waveform));
    ++outcome_.positives;
    for (std::size_t i = 0; i < conjectures_.size(); ++i) {
        auto& candidate = conjectures_[i];
        if (accepts(candidate.fact, real_.back())) continue;
        if (!relearn(candidate)) return Reality::Stuck;
        log_("  conjecture " + std::to_string(i) + ", after a real trace, " +
             text(interface_, candidate.fact));
    }
    return Reality::Learned;
}

bool Engine::learnLemmas(Candidate& candidate, int most) {
    const bool output = candidate.fact.output;
    // Earlier ones may break a lemma that has been found since.
    for (const auto& trace : alone_[output])
        if (std::all_of(lemmas_.begin(), lemmas_.end(),
                        [&](const Fact& lemma) { return accepts(lemma, trace); }))
            candidate.positives.push_back(trace);

    bool found = false;
    for (int round = 0; round < options_.lemmaRounds && !found; ++round) {
        auto facts = learnFacts(candidate, most, round == 0 ? 1 : options_.lemmaFew);
        if (facts.empty()) break;
        if (facts.size() > static_cast<std::size_t>(options_.lemmaBatch))
            facts.resize(static_cast<std::size_t>(options_.lemmaBatch));
        std::vector<Proof> proofs(facts.size());
        parallel(options_.jobs, facts.size(), [&](std::size_t i) {
            auto all = lemmas_;
            all.push_back(facts[i]);
            proofs[i] = proveFact(all, lemmas_.size(), false, options_.quickSeconds);
        });
        for (std::size_t i = 0; i < facts.size(); ++i) {
            if (proofs[i].status == Proof::Status::Proved) {
                facts[i].hop = kLemmaHop - static_cast<int>(lemmas_.size());
                log_("  lemma " + std::to_string(lemmas_.size()) + ", " + text(interface_, facts[i]));
                lemmas_.push_back(facts[i]);
                found = true;
                continue;
            }
            if (proofs[i].status == Proof::Status::Refuted) {
                const auto trace = read(proofs[i].counterexample);
                if (!accepts(facts[i], trace)) {  // else it has an unknown value
                    candidate.positives.push_back(trace);
                    alone_[output].push_back(trace);
                    ++outcome_.positives;
                    continue;
                }
            }
            open_.insert(text(interface_, facts[i]));
        }
    }
    return found;
}

bool Engine::conjecture(bool output, const Spurious& negative) {
    // One automaton for all that is needed of this side, if it can be.
    for (auto candidate = conjectures_.rbegin(); candidate != conjectures_.rend(); ++candidate) {
        if (candidate->fact.output != output) continue;
        candidate->negatives.push_back(negative);
        const auto fact = candidate->fact;
        const int size = candidate->size;
        if (relearn(*candidate, size + options_.extraSize)) {
            log_("  conjecture " + std::to_string(conjectures_.rend() - candidate - 1) +
                 ", stronger, " + text(interface_, candidate->fact));
            return true;
        }
        candidate->fact = fact;
        candidate->size = size;
        candidate->negatives.pop_back();
        candidate->learners.clear();  // they have seen it
        break;
    }
    Candidate candidate;
    candidate.fact.output = output;
    candidate.negatives.push_back(negative);
    if (!relearn(candidate)) return false;
    log_("  conjecture " + std::to_string(conjectures_.size()) + ", " +
         text(interface_, candidate.fact));
    conjectures_.push_back(std::move(candidate));
    return true;
}

bool Engine::readsData(const Fact& fact) const {
    return std::any_of(fact.alphabet.begin(), fact.alphabet.end(),
                       [&](int i) { return interface_.signals[i].width >= 16; });
}

Proof Engine::proveFrom(std::vector<Fact> facts, std::optional<std::size_t> fact) const {
    const auto prove = [&](std::vector<Fact>& some, std::optional<std::size_t> index, int seconds) {
        return index ? proveFact(some, *index, false, seconds)
                     : checker_.prove(goal(some, interface_.nets(false)), options_.bound, seconds);
    };
    // Lemmas about data pull whole data paths into a proof that mostly does not
    // need them.
    std::vector<Fact> light;
    std::optional<std::size_t> index;
    for (std::size_t i = 0; i < facts.size(); ++i) {
        if (i == fact) index = light.size();
        if (i >= lemmas_.size() || !readsData(facts[i])) light.push_back(facts[i]);
    }
    if (light.size() < facts.size()) {
        const auto proof = prove(light, index, options_.quickSeconds);
        if (proof.status == Proof::Status::Proved) return proof;
    }
    return prove(facts, fact, 0);
}

std::optional<Engine::Open> Engine::proveAll(std::vector<Fact>& facts) {
    // Lemmas found for the sake of a conjecture may make it superfluous.
    auto without = std::async(std::launch::async, [&] {
        return conjectures_.empty() ? Proof() : proveFrom(lemmas_, std::nullopt);
    });
    const auto proof = proveFrom(facts, std::nullopt);
    if (without.get().status == Proof::Status::Proved) {
        facts = lemmas_;
        return std::nullopt;
    }
    if (proof.status != Proof::Status::Proved) return Open{facts, std::nullopt, proof};
    std::vector<std::size_t> left;
    for (std::size_t i = lemmas_.size(); i < facts.size(); ++i) {
        facts[i].hop = 0;  // no use to the others within a cycle
        left.push_back(i);
    }
    const auto attempt = [&](const std::function<void(std::vector<Fact>&, std::size_t)>& prepare) {
        std::vector<Open> tries(left.size());
        parallel(options_.jobs, left.size(), [&](std::size_t n) {
            tries[n].facts = facts;
            tries[n].fact = left[n];
            prepare(tries[n].facts, left[n]);
            tries[n].proof = proveFrom(tries[n].facts, left[n]);
        });
        return tries;
    };
    for (int hop = kLemmaHop / 2; !left.empty(); --hop) {
        const auto tries = attempt([](std::vector<Fact>&, std::size_t) {});
        left.clear();
        for (const auto& open : tries) {
            if (open.proof.status == Proof::Status::Proved)
                facts[*open.fact].hop = hop;
            else
                left.push_back(*open.fact);
        }
        if (left.size() < tries.size()) continue;
        // Stuck. One that fails even given all others shows best what is missing.
        for (const auto& open : attempt([&](std::vector<Fact>& some, std::size_t fact) {
                 for (std::size_t i = lemmas_.size(); i < some.size(); ++i) some[i].hop += i != fact;
             }))
            if (open.proof.status == Proof::Status::Refuted) return open;
        for (auto open : tries) {
            open.withinCycle = true;
            if (open.proof.status == Proof::Status::Refuted) return open;
        }
        return tries.front();
    }
    return std::nullopt;
}

bool Engine::exclude(const Open& open, std::vector<Spurious>& group, int length) {
    const bool output = open.fact && !open.facts[*open.fact].output;
    const auto nets = interface_.nets(output);
    // Parts of a port that never change in the real traces do not in the
    // counterexample either, if there is such a one.
    auto frozen = constantSignals();
    const auto refute = [&](const std::vector<int>& freed) {
        std::vector<std::string> cuts;
        for (const int i : freed) cuts.push_back(nets[i]);
        return checker_.refute(open.fact ? obligation(open.facts, *open.fact, cuts, frozen)
                                         : goal(open.facts, cuts, frozen),
                               length);
    };
    std::optional<mus::CausalCut> cut;
    for (bool first = true; !cut && (first || !frozen.empty()); first = false) {
        if (!first) frozen.clear();
        // Whole ports are cut. Most counterexamples need a single one free; if not,
        // the widest are given up first.
        std::vector<std::future<std::optional<std::string>>> single;
        for (std::size_t i = 0; i < nets.size(); ++i)
            single.push_back(std::async(std::launch::async, refute,
                                        std::vector<int>{static_cast<int>(i)}));
        for (std::size_t i = 0; i < nets.size(); ++i)
            if (auto waveform = single[i].get(); waveform && !cut)
                cut = mus::CausalCut{{static_cast<int>(i)}, *waveform};
        if (!cut) {
            std::vector<int> widths(nets.size());
            for (const auto& signal : interface_.signals)
                if (signal.output == output)
                    widths[std::find(nets.begin(), nets.end(), interface_.net(signal)) -
                           nets.begin()] += signal.width;
            std::vector<int> order(nets.size());
            std::iota(order.begin(), order.end(), 0);
            std::stable_sort(order.begin(), order.end(),
                             [&](int x, int y) { return widths[x] > widths[y]; });
            cut = mus::minimalCausalCut(order, refute);
        }
    }
    if (!cut) return false;
    Spurious negative{read(cut->counterexample), {}};
    if (negative.trace.empty()) return false;
    std::string names;
    for (std::size_t i = 0; i < interface_.signals.size(); ++i)
        for (const int n : cut->signals)
            if (nets[n] == interface_.net(interface_.signals[i])) {
                negative.freed.push_back(static_cast<int>(i));
                names += " " + interface_.signals[i].name;
                if (outcome_.negatives == 0) outcome_.causal.push_back(interface_.signals[i].name);
            }
    ++outcome_.negatives;
    log_("  causal cut:" + names);

    // Counterexamples share a cause more often than not, and only several of
    // them show it. But they may have several causes, so one fact for all must be
    // about as simple as the simplest for the new one alone.
    group.push_back(negative);
    Candidate alone;
    alone.fact.output = output;
    alone.negatives = {negative};
    alone.lemma = true;
    if (relearn(alone)) {
        const int most = alone.size + options_.extraSize;
        if (group.size() > 1) {
            Candidate joint;
            joint.fact.output = output;
            joint.negatives = group;
            joint.lemma = true;
            if (relearn(joint, most - 2) && learnLemmas(joint, most)) return true;
            group = {negative};
        }
        if (learnLemmas(alone, most)) return true;
    }
    group.clear();
    if (open.withinCycle && negative.trace.size() > 1) {
        // The other conjectures are too late by a cycle: one that shows a cycle
        // earlier what goes wrong is enough.
        auto shorter = negative;
        shorter.trace.pop_back();
        if (conjecture(output, shorter)) return true;
    }
    return conjecture(output, negative);
}

Proof Engine::proveFact(std::vector<Fact>& facts, std::size_t index, bool foreign,
                        int seconds) const {
    auto& fact = facts[index];
    fact.cuts = interface_.nets(!fact.output);
    Proof proof;
    if (foreign && !fact.output && !foreign_.empty()) {
        auto cuts = fact.cuts;
        cuts.insert(cuts.end(), foreign_.begin(), foreign_.end());
        proof = checker_.prove(obligation(facts, index, cuts), options_.bound, seconds);
        if (proof.status == Proof::Status::Proved) fact.cuts = std::move(cuts);
    }
    if (proof.status != Proof::Status::Proved)
        proof = checker_.prove(obligation(facts, index, fact.cuts), options_.bound, seconds);
    fact.depth = proof.depth;
    return proof;
}

void Engine::shrink(const std::vector<Fact>& facts) {
    constexpr std::size_t kGoal = static_cast<std::size_t>(-1);
    using Set = std::set<std::size_t>;
    const auto pick = [&](const Set& set) {
        std::vector<Fact> some;
        for (const auto i : set) some.push_back(facts[i]);
        return some;
    };
    // Conjectures first, as they were needed; lemmas about data last, as they
    // are hard on the proofs; else the simplest first.
    std::vector<std::size_t> order;
    for (std::size_t i = 0; i < facts.size(); ++i) order.push_back(i);
    std::stable_sort(order.begin(), order.end(), [&](std::size_t x, std::size_t y) {
        const auto rank = [&](std::size_t i) {
            return std::make_tuple(i < lemmas_.size(), readsData(facts[i]), size(facts[i]));
        };
        return rank(x) < rank(y);
    });

    // Which facts prove the goal, which prove those, and so on. For each
    // question: the shortest prefix of the order that is enough ends in a fact
    // that is needed; then the same before that one.
    const int seconds = 2 * options_.quickSeconds;
    Set needed;
    std::vector<std::size_t> questions = {kGoal};
    while (!questions.empty()) {
        const std::size_t question = questions.back();
        questions.pop_back();
        const auto enough = [&](std::size_t prefix) {
            auto set = needed;
            set.insert(order.begin(), order.begin() + static_cast<std::ptrdiff_t>(prefix));
            if (question != kGoal) set.insert(question);
            auto some = pick(set);
            const auto proof =
                question == kGoal
                    ? checker_.prove(goal(some, interface_.nets(false)), options_.bound, seconds)
                    : proveFact(some,
                                static_cast<std::size_t>(
                                    std::distance(set.begin(), set.find(question))),
                                false, seconds);
            return proof.status == Proof::Status::Proved;
        };
        for (std::size_t limit = order.size();;) {
            std::size_t low = 0, high = limit;  // enough(high), as far as known
            while (low < high) {
                const auto step = std::max<std::size_t>(
                    1, (high - low) / static_cast<std::size_t>(options_.jobs));
                std::vector<std::size_t> lengths;
                for (std::size_t n = low; n < high; n += step) lengths.push_back(n);
                std::vector<char> yes(lengths.size());
                parallel(options_.jobs, lengths.size(),
                         [&](std::size_t i) { yes[i] = enough(lengths[i]); });
                const auto first =
                    static_cast<std::size_t>(std::find(yes.begin(), yes.end(), 1) - yes.begin());
                if (first < lengths.size()) high = lengths[first];
                low = first == 0 ? high : lengths[first - 1] + 1;
            }
            if (high == 0) break;
            limit = high - 1;
            const std::size_t fact = order[limit];
            if (needed.insert(fact).second) questions.push_back(fact);
        }
    }

    const auto proves = [&](std::vector<Fact> some) {
        std::vector<Proof> proofs(some.size() + 1);
        auto proved = some;
        parallel(options_.jobs, proofs.size(), [&](std::size_t i) {
            if (i == some.size()) {
                proofs[i] = checker_.prove(goal(some, interface_.nets(false)), options_.bound);
                return;
            }
            auto own = some;
            proofs[i] = proveFact(own, i, true);
            proved[i] = own[i];
        });
        for (const auto& proof : proofs)
            if (proof.status != Proof::Status::Proved) return false;
        outcome_.goalDepth = proofs.back().depth;
        outcome_.facts = std::move(proved);
        return true;
    };
    if (!proves(pick(needed))) {
        outcome_.reason = "the contract could not be proved again";
        return;
    }
    outcome_.status = Outcome::Status::Proved;
    // The control: without any one of them the proof must fail.
    for (std::size_t i = 0; i < outcome_.facts.size();) {
        auto fewer = outcome_.facts;
        fewer.erase(fewer.begin() + static_cast<std::ptrdiff_t>(i));
        i = proves(std::move(fewer)) ? 0 : i + 1;
    }
    // Any numbers in the same order do for the hops.
    std::set<int> hops;
    for (const auto& fact : outcome_.facts) hops.insert(fact.hop);
    for (auto& fact : outcome_.facts)
        fact.hop = static_cast<int>(std::distance(hops.begin(), hops.find(fact.hop)));
}

Outcome Engine::run(const std::string& goalName, std::vector<Trace> simulated) {
    goal_ = goalName;
    real_ = std::move(simulated);
    outcome_ = {};
    outcome_.interfaceSignals = static_cast<int>(interface_.signals.size());
    const auto refuted = [&](std::optional<std::string> real) {
        if (!real) return false;
        outcome_.status = Outcome::Status::Refuted;
        outcome_.reason.clear();
        outcome_.counterexample = std::move(*real);
        return true;
    };
    const Question whole{{}, goal_, {}};
    const auto dead = [&](int cycles) {
        outcome_.status = Outcome::Status::Unknown;
        outcome_.reason = "no run of " + std::to_string(cycles) +
                          " cycles was found that the reset and the design's assumptions allow; "
                          "a proof would say nothing";
    };
    auto alive = std::async(std::launch::async, [&] { return checker_.hasRun(options_.bound); });
    if (refuted(checker_.refute(whole, options_.bound))) return outcome_;
    if (!alive.get().value_or(false)) {
        dead(options_.bound);
        return outcome_;
    }
    outcome_.run = options_.bound;
    search();
    // An assumption may be broken for the first time later than that.
    for (int i = 0; i < 4 && options_.assumes && outcome_.status == Outcome::Status::Proved; ++i) {
        const int longer = 2 * std::max(outcome_.run, 1);
        const auto longerRun = checker_.hasRun(longer, options_.quickSeconds);
        if (!longerRun) break;
        if (*longerRun) outcome_.run = longer;
        else dead(longer);
    }
    // The goal may just fail later than the first search went.
    if (outcome_.status == Outcome::Status::Unknown)
        refuted(checker_.refuteFrom(whole, 2 * std::max(options_.bound, 1)));
    return outcome_;
}

void Engine::search() {
    std::map<std::optional<std::size_t>, std::vector<Spurious>> groups;
    while (outcome_.rounds < options_.maxRounds) {
        const auto reality = askReality(options_.bound);
        if (reality == Reality::Learned) continue;
        if (reality == Reality::Stuck) {
            outcome_.reason = "no fact of the allowed size tells a counterexample from the real traces";
            return;
        }
        auto all = facts();
        const auto open = proveAll(all);
        if (!open) {
            shrink(all);
            return;
        }
        const std::string what =
            open->fact ? "conjecture " + std::to_string(*open->fact - lemmas_.size()) : "the goal";
        if (open->proof.status == Proof::Status::Unknown) {
            outcome_.reason = "no verdict on " + what;
            return;
        }
        const int length = static_cast<int>(read(open->proof.counterexample).size()) + 2;
        log_(what + " fails in cycle " + std::to_string(length - 2));
        // A conjecture may be wrong later than the real design was searched.
        if (open->fact && length > options_.bound && askReality(length) == Reality::Learned)
            continue;
        std::optional<std::size_t> key;
        if (open->fact) key = *open->fact - lemmas_.size();
        const auto before = facts();
        if (!exclude(*open, groups[key], length)) {
            outcome_.reason = "no fact of the allowed size rules out a counterexample to " + what;
            return;
        }
        const auto after = facts();
        if (open->withinCycle &&
            std::equal(before.begin(), before.end(), after.begin(), after.end(), [&](const Fact& x, const Fact& y) {
                return x.output == y.output && text(interface_, x) == text(interface_, y);
            })) {
            // It rests on another one that rests on it, both within a cycle.
            log_("  " + what + " is dropped");
            open_.insert(text(interface_, conjectures_[*key].fact));
            conjectures_.erase(conjectures_.begin() + static_cast<std::ptrdiff_t>(*key));
            groups.clear();
        }
    }
    outcome_.reason = "too many rounds";
}

}  // namespace ag
}  // namespace smart
