#include "LinearLaws.h"

#include "AutomatonToSva.h"

#include <algorithm>
#include <cmath>
#include <map>
#include <numeric>
#include <optional>

namespace smart {
namespace counter {
namespace {

using automaton::InterfaceSignal;
using automaton::TraceSet;
__extension__ using Wide = __int128;
__extension__ using UWide = unsigned __int128;

// Arithmetic modulo a prime. A law found there is written with small fractions
// and then checked over the integers, in every cycle.
constexpr std::uint64_t kPrime = (std::uint64_t{1} << 61) - 1;
constexpr std::int64_t kMaxNumerator = std::int64_t{1} << 39, kMaxDenominator = std::int64_t{1} << 20;

std::uint64_t times(std::uint64_t x, std::uint64_t y) {
    return static_cast<std::uint64_t>(static_cast<UWide>(x) * y % kPrime);
}
std::uint64_t minus(std::uint64_t x, std::uint64_t y) { return x >= y ? x - y : x + kPrime - y; }
std::uint64_t inverse(std::uint64_t x) {
    std::uint64_t result = 1;
    for (std::uint64_t power = kPrime - 2; power != 0; power >>= 1, x = times(x, x))
        if (power & 1) result = times(result, x);
    return result;
}

// n / d == x within these limits. There is at most one, as 2 * n * d < kPrime.
std::optional<std::pair<std::int64_t, std::int64_t>> fraction(std::uint64_t x) {
    std::int64_t r0 = static_cast<std::int64_t>(kPrime), r1 = static_cast<std::int64_t>(x), t0 = 0, t1 = 1;
    while (r1 > kMaxNumerator) {
        const std::int64_t q = r0 / r1;
        r0 = std::exchange(r1, r0 - q * r1);
        t0 = std::exchange(t1, t0 - q * t1);
    }
    if (std::abs(t1) > kMaxDenominator) return std::nullopt;
    return t1 < 0 ? std::make_pair(-r1, -t1) : std::make_pair(r1, t1);
}

// Rows in reduced echelon form: the pivots are the first columns that are
// independent, and every other column is the sum of row[column] * pivot.
struct Echelon {
    std::map<std::size_t, std::vector<std::uint64_t>> rows;  // by pivot

    void add(std::vector<std::uint64_t> row) {
        const auto subtract = [](std::vector<std::uint64_t>& from, std::uint64_t factor,
                                 const std::vector<std::uint64_t>& other) {
            for (std::size_t c = 0; factor != 0 && c < from.size(); ++c)
                from[c] = minus(from[c], times(factor, other[c]));
        };
        for (const auto& [pivot, other] : rows) subtract(row, row[pivot], other);
        const auto first = std::find_if(row.begin(), row.end(), [](std::uint64_t x) { return x != 0; });
        if (first == row.end()) return;
        const auto pivot = static_cast<std::size_t>(first - row.begin());
        const std::uint64_t scale = inverse(*first);
        for (auto& x : row) x = times(x, scale);
        for (auto& [other, earlier] : rows) subtract(earlier, earlier[pivot], row);
        rows.emplace(pivot, std::move(row));
    }
};

const std::vector<std::uint64_t>& column(const TraceSet& traces, std::size_t signal) {
    return traces.column(traces.limbOffset(static_cast<int>(signal)));
}

std::vector<std::size_t> positiveCycles(const TraceSet& traces) {
    std::vector<std::size_t> result;
    for (std::size_t t = 0; t < traces.stepCount(); ++t)
        if (traces.isPositive(t)) result.push_back(t);
    return result;
}

// For each signal, the last one with the same values; itself if it is too wide.
std::vector<std::size_t> representatives(const TraceSet& traces, const std::vector<std::size_t>& cycles) {
    std::vector<std::size_t> result(traces.signals().size());
    std::map<std::vector<std::uint64_t>, std::size_t> last;
    for (std::size_t s = result.size(); s-- > 0;) {
        result[s] = s;
        if (traces.signals()[s].width > 64) continue;
        std::vector<std::uint64_t> values;
        values.reserve(cycles.size());
        for (const auto t : cycles) values.push_back(column(traces, s)[t]);
        result[s] = last.emplace(std::move(values), s).first->second;
    }
    return result;
}

int bitsOf(UWide value) {
    int bits = 1;
    while (bits < 128 && value >> bits != 0) ++bits;
    return bits;
}

std::string padded(const InterfaceSignal& signal, int width) {
    const std::string operand = automaton::operandText(signal);
    return width == signal.width ? operand
                                 : "{" + std::to_string(width - signal.width) + "'d0, " + operand + "}";
}

}  // namespace

std::vector<Law> laws(const TraceSet& traces) {
    const auto cycles = positiveCycles(traces);
    std::vector<Law> result;
    if (cycles.empty()) return result;
    const auto same = representatives(traces, cycles);
    std::vector<std::size_t> signals;  // of column 1, 2, ...; column 0 is the constant
    for (std::size_t s = same.size(); s-- > 0;) {
        if (same[s] != s) result.push_back({{{s, 1}, {same[s], -1}}, 0});
        else if (traces.signals()[s].width <= 64) signals.push_back(s);
    }

    Echelon echelon;
    const auto add = [&](std::size_t cycle) {
        std::vector<std::uint64_t> row = {1};
        for (const auto s : signals) row.push_back(column(traces, s)[cycle] % kPrime);
        echelon.add(std::move(row));
    };
    // A few cycles are nearly always enough, and one that breaks a law is a new row.
    const std::size_t sample = std::min(cycles.size(), 4 * (signals.size() + 1));
    for (std::size_t i = 0; i < sample; ++i) add(cycles[i * cycles.size() / sample]);
    for (std::size_t c = 1; c <= signals.size(); ++c) {
        while (echelon.rows.count(c) == 0) {
            std::vector<std::pair<std::size_t, std::pair<std::int64_t, std::int64_t>>> parts;
            std::int64_t scale = 1;  // the least common denominator
            for (const auto& [pivot, row] : echelon.rows) {
                if (row[c] == 0) continue;
                const auto part = fraction(row[c]);
                if (part) scale = std::lcm(scale, part->second);
                if (!part || scale > kMaxDenominator) {
                    scale = 0;
                    break;
                }
                parts.push_back({pivot, *part});
            }
            if (scale == 0) break;
            Law law{{{signals[c - 1], scale}}, 0};
            for (const auto& [pivot, part] : parts) {
                const std::int64_t factor = part.first * (scale / part.second);
                if (std::abs(factor) > kMaxNumerator) scale = 0;
                if (pivot == 0) law.constant = factor;
                else law.terms.push_back({signals[pivot - 1], -factor});
            }
            if (scale == 0) break;
            const auto broken = std::find_if(cycles.begin(), cycles.end(), [&](std::size_t t) {
                Wide sum = -static_cast<Wide>(law.constant);
                for (const auto& [signal, factor] : law.terms)
                    sum += static_cast<Wide>(factor) * static_cast<Wide>(column(traces, signal)[t]);
                return sum != 0;
            });
            if (broken == cycles.end()) {
                result.push_back(std::move(law));
                break;
            }
            const auto rank = echelon.rows.size();
            add(*broken);
            if (echelon.rows.size() == rank) break;  // holds modulo the prime only
        }
    }
    return result;
}

std::string text(const Law& law, const std::vector<InterfaceSignal>& signals) {
    UWide most[2] = {0, 0};  // on either side of the ==
    const auto magnitude = [](std::int64_t x) { return static_cast<std::uint64_t>(x < 0 ? -x : x); };
    most[law.constant >= 0] += magnitude(law.constant);
    for (const auto& [signal, factor] : law.terms)
        most[factor < 0] += static_cast<UWide>(magnitude(factor)) *
                            ((static_cast<UWide>(1) << signals[signal].width) - 1);
    int width = bitsOf(std::max(most[0], most[1]));
    for (const auto& term : law.terms) width = std::max(width, signals[term.first].width);
    std::string sides[2];
    const auto append = [&](bool right, const std::string& term) {
        sides[right] += (sides[right].empty() ? "" : " + ") + term;
    };
    for (const auto& [signal, factor] : law.terms) {
        const auto scale = magnitude(factor) == 1 ? "" : automaton::numberText(width, {magnitude(factor), 0}) + " * ";
        append(factor < 0, scale + padded(signals[signal], width));
    }
    if (law.constant != 0) append(law.constant > 0, automaton::numberText(width, {magnitude(law.constant), 0}));
    for (auto& side : sides)
        if (side.empty()) side = automaton::numberText(width, {0, 0});
    return sides[0] + " == " + sides[1];
}

std::vector<std::string> factsAtEnds(const TraceSet& traces, double confidence) {
    const auto cycles = positiveCycles(traces);
    const auto same = representatives(traces, cycles);
    const auto& signals = traces.signals();
    std::vector<std::size_t> words, bits;
    for (std::size_t s = 0; s < signals.size(); ++s)
        if (same[s] == s && signals[s].width <= 64) (signals[s].width == 1 ? bits : words).push_back(s);
    const double threshold = confidence + std::log2(1.0 + 8.0 * static_cast<double>(words.size() * bits.size()));

    std::vector<std::string> result;
    for (const auto word : words) {
        const auto& values = column(traces, word);
        std::uint64_t least = ~std::uint64_t{0}, greatest = 0;
        for (const auto t : cycles) {
            least = std::min(least, values[t]);
            greatest = std::max(greatest, values[t]);
        }
        if (least >= greatest) continue;
        for (const auto end : {least, greatest}) {
            std::size_t visits[2] = {0, 0}, count[2] = {0, 0};  // away from the end, at the end
            for (const auto t : cycles) {
                const bool now = values[t] == end;
                ++count[now];
                visits[now] += traces.isFirst(t) || (values[t - 1] == end) != now;
            }
            for (const auto bit : bits) {
                std::size_t set[2] = {0, 0};
                for (const auto t : cycles) set[values[t] == end] += column(traces, bit)[t];
                for (const bool at : {true, false}) {
                    if (set[at] != 0 && set[at] != count[at]) continue;
                    const bool value = set[at] != 0;
                    const std::size_t others = value ? set[!at] : count[!at] - set[!at];  // with the same value
                    const double chance = static_cast<double>(others + 1) / static_cast<double>(count[!at] + 1);
                    if (-std::log2(chance) * static_cast<double>(visits[at]) < threshold) continue;
                    result.push_back("(" + automaton::operandText(signals[word]) + (at ? " == " : " != ") +
                                     automaton::numberText(signals[word].width, {end}) + ") |-> " +
                                     (value ? "" : "!") + automaton::operandText(signals[bit]));
                }
            }
        }
    }
    return result;
}

}  // namespace counter
}  // namespace smart
