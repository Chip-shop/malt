#include "TraceSet.h"

#include <stdexcept>

namespace smart {
namespace automaton {

TraceSet::TraceSet(std::vector<InterfaceSignal> signals) : signals_(std::move(signals)) {
    for (const auto& signal : signals_) {
        if (signal.width <= 0)
            throw std::invalid_argument("signal '" + signal.name + "' has no width");
        offsets_.push_back(static_cast<int>(columns_.size()));
        columns_.resize(columns_.size() + limbCount(signal.width));
    }
}

void TraceSet::add(bool positive, const std::vector<Step>& steps) {
    if (steps.empty()) throw std::invalid_argument("a trace needs at least one cycle");
    for (const auto& step : steps) {
        if (step.size() != columns_.size())
            throw std::invalid_argument("a cycle needs one value per signal limb");
        for (std::size_t s = 0; s < signals_.size(); ++s) {
            const int spare = signals_[s].width % 64;
            if (spare != 0 && step[offsets_[s] + limbCount(signals_[s].width) - 1] >> spare)
                throw std::invalid_argument("a value does not fit signal '" +
                                            signals_[s].name + "'");
        }
    }
    traces_.push_back({positive, stepCount(), stepCount() + steps.size()});
    for (const auto& step : steps) {
        first_.push_back(&step == &steps.front());
        positive_.push_back(positive);
        for (std::size_t limb = 0; limb < step.size(); ++limb)
            columns_[limb].push_back(step[limb]);
    }
}

std::vector<Step> TraceSet::steps(const Trace& trace) const {
    std::vector<Step> result(trace.end - trace.begin);
    for (std::size_t t = 0; t < result.size(); ++t)
        for (const auto& column : columns_) result[t].push_back(column[trace.begin + t]);
    return result;
}

}  // namespace automaton
}  // namespace smart
