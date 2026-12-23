#include "VcdTraceReader.h"

#include "VCDFileParser.hpp"

#include <algorithm>
#include <mutex>
#include <stdexcept>

namespace smart {
namespace automaton {

struct VcdTraceReader::Net {
    std::string name;
    int width;
    VCDSignalValues* values;  // by increasing time; owned by the file
};

namespace {

VCDBit bitAt(VCDValue* value, int index) {
    if (value == nullptr) return VCDBit::VCD_X;
    if (value->get_type() == VCDValueType::VCD_SCALAR)
        return index == 0 ? value->get_value_bit() : VCDBit::VCD_0;
    if (value->get_type() != VCDValueType::VCD_VECTOR) return VCDBit::VCD_X;
    const auto& bits = *value->get_value_vector();  // high bit first
    const int size = static_cast<int>(bits.size());
    if (index < size) return bits[size - 1 - index];
    // A shortened value extends with 0, or with its first bit if unknown.
    return size == 0 || bits.front() == VCDBit::VCD_1 ? VCDBit::VCD_0 : bits.front();
}

// The value of a net at each of some increasing times.
std::vector<VCDValue*> valuesAt(const VCDSignalValues& changes, const std::vector<VCDTime>& times) {
    std::vector<VCDValue*> result;
    result.reserve(times.size());
    std::size_t next = 0;
    VCDValue* current = nullptr;
    for (const VCDTime time : times) {
        for (; next < changes.size() && changes[next]->time <= time; ++next)
            current = changes[next]->value;
        result.push_back(current);
    }
    return result;
}

}  // namespace

VcdTraceReader::VcdTraceReader(const std::string& path) {
    static std::mutex parsing;  // the generated scanner is not reentrant
    const std::lock_guard<std::mutex> lock(parsing);
    VCDFileParser parser;
    file_.reset(parser.parse_file(path));
    if (!file_) throw std::runtime_error("cannot parse trace " + path);
    for (const VCDScope* scope : *file_->get_scopes()) {
        std::string prefix;
        for (const VCDScope* at = scope; at != nullptr && at->type != VCD_SCOPE_ROOT; at = at->parent) {
            const bool atRoot = at->parent == nullptr || at->parent->type == VCD_SCOPE_ROOT;
            if (atRoot && (at->name == "TOP" || at->name == "tb")) continue;  // the harness
            prefix = at->name + "." + prefix;
        }
        for (const VCDSignal* signal : scope->signals)
            nets_.push_back({prefix + signal->reference, static_cast<int>(signal->size),
                             file_->get_signal_values(signal->hash)});
    }
    std::stable_sort(nets_.begin(), nets_.end(),
                     [](const Net& a, const Net& b) { return a.name < b.name; });
}

VcdTraceReader::~VcdTraceReader() = default;

const VcdTraceReader::Net& VcdTraceReader::find(const std::string& net) const {
    const auto found = std::lower_bound(nets_.begin(), nets_.end(), net,
                                        [](const Net& a, const std::string& b) { return a.name < b; });
    if (found == nets_.end() || found->name != net || found->values == nullptr)
        throw std::runtime_error("the trace has no net '" + net + "'");
    return *found;
}

bool VcdTraceReader::has(const std::string& net) const {
    return std::any_of(nets_.begin(), nets_.end(), [&](const Net& n) { return n.name == net; });
}

std::vector<Step> VcdTraceReader::read(const std::vector<VcdSlice>& slices,
                                       const VcdSampling& sampling) const {
    std::vector<VCDTime> times = *file_->get_timestamps();
    if (!sampling.clock.empty()) {
        const auto clock = valuesAt(*find(sampling.clock).values, times);
        std::vector<VCDTime> before;
        for (std::size_t i = 1; i < times.size(); ++i)
            if (bitAt(clock[i], 0) == VCDBit::VCD_1 && bitAt(clock[i - 1], 0) == VCDBit::VCD_0)
                before.push_back(times[i - 1]);
        times = std::move(before);
    }
    if (!sampling.reset.empty()) {
        const auto reset = valuesAt(*find(sampling.reset).values, times);
        const auto released = sampling.resetActiveHigh ? VCDBit::VCD_0 : VCDBit::VCD_1;
        std::size_t begin = 0;
        while (begin < times.size() && bitAt(reset[begin], 0) != released) ++begin;
        std::size_t end = begin;
        while (end < times.size() && bitAt(reset[end], 0) == released) ++end;
        times = {times.begin() + static_cast<std::ptrdiff_t>(begin),
                 times.begin() + static_cast<std::ptrdiff_t>(end)};
    }

    std::vector<Step> steps(times.size());
    for (const auto& slice : slices) {
        const auto& net = find(slice.net);
        if (slice.width < 1 || slice.lsb < 0 || slice.lsb + slice.width > net.width)
            throw std::runtime_error("bits " + std::to_string(slice.lsb) + " to " +
                                     std::to_string(slice.lsb + slice.width - 1) + " are not in '" +
                                     slice.net + "' of " + std::to_string(net.width) + " bits");
        const auto values = valuesAt(*net.values, times);
        for (std::size_t t = 0; t < steps.size(); ++t) {
            Step limbs(limbCount(slice.width));
            for (int i = 0; i < slice.width; ++i) {
                const auto bit = bitAt(values[t], slice.lsb + i);
                if (bit == VCDBit::VCD_1) limbs[i / 64] |= std::uint64_t{1} << (i % 64);
                else if (bit != VCDBit::VCD_0) { steps.resize(t); break; }
            }
            if (t < steps.size()) steps[t].insert(steps[t].end(), limbs.begin(), limbs.end());
        }
    }
    return steps;
}

}  // namespace automaton
}  // namespace smart
