#include "Trace.h"
#include <algorithm>
#include <cctype>
#include <iostream>
#include <memory>
#include <set>
#include <stdexcept>
#include <string>

namespace {

bool isStrictlyOne(VCDValue* val) {
    if (val == nullptr) return false;
    if (val->get_type() == VCDValueType::VCD_SCALAR) {
        return val->get_value_bit() == VCDBit::VCD_1;
    }
    if (val->get_type() == VCDValueType::VCD_VECTOR) {
        const auto* vec = val->get_value_vector();
        if (vec == nullptr || vec->empty()) return false;
        // 1-bit vector or multi-bit: strictly equal to 1'b1 (all leading bits 0, LSB 1).
        for (std::size_t i = 0; i + 1 < vec->size(); ++i) {
            if ((*vec)[i] != VCDBit::VCD_0) return false;
        }
        return vec->back() == VCDBit::VCD_1;
    }
    return false;
}

bool isScopeUnder(const VCDScope* scope, const VCDScope* root) {
    if (root == nullptr) return false;
    for (const VCDScope* cur = scope; cur != nullptr && cur->type != VCD_SCOPE_ROOT;
         cur = cur->parent) {
        if (cur == root) return true;
    }
    return false;
}

int scopeDepth(const VCDScope* scope) {
    int depth = 0;
    for (const VCDScope* cur = scope; cur != nullptr && cur->type != VCD_SCOPE_ROOT;
         cur = cur->parent) {
        ++depth;
    }
    return depth;
}

bool isSimulatorWrapperScope(const VCDScope* scope) {
    if (scope == nullptr || scope->type == VCD_SCOPE_ROOT) return false;
    const bool atRoot = (scope->parent == nullptr || scope->parent->type == VCD_SCOPE_ROOT);
    return atRoot && (scope->name == "TOP" || scope->name == "tb");
}

// Locate the top-level DUT scope in the VCD (e.g. `TOP.top` or `tb.top` or
// `top`), independent of which child `--module` (`exactScope`) is being mined.
// Both the harness sampling clock and unified M2 assume monitors are rooted at
// this top-level DUT scope so Trace and Fuzz always agree.
const VCDScope* findTopDutScope(
    VCDFile* vcdFile,
    const std::string& topScope,
    const std::string& exactScope,
    const std::string& hierarchyRoot,
    const std::map<const VCDScope*, std::pair<std::string, std::string>>& naming) {
    std::string targetTop = topScope;
    if (targetTop.empty() && !exactScope.empty()) {
        const auto dot = exactScope.find('.');
        targetTop = (dot == std::string::npos) ? exactScope : exactScope.substr(0, dot);
    }
    if (targetTop.empty() && !hierarchyRoot.empty()) {
        targetTop = hierarchyRoot;
    }

    if (!targetTop.empty()) {
        const VCDScope* best = nullptr;
        int bestDepth = 1000000;
        for (const VCDScope* scope : *vcdFile->get_scopes()) {
            if (scope == nullptr || scope->type == VCD_SCOPE_ROOT) continue;
            if (scope->name != targetTop) continue;
            const int d = scopeDepth(scope);
            if (d < bestDepth) {
                bestDepth = d;
                best = scope;
            }
        }
        if (best != nullptr) return best;
    }

    // Fallback when no topScope/exactScope/hierarchyRoot was provided:
    // pick the shallowest non-wrapper scope (e.g. `top` under `TOP` or `tb`).
    const VCDScope* best = nullptr;
    int bestDepth = 1000000;
    for (const VCDScope* scope : *vcdFile->get_scopes()) {
        if (scope == nullptr || scope->type == VCD_SCOPE_ROOT) continue;
        if (isSimulatorWrapperScope(scope)) continue;
        const int d = scopeDepth(scope);
        if (d < bestDepth) {
            bestDepth = d;
            best = scope;
        }
    }
    if (best != nullptr) return best;
    if (!naming.empty()) return naming.begin()->first;
    return nullptr;
}

const VCDSignal* findExactClockInScope(const VCDScope* scope, const std::string& clockName) {
    if (scope == nullptr || clockName.empty()) return nullptr;
    for (VCDSignal* sig : scope->signals) {
        if (sig != nullptr && sig->size == 1 && sig->reference == clockName) {
            return sig;
        }
    }
    return nullptr;
}

}  // namespace

std::mutex Trace::VCDFileParserMutex;

bool Trace::isAssumeMonitorSignal(const std::string& name) {
    if (name == "__smart_assume_ok") return true;
    static const std::string kPrefix = "__smart_assume_site_";
    if (name.rfind(kPrefix, 0) == 0 && name.size() > kPrefix.size()) {
        return std::all_of(name.begin() + static_cast<std::ptrdiff_t>(kPrefix.size()),
                           name.end(),
                           [](unsigned char c) { return std::isdigit(c) != 0; });
    }
    return false;
}

bool Trace::isExcludedInternalSignal(const std::string& rawName,
                                     const std::set<std::string>& declaredSignals,
                                     const std::string& qualifiedName) {
    if (isAssumeMonitorSignal(rawName)) return true;
    if (!declaredSignals.empty()) {
        const std::string& key = qualifiedName.empty() ? rawName : qualifiedName;
        if (declaredSignals.count(key) > 0) return false;
    }
    // Exclude undeclared Verilator internal `__V*` signals that may appear
    // when `--trace-underscore` is enabled for M2 monitor tracing.
    // When `declaredSignals` is provided, any undeclared `__V*` is excluded;
    // otherwise only Verilator's `__V[a-z_]*` naming convention (e.g.
    // `__Vcellinp__*`, `__Vclklast__*`, `__Vtrigprevexpr_*`) is excluded so
    // real user RTL signals like `__VALUE` are preserved.
    if (rawName.rfind("__V", 0) == 0 && rawName.size() > 3) {
        if (!declaredSignals.empty()) return true;
        const unsigned char c = static_cast<unsigned char>(rawName[3]);
        if (std::islower(c) != 0 || c == '_') return true;
    }
    return false;
}

Trace::Trace() 
{
    traceType = TraceType::UNKNOWN;
    vcdPath = "";
    smtPath = "";
}

Trace::Trace(TraceType type, std::string path, std::string root, std::string scope,
             std::string clock, std::string top, std::set<std::string> declared,
             SamplePoint sample)
    : traceType(type),
      hierarchyRoot(std::move(root)),
      exactScope(std::move(scope)),
      clockName(std::move(clock)),
      topScope(std::move(top)),
      declaredSignals(std::move(declared)),
      samplePoint(sample)
{
    if (type == TraceType::SIM) vcdPath = path;
    else if (type == TraceType::SMT) smtPath = path;
    else return;

    if (path.empty()) return;
    printDebug("Start to parse the vcd file in: " + path + "\n", 1);
    std::lock_guard<std::mutex> lock(VCDFileParserMutex);
    VCDFileParser parser;
    std::unique_ptr<VCDFile> file(parser.parse_file(path));
    if (!file)
        throw std::runtime_error("cannot parse trace " + path);
    readVCDFile(file.get());
    printDebug("Trace Gathered Successfully\n", 1);
}

Trace::~Trace(){
    printDebug("Trace Destructor called\n",1);
    for(auto &signal : signals_map){
        for(auto &value : *signal.second){
            delete value;
        }
        delete signal.second;
    }
    for(auto &state : states){
        delete state;
    }
}

std::vector<Value*>* Trace::getSignalValue(Signal s){
    
    if(signals_map.find(s) != signals_map.end()){
        return signals_map[s];
    }
    else{
        //if the signal is not found, we return an unknown value
        std::vector<Value*>* values = new std::vector<Value*>();
        for (int i =0; i<valueLength; i++){
            Value* value = new Value();
            values->push_back(value);
        }
        return values;
    }
}

std::vector<std::vector<Value*>>* Trace::getConstraints(std::vector<Signal>* signals){
    printDebug("Run Trace::getConstraints",2);
    std::vector<std::vector<Value*>>* constraints = new std::vector<std::vector<Value*>>();
    for(Signal s : *signals){
        std::vector<Value*>* values = getSignalValue(s);
        constraints->push_back(*values);
    }
    printDebug("Get Constraints Done",2);
    return constraints;
}

std::vector<Signal>* Trace::getAllSignals(){
    std::vector<Signal>* signals = new std::vector<Signal>();
    for(auto &signal : signals_map){
        Signal signalCopy = signal.first;
        signals->push_back(signalCopy);
    }
    return signals;
}

std::vector<Signal>* Trace::getAllSignals(std::string moduleName){
    std::vector<Signal>* signals = new std::vector<Signal>();
    for(auto &signal : signals_map){
        if(signal.first.moduleName == moduleName){
            Signal signalCopy = signal.first;
            signals->push_back(signalCopy);
        }
    }
    if(signals->size() == 0){
        print("We do not have any signals for the module: "+moduleName);
    }
    assert(signals->size() != 0);
    return signals;
}

std::string Trace::getPath(){
    if(traceType == TraceType::SIM){
        return vcdPath;
    }
    else if(traceType == TraceType::SMT){
        return smtPath;
    }
    else{
        return "";
    }
}

bool Trace::checkStateExist(State* state){
    for(auto &s : states){
        if(s->toString() == state->toString()){
            return true;
        }
    }
    return false;
}

void Trace::readVCDFile(VCDFile* vcdFile){
    if(vcdFile == nullptr){
        std::cout<<"No VCD file to read"<<std::endl;
        return;
    }

    std::vector<VCDTime>* allTimestamps = vcdFile->get_timestamps();
    const auto naming = scopeNaming(vcdFile);
    const VCDScope* topDutScope =
        findTopDutScope(vcdFile, topScope, exactScope, hierarchyRoot, naming);

    // Step 1: Establish the cycle-tick sampling contract for SIM traces.
    // Rising-edge filtering is applied ONLY when an explicit top-level harness
    // sampling clock (`clockName`) is configured, and ONLY using that exact
    // signal on the top-level DUT scope (never guessing an internal wire named
    // `clk` on a combinational top and never sampling an inverted child clock).
    // Combinational tops (`clockName.empty()`), single-edge VCDs, and SMT
    // counterexample traces keep every timestamp.
    std::vector<VCDTime> sampledTimes;
    std::vector<VCDTime> preEdgeTimes;  // PreEdge only: per tick, the time before it
    if (allTimestamps != nullptr) {
        if (traceType == TraceType::SIM && !clockName.empty()) {
            const VCDSignal* clkSig = findExactClockInScope(topDutScope, clockName);
            if (clkSig != nullptr) {
                bool hasLow = false;
                bool hasHigh = false;
                for (VCDTime time : *allTimestamps) {
                    if (isStrictlyOne(vcdFile->get_signal_value_at(clkSig->hash, time)))
                        hasHigh = true;
                    else
                        hasLow = true;
                }
                if (hasLow && hasHigh) {
                    bool prevHigh = false;
                    for (std::size_t idx = 0; idx < allTimestamps->size(); ++idx) {
                        const VCDTime time = (*allTimestamps)[idx];
                        const bool curHigh =
                            isStrictlyOne(vcdFile->get_signal_value_at(clkSig->hash, time));
                        // A trace that opens on a high clock has no values
                        // from before that edge.
                        const bool hasSample = samplePoint == SamplePoint::PostEdge || idx > 0;
                        if (curHigh && !prevHigh && hasSample) {
                            sampledTimes.push_back(time);
                            if (samplePoint == SamplePoint::PreEdge)
                                preEdgeTimes.push_back((*allTimestamps)[idx - 1]);
                        }
                        prevHigh = curHigh;
                    }
                } else if (hasHigh) {
                    sampledTimes = *allTimestamps;
                } else {
                    // Top clock never reached 1 in this trace -> 0 settled rising edges.
                    sampledTimes.clear();
                }
            } else {
                sampledTimes = *allTimestamps;
            }
        } else {
            sampledTimes = *allTimestamps;
        }
    }

    totalCycles = static_cast<int>(sampledTimes.size());
    validCycles = totalCycles;
    assumeViolated = false;

    // Step 2: Apply the unified M2 valid-prefix cutoff on SIM traces.
    // Always collect ALL `__smart_assume_ok` monitors starting from the
    // top-level DUT scope and its full subtree (matching Harness/Verilator),
    // regardless of which child `--module` is being mined.
    if (traceType == TraceType::SIM && !sampledTimes.empty() && topDutScope != nullptr) {
        std::vector<const VCDSignal*> monitorSigs;
        for (VCDScope* scope : *vcdFile->get_scopes()) {
            if (!isScopeUnder(scope, topDutScope)) continue;
            for (VCDSignal* sig : scope->signals) {
                if (sig != nullptr && sig->reference == "__smart_assume_ok") {
                    monitorSigs.push_back(sig);
                }
            }
        }

        if (!monitorSigs.empty()) {
            for (std::size_t k = 0; k < sampledTimes.size(); ++k) {
                const VCDTime time = sampledTimes[k];
                bool allOk = true;
                for (const VCDSignal* mon : monitorSigs) {
                    if (!isStrictlyOne(vcdFile->get_signal_value_at(mon->hash, time))) {
                        allOk = false;
                        break;
                    }
                }
                if (!allOk) {
                    assumeViolated = true;
                    validCycles = static_cast<int>(k);
                    sampledTimes.resize(k);
                    break;
                }
            }
        }
    }

    // An immediate assume reports a cycle's violation after that cycle's edge,
    // so the cutoff above reads the ticks themselves in either mode.
    if (!preEdgeTimes.empty()) {
        preEdgeTimes.resize(sampledTimes.size());
        sampledTimes = std::move(preEdgeTimes);
    }

    valueLength = static_cast<int>(sampledTimes.size());

    const auto shouldExclude = [&](const std::string& rawRef, const std::string& qualName) {
        // Never apply Verilator's `__V*` internal-signal filter to SMT
        // counterexamples (EBMC emits only real design signals).
        if (traceType == TraceType::SMT) return isAssumeMonitorSignal(rawRef);
        return isExcludedInternalSignal(rawRef, declaredSignals, qualName);
    };

    // Step 3: Populate signals_map (excluding M2 monitor and undeclared
    // Verilator __V* internal signals on SIM traces) over the valid-prefix
    // cycle ticks. Even if sampledTimes is empty (cycle-0 assume violation),
    // every design signal key is still registered with an empty vector so
    // getAllSignals() never crashes.
    for(VCDScope* scope : *vcdFile -> get_scopes()){
        const auto found = naming.find(scope);
        if(found == naming.end()) continue;
        const auto& named = found->second;
        for(VCDSignal* signal : scope -> signals){
            const std::string qualName =
                named.second.empty() ? signal->reference
                                     : named.second + "." + signal->reference;
            if (shouldExclude(signal->reference, qualName)) continue;

            Signal s = createSignal(signal,named.first,named.second);

            std::vector<Value*>* values = new std::vector<Value*>();
            
            for(VCDTime time : sampledTimes){
                VCDValue* val = vcdFile -> get_signal_value_at(signal -> hash, time);
                if(val == nullptr){
                    if(traceType==TraceType::SMT){
                        Value* value = Value::makeXValue(s.type,s.lindex - s.rindex + 1);
                        printDebug("Unknown Signal: "+s.name+" has length: "+std::to_string(s.lindex - s.rindex + 1),3);
                        values->push_back(value);
                    }
                    else{
                        Value* value = Value::makeXValue(s.type,s.lindex - s.rindex + 1);
                        values->push_back(value);
                    }
                }
                else{
                    Value* value = new Value(val, s.lindex - s.rindex + 1);
                    values->push_back(value);
                }
            }
            signals_map[s] = values;
            valueLength = static_cast<int>(values->size());
        }
    }

    for(VCDTime time: sampledTimes){
        printDebug("VCD Time: "+std::to_string(time),3);
        State* state = new State();
        for(VCDScope* scope: *vcdFile->get_scopes()){
            const auto found = naming.find(scope);
            if(found == naming.end()) continue;
            const auto& named = found->second;
            for(VCDSignal* signal: scope->signals){
                const std::string qualName =
                    named.second.empty() ? signal->reference
                                         : named.second + "." + signal->reference;
                if (shouldExclude(signal->reference, qualName)) continue;
                Signal s = createSignal(signal,named.first,named.second);
                VCDValue* val = vcdFile->get_signal_value_at(signal->hash,time);
                if(val == nullptr){
                    Value* value = Value::makeXValue(s.type,s.lindex - s.rindex + 1);
                    state->addValue(s,value);
                }
                else{
                    Value* value = new Value(val, s.lindex - s.rindex + 1);
                    state->addValue(s,value);
                }
            }
        }
        states.push_back(state);
    }
}

// Which module a scope's signals are attributed to, and what instance path
// their names carry.
//
// Without a hierarchy root every scope answers for itself: moduleName is the
// scope's own leaf name and names are bare, which is what
// getAllSignals(moduleName) has always filtered on.
//
// With a root, the root scope and everything below it answer for the ROOT, and
// a descendant's signals are prefixed with the instance path that reaches them
// (top.U0.count -> "U0.count"). That is both a unique key — full paths cannot
// collide the way leaf names can — and the Verilog hierarchical reference the
// assertion is finally written with, so nothing has to be translated later.
// Scopes outside the root's subtree (the Verilator testbench wrapper `TOP`
// sits above it) keep the flat naming and so stay out of the candidate set.
std::map<const VCDScope*,std::pair<std::string,std::string>>
Trace::scopeNaming(VCDFile* vcdFile) const {
    std::map<const VCDScope*,std::pair<std::string,std::string>> naming;
    if (!exactScope.empty()) {
        const auto suffix = "." + exactScope;
        for (const auto* scope : *vcdFile->get_scopes()) {
            std::string path;
            for (const auto* parent = scope; parent && parent->type != VCD_SCOPE_ROOT;
                 parent = parent->parent)
                path = path.empty() ? parent->name : parent->name + "." + path;

            if (path == exactScope || (path.size() > suffix.size() &&
                path.compare(path.size() - suffix.size(), suffix.size(), suffix) == 0))
                naming.emplace(scope, std::make_pair(exactScope, ""));
        }
        if (naming.size() != 1)
            throw std::runtime_error("expected one trace scope for '" + exactScope + "'");
        return naming;
    }
    for(VCDScope* scope : *vcdFile->get_scopes()){
        std::pair<std::string,std::string> named{scope->name, ""};
        if(!hierarchyRoot.empty()){
            // Walk up to the nearest ancestor named like the root, building
            // the path below it as we go.
            std::string path;
            for(const VCDScope* at = scope;
                at != nullptr && at->type != VCD_SCOPE_ROOT; at = at->parent){
                if(at->name == hierarchyRoot){
                    named = {hierarchyRoot, path};
                    break;
                }
                path = path.empty() ? at->name : at->name + "." + path;
            }
        }
        naming[scope] = named;
    }
    return naming;
}

Signal Trace::createSignal(VCDSignal* vcdSignal,const std::string& moduleName,
                           const std::string& instancePath){
    Signal s;
    assert(vcdSignal!=nullptr);
    //assert(vcdSignal->scope != nullptr);
    s.moduleName = moduleName;//189
    s.type = translateSignalType(vcdSignal);
    s.name = instancePath.empty() ? vcdSignal->reference
                                  : instancePath + "." + vcdSignal->reference;
    s.lindex = vcdSignal -> lindex;
    s.rindex = vcdSignal -> rindex;
    return s;
}

SignalType Trace::translateSignalType(VCDSignal* vcdSignal){
    if(vcdSignal->type == VCD_VAR_REAL){
        return SignalType::DOUBLE;
    }
    else{
        if(vcdSignal->size==1){
            return SignalType::BOOLEAN;
        }
        else{
            return SignalType::BITS;
        }
    }
}