#include "Module.h"
#include "Trace.h"
#include <algorithm>
#include <vector>
#include <filesystem>
#include <set>
namespace fs = std::filesystem;

Module::Module(std::string inputModuleName, bool inputHierarchical){
    this->moduleName = inputModuleName;
    this->hierarchical = inputHierarchical;
}

Module::~Module(){
    for (Trace* trace : traces) delete trace;
}

void Module::setClock(std::string clock){
    this->clockName = std::move(clock);
}

void Module::setTopScope(std::string top){
    this->topScope = std::move(top);
}

void Module::setDeclaredSignals(std::set<std::string> signals){
    this->declaredSignals = std::move(signals);
}

void Module::addTrace(TraceType traceType,std::string input_tracePath){
    for(auto tracePath:tracePaths){
        if(tracePath == input_tracePath){
            printDebug("Trace already exists",2);
            return;
        }
    }
    // The mined scope is the hierarchy root, so a submodule's signals arrive
    // already named by the instance path that reaches them from it.
    const bool selectedInstance = moduleName.find('.') != std::string::npos;
    Trace* trace = new Trace(traceType,input_tracePath,
                             hierarchical ? moduleName : std::string(),
                             selectedInstance ? moduleName : std::string(),
                             clockName,
                             topScope,
                             declaredSignals);
    traces.push_back(trace);
    tracePaths.push_back(input_tracePath);
}

void Module::addTracesfromDir(TraceType traceType, std::string dirPath){
    std::vector<fs::path> entries;
    for (const auto & entry : fs::directory_iterator(dirPath)){
        entries.push_back(entry.path());
    }
    std::sort(entries.begin(), entries.end());
    for (const auto & path : entries){
        addTrace(traceType, path.string());
    }
}

std::vector<Signal>* Module::getAllSignals(){
    if (traces.empty())
        throw std::runtime_error("no traces for '" + moduleName + "'");
    return traces[0]->getAllSignals(moduleName);
}

std::vector<Constrains> Module::getAllConstraints(std::vector<Signal>* signals){
    std::vector<Constrains> allConstraints;
    for(auto trace : traces){
        Constrains constraints;
        constraints.constraints = *trace->getConstraints(signals);
        constraints.tracePath = trace->getPath();
        constraints.isTrue = true;
        allConstraints.push_back(constraints);
    }
    return allConstraints;
}

Constrains Module::getConstrain(std::string tracePath,std::vector<Signal>* signals){
    printDebug("Run Module::getConstrain",2);
    printDebug("Getting constraints from the trace: "+tracePath,2);
    printDebug("this is trace's sizes: "+std::to_string(traces.size()),3);
    try{
        for(auto trace : traces){
        if(trace->getPath() == tracePath){
            printDebug("Trace found",3);
            Constrains constraints;
            constraints.constraints = *trace->getConstraints(signals);
            constraints.tracePath = tracePath;
            constraints.isTrue = true;
            return constraints;
        }
    }
    }catch (const std::exception& e) { // Catch standard exceptions
        printDebug(std::string("Standard exception caught: ") + e.what(), 1);
        print("Trace not found");
    }
    print("Trace not found"); 
    exit(1);
}

int Module::totalValidCycles() const {
    int total = 0;
    for (const Trace* trace : traces) total += trace->getValidCycles();
    return total;
}

bool Module::hadAssumeViolation() const {
    for (const Trace* trace : traces) {
        if (trace->hadAssumeViolation()) return true;
    }
    return false;
}
