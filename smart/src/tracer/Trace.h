#include <string>
#include <vector>
#include <map>
#include <set>
#include <mutex>
#include "VCDFile.hpp"
#include "VCDValue.hpp"
#include "Value.h"
#include "VCDFileParser.hpp"
#include "State.h"

#ifndef TRACE_H
#define TRACE_H
enum    TraceType{
        SIM,
        SMT,
        UNKNOWN
};

// Which settled values stand for one clock cycle of a simulation trace.
// PostEdge pairs a cycle's inputs with the state AFTER its rising edge.
// PreEdge takes the last values before that edge: the state and inputs that
// SVA samples and EBMC's counterexamples show, so that relations between
// consecutive cycles that read inputs mean the same thing in all three.
enum class SamplePoint { PostEdge, PreEdge };

class   Trace{
    public:
        Trace();
        
        // hierarchyRoot names the VCD scope whose whole subtree becomes
        // candidate material. Empty (the default) keeps the historical
        // behaviour: a signal belongs to the scope that declares it and
        // nothing below the mined scope is visible.
        Trace(TraceType type, std::string path, std::string hierarchyRoot = "",
              std::string exactScope = "", std::string clockName = "",
              std::string topScope = "",
              std::set<std::string> declaredSignals = {},
              SamplePoint samplePoint = SamplePoint::PostEdge);

        ~Trace();
        
        std::vector<std::vector<Value*>>* getConstraints(std::vector<Signal>*);
        
        //get the signal values from the trace
        std::vector<Value*>* getSignalValue(Signal);

        std::vector<Signal>* getAllSignals();

        std::vector<Signal>* getAllSignals(std::string);

        std::string getPath();

        bool checkStateExist(State*);

        // Number of settled cycle ticks kept after assume-monitor valid-prefix
        // truncation, and total settled cycle ticks before truncation.
        int getValidCycles() const { return validCycles; }
        int getTotalCycles() const { return totalCycles; }
        bool hadAssumeViolation() const { return assumeViolated; }

        // Returns true for SimPrep M2 monitor signals (__smart_assume_ok and
        // __smart_assume_site_<N>) or undeclared Verilator internal __V*
        // signals that must never enter synthesis candidates. Declared user
        // RTL signals (e.g. __VALUE) are preserved.
        static bool isAssumeMonitorSignal(const std::string& name);
        static bool isExcludedInternalSignal(
            const std::string& rawName,
            const std::set<std::string>& declaredSignals = {},
            const std::string& qualifiedName = "");

    private:
        //variables:
        static std::mutex VCDFileParserMutex;

        TraceType traceType;

        std::string vcdPath;

        std::string smtPath;

        // "" disables hierarchical naming; see the constructor.
        std::string hierarchyRoot;
        std::string exactScope;  // Select one fully qualified instance, excluding simulator wrappers.
        std::string clockName;   // Explicit top-level harness sampling clock (empty = combinational).
        std::string topScope;    // Top-level DUT scope name for clock & unified monitor discovery.
        std::set<std::string> declaredSignals;  // Optional declared RTL signal names to preserve.
        SamplePoint samplePoint = SamplePoint::PostEdge;

        int valueLength = 0;
        int validCycles = 0;
        int totalCycles = 0;
        bool assumeViolated = false;

        //major data structure to store the signal values
        std::map<Signal, std::vector<Value*>*> signals_map;
        
        //another data structure to store the signal values
        std::vector<State*> states;
        
        //private functions:
        void readVCDFile(VCDFile*);
        
        SignalType translateSignalType(VCDSignal*);

        // instancePath is the dotted path from the hierarchy root down to the
        // signal's own scope, exclusive of both ends ("" for a signal in the
        // root scope, "U0" one level down). It becomes the signal's name
        // prefix, which is exactly the Verilog hierarchical reference the
        // assertions are written with.
        Signal createSignal(VCDSignal*,const std::string& moduleName,
                            const std::string& instancePath);

        // moduleName/instancePath for every scope in the file, resolved once
        // per trace because the state loop revisits every scope per timestamp.
        std::map<const VCDScope*,std::pair<std::string,std::string>>
            scopeNaming(VCDFile*) const;

};

#endif // TRACE_H