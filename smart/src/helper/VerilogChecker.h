#ifndef VERILOG_MAKER_H
#define VERILOG_MAKER_H
#include <string>
#include <iostream>
#include <vector>
#include "State.h"
#include "SygusExpr.h"
#include "Module.h"
#include "Timer.h"
#include "Ebmc.h"
#include "EbmcResident.h"
#include <memory>
#include <optional>
enum PropertyType{
    
    SAFT_PROPERTY,
    //  Ensures that the system always meets certain safety conditions and does not enter illegal states. 
    //  @(posedge clk) enable |-> (output_signal == expected_value);

    
    LIVENESS_PROPERTY,
    // When a signal is asserted, the system must respond within a specific number of cycles.
    // @(posedge clk) request ##[1:5] acknowledge;
    
    MUTUAL_EXCLUSION_PROPERTY,
    //  Ensures that two signals are never asserted at the same time.
    //  !(signal_A && signal_B);
    
    REACHABILITY_PROPERTY
    //  Ensures that a certain state is reachable from the initial state.
    //  (a == 0 && b == 1)
};

enum BackEndSolver{
    EBMC
};

class VerilogChecker {
    public:
        
        VerilogChecker();
        VerilogChecker(std::string, BackEndSolver);
        VerilogChecker(std::string,std::string,BackEndSolver);
        ~VerilogChecker();
        
        void setVerilogSrcPath(std::string);
        void setformalFilePath(std::string);
        void setTracePath(std::string);

        void addProperty(State*,PropertyType);
        void addProperty(SygusFunction*,PropertyType);
        void cleanProperties();
        
        //The check function will return true if the state is reachable
        bool checkStateReachability(State*);
        smart::helper::EbmcResult checkExprSafety(SygusFunction*, const std::string& tracePath,
                                                  const std::string& scope);
        void setDesignFiles(const std::vector<std::string>& files);
        void setBound(int);
        // Bound for checkStateReachability only; -1 selects k-induction.
        void setReachabilityBound(int);
        void setUnboundCheck(bool);
        void setLegacyEbmcOutput(bool legacy);
        void setPreprocessor(const std::vector<std::string>& defines,
                             const std::vector<std::string>& includeDirs);
        void setAssumptions(const std::vector<std::string>& assumes,
                            const std::string& assumeModule,
                            std::optional<std::string> assumeClock = std::nullopt);
        void setScratchDir(std::string dir);
        void setTopModule(std::string);
        void setInjectModule(std::string);
        void setClock(std::string);
        void setHomePath(std::string);
        Constrains fixupConstrains(Constrains);
        void setSignals(std::vector<Signal>*);
        void setTimer(Timer*);
    private:
        Timer* timer;
        bool legacyEbmcOutput = false;
        std::vector<std::string> defines, includeDirs;
        bool unboundCheck;
        int bound;
        int reachabilityBound = 10;
        //BackEndSolver
        BackEndSolver solver;
        

        //parameters of ebmc
        std::string verilogSrcPath;
        std::string homePath;

        
        std::string formalFilePath;
        std::string tracePath;
        std::string topModule;
        // The module the properties are written INTO, which is not always the
        // one EBMC elaborates from. A hierarchical design is checked with
        // --top <design top> while the invariant belongs to whichever module
        // its variables live in. Empty means "same as topModule".
        std::string injectModule;
        std::string clock;

        std::vector<std::string> properties;
        std::vector<PropertyType> propertyTypes;
        // std::vector<std::string> formalFilePaths;
        std::vector<std::string> relatedFilePaths;
        std::vector<std::string> allDesignFiles;
        std::vector<std::string> assumes;
        std::string assumeModule;
        std::optional<std::string> assumeClock;
        std::string scratchDir;
        std::string legacyScratchSubdir;
        std::vector<std::string> legacyExtraFiles;
        std::vector<std::string> legacyIncludeDirs;
        std::size_t legacyTargetEndOffset = 0;
        bool legacyInjectAssumeInTarget = false;
        std::size_t legacyAssumeEndOffset = 0;
        bool legacyParityChecked = false;
        std::unique_ptr<smart::helper::EbmcResident> resident;
        std::vector<Signal>* signals;

        bool useResidentWorker() const;
        void ensureResidentOpen();
        smart::helper::EbmcResult runEBMCResident(const std::string& trace = {},
                                                  const std::string& scope = {});
        void writeVerilogFile();
        void deleteVerilogFile();
        std::string propertyLabel;
        std::size_t designFileIndex = 0;
        smart::helper::EbmcResult runEBMC(const std::string& trace = {},
                                         const std::string& scope = {});

        std::string generateFormalFilePath(PropertyType);
        State* makeReachableState(std::vector<Value*>);
};

#endif