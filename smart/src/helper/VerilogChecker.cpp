#include "VerilogChecker.h"
#include "State.h"
#include "StateMaker.h"
#include "Timer.h"
#include "Utils.h"
#include "Shell.h"
#include "../emit/AssertionWriter.h"
#include <unistd.h>

#include <string>
#include <fstream>
#include <iostream>
#include <vector>
#include <cassert>
#include <chrono>
#include <ctime>
#include <iomanip>
#include <sstream>
#include <cstdlib>
#include <algorithm>
#include <cctype>

#include <filesystem>

namespace fs = std::filesystem;

VerilogChecker::VerilogChecker() {
    verilogSrcPath = "";
    formalFilePath = "";
    tracePath = "";
    bound = 3;
}

VerilogChecker::VerilogChecker(std::string verilogSrcPath, BackEndSolver solver) {
    this->verilogSrcPath = verilogSrcPath;
    this->solver = solver;
    bound = 3;
    unboundCheck = false;
}

VerilogChecker::VerilogChecker(std::string verilogSrcPath,std::string homePath,BackEndSolver solver) {
    this->verilogSrcPath = verilogSrcPath;
    this->homePath = homePath;
    this->solver = solver;
    bound = 3;
    unboundCheck = false;
    std::string relatePath = homePath+"/runtime/verilog";

    try {
        for (const auto& entry : fs::directory_iterator(relatePath)) {
            if (entry.is_regular_file()) {
                auto path = entry.path();
                if (path.extension() == ".sv" && path != verilogSrcPath) {
                    relatedFilePaths.push_back(path);
                }
            }
        }
    } catch (const fs::filesystem_error&) {
    }
    std::sort(relatedFilePaths.begin(), relatedFilePaths.end());
}

VerilogChecker::~VerilogChecker() {
}

void VerilogChecker::setVerilogSrcPath(std::string path) {
    verilogSrcPath = path;
}

void VerilogChecker::setformalFilePath(std::string path) {
    formalFilePath = path;
}

void VerilogChecker::setTracePath(std::string path) {
    tracePath = path;
}

void VerilogChecker::setDesignFiles(const std::vector<std::string>& files)
{
    if(files.empty())
        return;
    allDesignFiles = files;
    const auto target = std::find(files.begin(), files.end(), verilogSrcPath);
    if(target != files.end()) {
        designFileIndex = static_cast<std::size_t>(target - files.begin());
        relatedFilePaths = files;
        relatedFilePaths.erase(relatedFilePaths.begin() + designFileIndex);
    } else if(!useResidentWorker()) {
        throw std::runtime_error("EBMC input list is missing " + verilogSrcPath);
    }
}

void VerilogChecker::setAssumptions(const std::vector<std::string>& assumes,
                                    const std::string& assumeModule,
                                    std::optional<std::string> assumeClock) {
    this->assumes = assumes;
    this->assumeModule = assumeModule;
    this->assumeClock = std::move(assumeClock);
    legacyParityChecked = false;
    if(resident && resident->isOpen()) {
        resident->setAssumptions(
            this->assumeModule.empty() ? topModule : this->assumeModule,
            this->assumes,
            this->assumeClock.has_value() ? *this->assumeClock : clock);
    }
}

void VerilogChecker::setScratchDir(std::string dir) {
    scratchDir = std::move(dir);
}

bool VerilogChecker::useResidentWorker() const {
    return !legacyEbmcOutput && smart::helper::supportsResidentWorker();
}

void VerilogChecker::ensureResidentOpen() {
    if(resident && resident->isOpen())
        return;

    smart::helper::ResidentOpenOptions openOpts;
    if(!allDesignFiles.empty()) {
        openOpts.files = allDesignFiles;
    } else {
        openOpts.files = relatedFilePaths;
        if(!verilogSrcPath.empty()) {
            const auto idx = std::min(designFileIndex, openOpts.files.size());
            openOpts.files.insert(openOpts.files.begin() + static_cast<std::ptrdiff_t>(idx),
                                  verilogSrcPath);
        }
    }
    openOpts.topModule = topModule;
    openOpts.defines = defines;
    openOpts.includeDirs = includeDirs;
    openOpts.scratchDir = scratchDir.empty() ? (homePath + "/runtime/formal") : scratchDir;
    openOpts.allowConstantOobRead = smart::helper::allowConstantOobRead();

    resident = std::make_unique<smart::helper::EbmcResident>(std::move(openOpts));
    std::string openError;
    if(!resident->open(&openError)) {
        resident.reset();
        throw std::runtime_error("EBMC resident worker failed to open design: " + openError);
    }
    if(!assumes.empty()) {
        resident->setAssumptions(
            assumeModule.empty() ? topModule : assumeModule,
            assumes,
            assumeClock.has_value() ? *assumeClock : clock);
    }
}

smart::helper::EbmcResult VerilogChecker::runEBMCResident(const std::string& trace,
                                                          const std::string& scope) {
    ensureResidentOpen();
    if(propertyLabel.empty()) {
        propertyLabel = smart::helper::freshPropertyLabel(
            std::string{}, resident->openOptions().files);
    }

    smart::helper::ResidentCheckOptions checkOpts;
    checkOpts.unbounded = unboundCheck;
    checkOpts.bound = bound;

    const std::string targetMod = injectModule.empty() ? topModule : injectModule;
    timer->start(timerType::FM_Timer);
    const auto result = resident->checkAssertion(
        targetMod, properties.front(), clock, propertyLabel, checkOpts, trace, scope);
    timer->stop(timerType::FM_Timer);
    if(result.status == smart::helper::EbmcStatus::Error)
        throw std::runtime_error("EBMC resident check failed: " + result.detail);
    return result;
}

void VerilogChecker::writeVerilogFile()
{
    std::ifstream input(verilogSrcPath);
    if(!input)
        throw std::runtime_error("cannot read " + verilogSrcPath);
    std::ostringstream text;
    text << input.rdbuf();
    const std::string source = text.str();

    const std::string targetMod = injectModule.empty() ? topModule : injectModule;
    const std::string effAssumeMod = assumeModule.empty() ? topModule : assumeModule;
    const std::string effAssumeClk = assumeClock.has_value() ? *assumeClock : clock;

    const auto formatAssumes = [&](const std::vector<std::string>& items, const std::string& clk) {
        std::ostringstream os;
        os << "\n";
        for(const auto& item : items) {
            os << "    ";
            if(clk.empty())
                os << "always_comb assume (" << smart::helper::normalizeUnclockedExpression(item) << ");\n";
            else
                os << "assume property (@(posedge " << clk << ") " << item << ");\n";
        }
        return os.str();
    };
    const auto formatAsserts = [&](const std::vector<std::string>& items,
                                   const std::string& clk,
                                   const std::string& lbl) {
        std::ostringstream os;
        os << "\n";
        for(const auto& item : items) {
            os << "    ";
            if(clk.empty()) os << "always_comb ";
            if(!lbl.empty()) os << lbl << ": ";
            if(clk.empty())
                os << "assert (" << smart::helper::normalizeUnclockedExpression(item) << ");\n";
            else
                os << "assert property (@(posedge " << clk << ") " << item << ");\n";
        }
        return os.str();
    };
    const auto spliceTwo = [](const std::string& base,
                              std::size_t offA, const std::string& blkA,
                              std::size_t offB, const std::string& blkB) {
        if(offA == offB)
            return base.substr(0, offA) + blkA + blkB + base.substr(offA);
        if(offA > offB) {
            std::string tmp = base.substr(0, offA) + blkA + base.substr(offA);
            return tmp.substr(0, offB) + blkB + tmp.substr(offB);
        }
        std::string tmp = base.substr(0, offB) + blkB + base.substr(offB);
        return tmp.substr(0, offA) + blkA + tmp.substr(offA);
    };

    smart::emit::CstContext cstCtx;
    cstCtx.files = allDesignFiles.empty() ? std::vector<std::string>{verilogSrcPath} : allDesignFiles;
    cstCtx.defines = defines;
    cstCtx.includeDirs = includeDirs;

    if(!legacyParityChecked) {
        const fs::path baseScratch =
            scratchDir.empty() ? fs::path(homePath + "/runtime/formal") : fs::path(scratchDir);
        legacyScratchSubdir = (baseScratch / ("legacy_vc_" + std::to_string(::getpid()))).string();
        std::error_code ec;
        fs::remove_all(legacyScratchSubdir, ec);
        fs::create_directories(legacyScratchSubdir);

        // Resolve exact byte offsets directly on the original file(s) with full CstContext
        // (including ordered files, sibling relative includes, and effective FORMAL define).
        legacyTargetEndOffset =
            smart::emit::findModuleEndmoduleOffsetInFileCST(verilogSrcPath, targetMod, cstCtx);
        legacyInjectAssumeInTarget = false;
        legacyAssumeEndOffset = 0;

        legacyIncludeDirs = includeDirs;
        const auto origDir = fs::path(verilogSrcPath).parent_path();
        if(!origDir.empty()) {
            const auto origDirAbs = fs::absolute(origDir).string();
            if(std::find(legacyIncludeDirs.begin(), legacyIncludeDirs.end(), origDirAbs) ==
               legacyIncludeDirs.end()) {
                legacyIncludeDirs.push_back(origDirAbs);
            }
        }

        const fs::path targetDir = fs::path(legacyScratchSubdir) / "target";
        fs::create_directories(targetDir);
        const fs::path exactTargetCopy = targetDir / fs::path(verilogSrcPath).filename();
        {
            std::ofstream out(exactTargetCopy);
            out.exceptions(std::ios::failbit | std::ios::badbit);
            out << source;
        }
        std::string parityErr;
        if(!smart::helper::verifyLegacyRelocationParity(
                {}, verilogSrcPath, exactTargetCopy.string(), defines, includeDirs, legacyIncludeDirs,
                designFileIndex > 0, 60, &parityErr)) {
            throw std::runtime_error(parityErr);
        }

        legacyExtraFiles = relatedFilePaths;
        if(!assumes.empty()) {
            if(effAssumeMod == targetMod) {
                legacyInjectAssumeInTarget = true;
                legacyAssumeEndOffset = legacyTargetEndOffset;
            } else if(smart::emit::fileDeclaresModuleCST(verilogSrcPath, effAssumeMod, cstCtx)) {
                legacyInjectAssumeInTarget = true;
                legacyAssumeEndOffset =
                    smart::emit::findModuleEndmoduleOffsetInFileCST(verilogSrcPath, effAssumeMod, cstCtx);
            } else {
                const auto assumeFile =
                    smart::emit::fileDeclaringModule(legacyExtraFiles, effAssumeMod, cstCtx);
                if(assumeFile.empty()) {
                    throw std::runtime_error("cannot locate module '" + effAssumeMod +
                                             "' for CLI --assume in legacy worker");
                }
                const auto assumeDir = fs::path(legacyScratchSubdir) / "assume_copy";
                fs::create_directories(assumeDir);
                const auto assumeCopy = assumeDir / fs::path(assumeFile).filename();
                std::ifstream ain(assumeFile);
                if(!ain) throw std::runtime_error("cannot read " + assumeFile);
                std::ostringstream ass;
                ass << ain.rdbuf();
                const std::string assumeSrc = ass.str();
                {
                    std::ofstream aout(assumeCopy);
                    aout.exceptions(std::ios::failbit | std::ios::badbit);
                    aout << assumeSrc;
                }
                const auto assumeOrigDir = fs::path(assumeFile).parent_path();
                if(!assumeOrigDir.empty()) {
                    const auto assumeOrigAbs = fs::absolute(assumeOrigDir).string();
                    if(std::find(legacyIncludeDirs.begin(), legacyIncludeDirs.end(), assumeOrigAbs) ==
                       legacyIncludeDirs.end()) {
                        legacyIncludeDirs.push_back(assumeOrigAbs);
                    }
                }
                const auto pos = std::find(allDesignFiles.begin(), allDesignFiles.end(), assumeFile);
                const bool assumeHasEarlier =
                    pos != allDesignFiles.end() && pos != allDesignFiles.begin();
                std::string assumeParityErr;
                if(!smart::helper::verifyLegacyRelocationParity(
                        {}, assumeFile, assumeCopy.string(), defines, includeDirs, legacyIncludeDirs,
                        assumeHasEarlier, 60, &assumeParityErr)) {
                    throw std::runtime_error(assumeParityErr);
                }
                const std::size_t off =
                    smart::emit::findModuleEndmoduleOffsetInFileCST(assumeFile, effAssumeMod, cstCtx);
                const std::string assumeBlk = formatAssumes(assumes, effAssumeClk);
                const std::string injectedAssume =
                    assumeSrc.substr(0, off) + assumeBlk + assumeSrc.substr(off);
                {
                    std::ofstream aout(assumeCopy);
                    aout.exceptions(std::ios::failbit | std::ios::badbit);
                    aout << injectedAssume;
                }
                for(auto& f : legacyExtraFiles) {
                    if(f == assumeFile) f = assumeCopy.string();
                }
            }
        }
        legacyParityChecked = true;
    }

    if(propertyLabel.empty())
        propertyLabel = smart::helper::freshPropertyLabel(source, legacyExtraFiles);

    const fs::path targetDir = fs::path(legacyScratchSubdir) / "target";
    fs::create_directories(targetDir);
    formalFilePath = (targetDir / fs::path(verilogSrcPath).filename()).string();

    const std::string assertBlk = formatAsserts(properties, clock, propertyLabel);
    const std::string emitted = legacyInjectAssumeInTarget
        ? spliceTwo(source, legacyAssumeEndOffset, formatAssumes(assumes, effAssumeClk),
                    legacyTargetEndOffset, assertBlk)
        : (source.substr(0, legacyTargetEndOffset) + assertBlk +
           source.substr(legacyTargetEndOffset));

    std::ofstream output(formalFilePath);
    output.exceptions(std::ios::failbit | std::ios::badbit);
    output << emitted;
    output.close();
}

void VerilogChecker::addProperty(State* state,PropertyType type) {
    propertyTypes.push_back(type);

    //if we want to verifiy that a state is reachable
    //we should make !state as the property
    //if there is verified, then the state is unreachable otherwise it is reachable
    if(type == PropertyType::REACHABILITY_PROPERTY) {
        assert(!state->isUndefined());//only defined states can be verified

        properties.push_back("(!"+state->toVerilogExpr()+")");
    }
}

void VerilogChecker::addProperty(SygusFunction* func,PropertyType type) {
    propertyTypes.push_back(type);

    if(type == PropertyType::REACHABILITY_PROPERTY){
        properties.push_back(func->getBodyVerilogExpr());
    }
    else if(type == PropertyType::SAFT_PROPERTY){
        properties.push_back(func->getBodyVerilogExpr());
    }
    else{
        printError("Error: Property type not supported\n");
        exit(1);
    }
    
}

void VerilogChecker::cleanProperties() {
    properties.clear();
    propertyTypes.clear();
}

smart::helper::EbmcResult VerilogChecker::runEBMC(const std::string& trace,
                                                  const std::string& scope)
{
    if(useResidentWorker())
        return runEBMCResident(trace, scope);

    smart::helper::EbmcOptions options;
    options.topModule = topModule;
    options.extraFiles = legacyParityChecked ? legacyExtraFiles : relatedFilePaths;
    options.designFileIndex = designFileIndex;
    options.bound = bound;
    options.unbounded = unboundCheck;
    options.legacyOutput = legacyEbmcOutput;
    options.defines = defines;
    options.includeDirs = legacyParityChecked ? legacyIncludeDirs : includeDirs;
    options.scratchDir = scratchDir.empty() ? (homePath + "/runtime/formal") : scratchDir;

    timer->start(timerType::FM_Timer);
    const auto result = smart::helper::checkProperty(formalFilePath, options, propertyLabel,
                                                    trace, scope);
    timer->stop(timerType::FM_Timer);
    if(result.status == smart::helper::EbmcStatus::Error)
        throw std::runtime_error("EBMC failed for " + formalFilePath + ": " + result.detail);
    return result;
}

//The check function will return true if the state is reachable
bool VerilogChecker::checkStateReachability(State* state) {
    cleanProperties();
    addProperty(state,PropertyType::REACHABILITY_PROPERTY);
    const bool useResident = useResidentWorker();
    if(!useResident) {
        generateFormalFilePath(PropertyType::REACHABILITY_PROPERTY);
        writeVerilogFile();
    }
    bool result = false;
    if(solver==BackEndSolver::EBMC) {
        // Reachability gets its own depth, because it asks a different
        // question from "does this candidate hold": too shallow and a state
        // the design can enter looks unreachable, gets handed to SyGuS as a
        // negative example, and every candidate built on it is refuted.
        //
        // -1 selects k-induction, which never mislabels a reachable state —
        // but it is often inconclusive, and an inconclusive answer loses the
        // negative example altogether. Measured on a deep pipeline design:
        // bound 10 -> 0 assertions, bound 40 -> 2, k-induction -> 0. A false
        // negative example costs search time, not soundness (the final check
        // still gates every emitted assertion), so depth beats rigour here.
        const bool savedUnboundCheck = unboundCheck;
        const int savedBound = bound;
        if(reachabilityBound < 0){
            unboundCheck = true;
        }
        else{
            unboundCheck = false;
            bound = reachabilityBound;
        }
        // Only a proof of !state supplies a negative example.
        result = runEBMC().status == smart::helper::EbmcStatus::Verified;
        unboundCheck = savedUnboundCheck;
        bound = savedBound;
    }
    if(!useResident && deleteTempFile)
        deleteVerilogFile();
    return !result;
}

//The check function will return true if the property is verified/ the state is safe
smart::helper::EbmcResult VerilogChecker::checkExprSafety(SygusFunction* func,
                                                           const std::string& tracePath,
                                                           const std::string& scope)
{
    using smart::helper::EbmcStatus;
    cleanProperties();
    addProperty(func, PropertyType::SAFT_PROPERTY);
    const bool useResident = useResidentWorker();
    if(!useResident) {
        generateFormalFilePath(PropertyType::SAFT_PROPERTY);
        writeVerilogFile();
    }

    smart::helper::EbmcResult result{EbmcStatus::Error, {}};
    if(solver == BackEndSolver::EBMC)
        result = runEBMC(tracePath, scope);
    if(!useResident && deleteTempFile)
        deleteVerilogFile();
    return result;
}

std::string VerilogChecker::generateFormalFilePath(PropertyType type) {

    auto now = std::chrono::system_clock::now();

    std::time_t timeNow = std::chrono::system_clock::to_time_t(now);

    auto duration = now.time_since_epoch();
    auto millis = std::chrono::duration_cast<std::chrono::milliseconds>(duration).count() % 1000;

    std::ostringstream oss;
    oss << std::put_time(std::localtime(&timeNow), "%Y%m%d_%H%M%S") 
        << "_" << std::setw(3) << std::setfill('0') << millis;

    std::string filename = homePath + "/runtime/formal";
    if(type == PropertyType::REACHABILITY_PROPERTY) {
        filename +="/reachability_";
    }
    else if(type == PropertyType::SAFT_PROPERTY) {
        filename +="/safety_";
    }
    else {
        printError("Error: Property type not supported\n");
        exit(1);
    }
    filename += oss.str();
    filename += std::to_string(getpid());
    filename += "_";
    filename +=".sv";
    formalFilePath = filename;
    return filename;
}

void VerilogChecker::setBound(int bound) {
    this->bound = bound;
}

void VerilogChecker::setReachabilityBound(int reachabilityBound) {
    this->reachabilityBound = reachabilityBound;
}

void VerilogChecker::setLegacyEbmcOutput(bool legacy) {
    legacyEbmcOutput = legacy;
}

void VerilogChecker::setPreprocessor(const std::vector<std::string>& defines,
                                     const std::vector<std::string>& includeDirs) {
    this->defines = defines;
    this->includeDirs = includeDirs;
}

void VerilogChecker::setUnboundCheck(bool unboundCheck) {
    this->unboundCheck = unboundCheck;
}

void VerilogChecker::setInjectModule(std::string injectModule) {
    this->injectModule = injectModule;
}

void VerilogChecker::setTopModule(std::string topModule) {
    this->topModule = topModule;
}

void VerilogChecker::setClock(std::string clock) {
    this->clock = std::move(clock);
}

void VerilogChecker::setHomePath(std::string path) {
    homePath = path;
}

Constrains VerilogChecker::fixupConstrains(Constrains constrains) {
    int timeStamp = constrains.constraints[0].size();
    int signalSize = constrains.constraints.size();
    bool isUnDefined = false;

    Constrains newConstrains;
    
    for(auto constraint : constrains.constraints) {
        std::vector<Value*> newConstraint;
        newConstrains.constraints.push_back(newConstraint);
    }
    newConstrains.tracePath = constrains.tracePath; 
    newConstrains.isTrue = constrains.isTrue;

    for(int time=0;time<timeStamp;time++) {
        int count = 0;
        isUnDefined = false;
        //time Stamp i
        for(int signalIndex=0;signalIndex<signalSize;signalIndex++) {
            //signal i
            Value* value = constrains.constraints[signalIndex][time];
            if(value->isUndefined()) {
                isUnDefined = true;
                count++;
                break;
            }
        }
        //if there is any undefined value, we should fix up the value
        if(isUnDefined) {
            //Time is time
            std::vector<Value*> values;
            for(int signalIndex=0;signalIndex<signalSize;signalIndex++) {
                //signal i
                Value* value = constrains.constraints[signalIndex][time];
                values.push_back(value);
            }

            // print("\t\tSMT File constains "+std::to_string(count)+" undefined values");

            //make the state reachable
            State* state = makeReachableState(values);
            std::vector<Value*> newValues = state->getValues();
            delete state;
            
            //add the new values to the new constrains
            for(int signalIndex=0;signalIndex<signalSize;signalIndex++) {
                newConstrains.constraints[signalIndex].push_back(newValues[signalIndex]);
            }

            continue;
        //else we just use the original value
        }else{
            for(int signalIndex=0;signalIndex<signalSize;signalIndex++) {
                //signal i
                Value* value = constrains.constraints[signalIndex][time];
                if(value->isUndefined()){
                    print("Error: Undefined value in the constrains\n");
                    exit(1);
                }
                newConstrains.constraints[signalIndex].push_back(value);
            }
        }
    }
    return newConstrains;
}

void VerilogChecker::setSignals(std::vector<Signal>* setSignals) {
    this->signals = setSignals;
}

State* VerilogChecker::makeReachableState(std::vector<Value*> values){
    // print("\t\tTry to fix up the state\n");
    StateMaker sm(signals);
    State* state = sm.fixUpState(values);

    if(checkStateReachability(state)) {
        return state;
    }
    else{
        State* refined = sm.fixUpState(state,values);
        delete state;
        return refined;
    }
}

void VerilogChecker::setTimer(Timer* timer) {
    this->timer = timer;
}

void VerilogChecker::deleteVerilogFile(){
    std::error_code error;
    const bool removed = fs::remove(formalFilePath, error);
    if(error || !removed) {
        printError("Error: Unable to delete file "+formalFilePath+"\n");
        exit(1);
    }
    printDebug("Deleted file "+formalFilePath,3);
}
