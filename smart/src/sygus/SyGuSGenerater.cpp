#include "SyGuSGenerater.h"

#include <set>
#include "Utils.h"
#include "Shell.h"
#include <cstdlib>
#include <algorithm>
#include <cassert>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <sstream>
#include <vector>

#include <cvc5/cvc5.h>
#include <cvc5/cvc5_parser.h>

namespace fs = std::filesystem;

SyGuSGenerater::SyGuSGenerater()
{

}

SyGuSGenerater::~SyGuSGenerater()
{   
    printDebug("SyGuSGenerater Destructor called",2);
}

void SyGuSGenerater::setSignals(std::vector<Signal>* signals)
{
    for(auto signal : *signals){
        SignalType signalType = signal.type;
        int signalWidth = signal.lindex - signal.rindex + 1;
        std::pair<SignalType,int> signalKey = std::make_pair(signalType,signalWidth);
        
        //add the Signal to the sameTypeSignals map
        //then we have the relation ship between the signal type and the signal
        if(sameTypeSignals.find(signalKey) == sameTypeSignals.end()){
            sameTypeSignals[signalKey] = std::vector<Signal>();
            sameTypeSignals[signalKey].push_back(signal);
        }
        else{
            sameTypeSignals[signalKey].push_back(signal);
        }
        this->signals.push_back(signal);
    }
}

void SyGuSGenerater::addConstraints(std::vector<std::vector<Value*>> inputConstraints,bool trueConstrains){
    printDebug("Run addConstraints",2);
    if(inputConstraints.size()!=this->signals.size()){
        std::cout<<"The constraints size is not the same length with the signals"<<std::endl;
        std::cout<<"The constraints size is "<<inputConstraints.size()<<" and the signals size is "<<this->signals.size()<<std::endl;
    }
    //Make sure the inputConstraints has the same size as the signals
    assert(inputConstraints.size() == this->signals.size());
    //if the constraints are empty then we add the inputConstraints one by one
    if(trueConstrains){
        if(constraints.size() == 0){
            for(auto &constraint : inputConstraints){
                this->constraints.push_back(constraint);
            }
        }
        else{
            if(inputConstraints.size() == this->constraints.size()){
                for(std::size_t i = 0;i<constraints.size();i++){
                    this->constraints[i].insert(this->constraints[i].end(),inputConstraints[i].begin(),inputConstraints[i].end());
                }
            }
            else{
                std::cout<<"The constraints size is not the same"<<std::endl;
            }
        }
    }
    else{
        if(falseConstraints.size() == 0){
            for(auto &constraint : inputConstraints){
                this->falseConstraints.push_back(constraint);
            }
        }
        else{
            if(inputConstraints.size() == this->falseConstraints.size()){
                for(std::size_t i = 0;i<falseConstraints.size();i++){
                    this->falseConstraints[i].insert(this->falseConstraints[i].end(),inputConstraints[i].begin(),inputConstraints[i].end());
                }
            }
            else{
                std::cout<<"The false constraints size is not the same length with the signals"<<std::endl;
            }
        }
    }
    printDebug("Finish SyGuSGenerater::addConstraints",2);
}

void SyGuSGenerater::addConstraints(State* state,bool trueConstrains)
{   
    printDebug("Adding constraints from the state",2);
    printDebug("The state is "+state->toString(),3);
    assert(state->signalSize() == this->signals.size());
    std::vector<Value*> values = state->getValues();
    assert(values.size() == this->signals.size()); 
    //we suppose the signal order is correct
    // addConstrainComments("This constrainsts are added from the state",trueConstrains);
    if(trueConstrains){
       if(constraints.size()==0){
            for(auto value : values){
                std::vector<Value*> constraint;
                constraint.push_back(value);
                constraints.push_back(constraint);
            }
       }
       else{
            int size = values.size();
            for(int i=0;i<size;i++){
                constraints[i].push_back(values[i]);
            }
       }
    }
    else{
        printDebug("Adding false constraints",3);
        if(falseConstraints.size()==0){
            printDebug("FalseConstraints does not exists before",3);
            for(auto value : values){
                std::vector<Value*> constraint;
                constraint.push_back(value);
                falseConstraints.push_back(constraint);
            }
        }
        else{
            int size = values.size();
            for(int i=0;i<size;i++){
                falseConstraints[i].push_back(values[i]);
            }
        }
    }
}

void SyGuSGenerater::addConstraintComments(std::string comment,bool isTrueConstrains){
    if(isTrueConstrains){
        if(constraints.size() == 0){
            comments[0] = comment;
        }
        else{
            comments[constraints[0].size()] = comment;
        }
    }
    else{
        if(falseConstraints.size() == 0){
            falseComments[0] = comment;
        }
        else{
            falseComments[falseConstraints[0].size()] = comment;
        }
    }
}

std::string SyGuSGenerater::printSysgusPath(std::string path)
{
    std::string infeasibility;
    printDebug("Printing the SyGuS file to the path: "+path,2);
    std::ofstream file;
    file.open(path);
    if(file.is_open()){
        file<<"(set-logic BV)\n";
        
        //print out the synthesis function, only if signals exist
        if(signals.size()>0){
            file<<createSynthesisFunction(signals,0);
        }
        
        // Print the positive constraints, skipping ones already emitted.
        //
        // A block sees k of the design's variables, so two sampled states that
        // differ elsewhere project to the SAME k values and produce a
        // byte-identical constraint. Measured on c880: 108,853 positive
        // constraints across 3,238 blocks, 65,771 distinct — 40% pure
        // repetition, and one block was 81% duplicates.
        //
        // Dropping them loses nothing: a repeated constraint constrains
        // nothing the first one did not. What it buys is that richer stimulus
        // no longer costs proportionally more solver work, which is the whole
        // reason "more states" and "harder synthesis" looked like the same
        // knob.
        std::set<std::string> emitted;
        std::vector<std::string> positive, negative;
        std::size_t repeats = 0;
        if(constraints.size() >0){
            //we believe that the constraints are the same length with the signals
            for(int i = 0; i < static_cast<int>(constraints[0].size()); i++){
                const std::string line = createConstraint(true,i);
                // Commented-out lines (undefined values) carry no constraint;
                // let them through untouched so the file still documents them.
                if(line.rfind("; ", 0) != 0 && !emitted.insert(line).second){
                    ++repeats;
                    continue;
                }
                if(comments.find(i) != comments.end()){
                    file<<"; "<<comments[i]<<std::endl;
                }
                file<<line;
                positive.push_back(line);
            }
        }
        if(repeats > 0){
            file<<"; "<<repeats<<" duplicate positive constraints omitted"
                <<std::endl;
        }

        //print out the false constraints, only if false constraints exist
        file<<"; "<<"False Constraints below"<<std::endl;
        if(falseConstraints.size() > 0){
            for(int i = 0; i < static_cast<int>(falseConstraints[0].size()); i++){
                if(falseComments.find(i) != falseComments.end()){
                    file<<"; "<<falseComments[i]<<std::endl;
                }
                negative.push_back(createConstraint(false,i));
                file<<negative.back();
            }
        }
       
        file<<"(check-synth)"<<std::endl;
        file.close();
        infeasibility = findInfeasibility(positive, negative, 0);
    }
    else{
        std::cout<<"Error opening file"<<std::endl;
    }
    printDebug("Printing the SyGuS file to the path: "+path,2);
    return infeasibility;
}

std::string SyGuSGenerater::printLTLSygusPath(std::string path,int latency)
{
    std::string infeasibility;
    printDebug("Printing the SyGuS file to the path: "+path,2);
    std::ofstream file;
    file.open(path);
    if(file.is_open()){
        if(signals.size()>0){
            std::vector<std::string> positive, negative;
            file<<"(set-logic BV)\n"; 
            file<<"; The latency is "<<latency<<"\n";

            file<<createSynthesisFunction(signals,latency);
            printDebug("Synthesis Function Down in file",3);
            //print out  the constraints, only if constraints exist
            if(constraints.size() >0){
                //we believe that the constraints are the same length with the signals
                for(int i = 0;
                    i + latency < static_cast<int>(constraints[0].size()); i++){
                    if(comments.find(i) != comments.end()){
                        file<<"; "<<comments[i]<<std::endl;
                    }
                    positive.push_back(createLTLConstraint(true,i,latency));
                    file<<positive.back();
                }
            }
            printDebug("True Constraints Down in file",3);
            file<<"; "<<"False Constraints below"<<std::endl;
            if(falseConstraints.size() > 0){
                for(int i = 0;
                    i < static_cast<int>(falseConstraints[0].size()); i++){
                    if(falseComments.find(i) != falseComments.end()){
                        file<<"; "<<falseComments[i]<<std::endl;
                    }
                    negative.push_back(createLTLConstraint(false,i,latency));
                    file<<negative.back();
                }
            }

            printDebug("False Constraints Down in file",3);
            file<<"(check-synth)"<<std::endl;
        file.close();
            infeasibility = findInfeasibility(positive, negative, latency);
        }
    }
    else{
        std::cout<<"Error opening file"<<std::endl;
    }
    printDebug("Finish Printing the SyGuS file to the path: "+path,2);
    return infeasibility;
}
void SyGuSGenerater::debugPrint()
{
    std::cout<<"The signals are: "<<std::endl;
    for(auto &signal : signals){
        std::cout<<signal.name<<std::endl;
    }
    std::cout<<"The constraints are: "<<std::endl;
    for(auto &constraint : constraints){
        for(auto &value : constraint){
            std::cout<<value->toSyGusString()<<" ";
        }
        std::cout<<std::endl;
    }
    std::cout<<"The false constraints are: "<<std::endl;
    for(auto &constraint : falseConstraints){
        for(auto &value : constraint){
            std::cout<<value->toSyGusString()<<std::endl;
        }
    }
}

void SyGuSGenerater::setSygusTimeoutMs(int ms){ sygusTimeoutMs = ms; }
void SyGuSGenerater::setUseSubprocess(bool value){ useSubprocess = value; }
void SyGuSGenerater::setKeepTempFiles(bool value){ keepTempFiles = value; }

void SyGuSGenerater::setBvPredicateMode(const std::string& mode){
    if(mode == "off"){
        bvPredicateMode = BvPredicateMode::Off;
    }
    else if(mode == "unsigned"){
        bvPredicateMode = BvPredicateMode::Unsigned;
    }
    else{
        throw std::invalid_argument(
            "bv_predicates must be one of: off, unsigned (got '" + mode + "')");
    }
    printDebug("BitVec predicate mode: " + mode, 1);
}

void SyGuSGenerater::removeTempFile(const std::string& sygusPath){
  if(keepTempFiles || !deleteTempFile)
    return;
  std::error_code error;
  fs::remove(sygusPath, error);
  if(error)
    printError("Warning: unable to delete "+sygusPath+"\n");
  else
    printDebug("Deleted file "+sygusPath,3);
}

std::vector<bool> SyGuSGenerater::readableArguments(int latency) const{
  std::vector<bool> readable;
  for(const auto& signal : signals){
    const int width = signal.lindex - signal.rindex + 1;
    const auto group = sameTypeSignals.find({signal.type, width});
    readable.push_back(signal.type == SignalType::BOOLEAN ||
                       (bvPredicateMode == BvPredicateMode::Unsigned &&
                        group != sameTypeSignals.end() && group->second.size() >= 2));
  }
  if(latency > 0){
    const auto current = readable;
    readable.insert(readable.end(), current.begin(), current.end());
  }
  return readable;
}

// Whether any term of the grammar can tell the positive examples from the
// negative ones, decided without cvc5.
//
// The start symbol reaches only Atom (and AtomX), whose leaves are the
// Boolean arguments and, under --bv-predicates unsigned, comparisons between
// BitVec arguments of a width at least two signals share; MixBv is never
// reachable. So every term is a function of those arguments alone:
//  - with none of them, Atom derives no term at all. cvc5 1.4.2 does not
//    reject such a grammar but overflows its stack enumerating it.
//  - if a positive and a negative example agree on all of them, no term
//    separates the two. cvc5 cannot prove that and searches until killed.
// Both are sound: a problem reported here has no solution. They are also
// complete for the plain Boolean grammar, where Atom expresses every Boolean
// function of its leaves, but not with predicates, nor for LTL, whose ExprX
// admits only implications.
std::string SyGuSGenerater::findInfeasibility(const std::vector<std::string>& positive,
                                              const std::vector<std::string>& negative,
                                              int latency) const{
  const auto readable = readableArguments(latency);
  if(std::none_of(readable.begin(), readable.end(), [](bool r){ return r; }))
    return "the grammar has no terminal: no Boolean signal, and no BitVec "
           "comparison (--bv-predicates off, or no two signals of one width)";

  // The readable arguments of one emitted `(constraint (=(inv a b ...) v))`.
  // Values print as single tokens; a commented-out line constrains nothing.
  const auto project = [&](const std::string& line, std::string& key){
    if(line.rfind("; ", 0) == 0) return false;
    const auto open = line.find("(inv ");
    const auto close = open == std::string::npos ? open : line.find(')', open);
    if(close == std::string::npos) return false;
    std::istringstream tokens(line.substr(open + 5, close - open - 5));
    std::string token;
    std::size_t index = 0;
    key.clear();
    for(; tokens >> token; ++index)
      if(index < readable.size() && readable[index]) key += token + " ";
    return index == readable.size();
  };
  std::set<std::string> positiveKeys;
  std::string key;
  for(const auto& line : positive)
    if(project(line, key)) positiveKeys.insert(key);
  for(const auto& line : negative)
    if(project(line, key) && positiveKeys.count(key))
      return "a positive and a negative example agree on every argument the "
             "grammar can read (" + key.substr(0, key.size() - 1) + ")";
  return "";
}

std::string SyGuSGenerater::solve(const std::string& path, const std::string& infeasibility){
  if(infeasibility.empty())
    return runCVC5Sygus(path);
  print("\tSyGuS has no solution in its grammar, cvc5 not called: " + infeasibility);
  removeTempFile(path);
  return "";
}

std::string SyGuSGenerater::runCVC5Sygus(std::string sygusPath){
  const std::string result = useSubprocess ? runCVC5SygusSubprocess(sygusPath)
                                           : runCVC5SygusInProcess(sygusPath);
  printDebug("The Result from cvc5 is: " + result,3);
  removeTempFile(sygusPath);
  return result;
}

// Solve in-process through libcvc5's parser API: same problem file, same
// answer format, but no fork/exec per block and a real time limit instead of
// the old hardcoded `timeout 5`.
std::string SyGuSGenerater::runCVC5SygusInProcess(const std::string& sygusPath){
  printDebug("Running CVC5 in-process on " + sygusPath +
             " (tlimit " + std::to_string(sygusTimeoutMs) + "ms)",1);
  try{
    cvc5::TermManager tm;
    cvc5::Solver solver(tm);
    // Without this the parser refuses synth-fun; the cvc5 binary sets it from
    // --lang=sygus2.
    solver.setOption("sygus", "true");
    // tlimit is enforced only by the cvc5 driver binary; in the library it
    // is a no-op and a hard block searches until the core timeout kills it.
    // tlimit-per bounds each check, and this problem has one check-synth.
    solver.setOption("tlimit-per", std::to_string(sygusTimeoutMs));

    cvc5::parser::SymbolManager symbols(tm);
    cvc5::parser::InputParser parser(&solver, &symbols);
    parser.setFileInput(cvc5::modes::InputLanguage::SYGUS_2_1, sygusPath);

    std::ostringstream out;
    for(;;){
      cvc5::parser::Command command = parser.nextCommand();
      if(command.isNull())
        break;
      command.invoke(&solver, &symbols, out);
    }
    return out.str();
  }
  catch(const std::exception& e){
    printDebug(std::string("cvc5 failed: ")+e.what(),1);
    return "";
  }
}

std::string cvc5Executable(){
  if(const auto* path = std::getenv("SMART_CVC5"))
    return path;
  return SMART_CVC5_PATH;
}

std::string SyGuSGenerater::runCVC5SygusSubprocess(const std::string& sygusPath){
  const int seconds = std::max(1, (sygusTimeoutMs + 999) / 1000);
  std::string command = "timeout " + std::to_string(seconds) + " " +
      smart::helper::shellQuote(cvc5Executable()) + " --lang=sygus2 " +
      smart::helper::shellQuote(sygusPath);
  printDebug("Running CVC5 with command: " + command,1);
  std::string result;
  char buffer[128];
  FILE* pipe = popen(command.c_str(), "r");
  if(!pipe){
    print("Error: popen failed\n");
    return "";
  }
  try{
    while (fgets(buffer, sizeof(buffer), pipe) != nullptr) {
            result += buffer;
    }
  }
  catch(...){
    pclose(pipe);
    throw;
  }
  int exitCode = pclose(pipe);
  if(exitCode!=0){
    print("Error: cvc5 failed\n");
    return "";
  }
  printDebug("CVC5 Return code: " + std::to_string(exitCode),3);
  return result;
}

std::string SyGuSGenerater::createSynthesisFunction(const std::vector<Signal> signals,int latency)
{
    std::string synthFun="";
    std::string functionheader = createFunctionHeader(signals,latency);
    std::string functionGrammar = createFunctionGrammar(latency);
    synthFun = "( "+ functionheader + functionGrammar+")\n";
    return synthFun;
}

std::string SyGuSGenerater::createFunctionHeader(const std::vector<Signal> signals,int latency)
{
    std::string functionHeader = "synth-fun ";
    functionHeader += "inv ";
    functionHeader += "(";
    
    //add the signals to the function header
    for(auto signal : signals){
        if(signal.type == SignalType::BITS){
            functionHeader += "("+ signal.toSygusName() + " ";
            functionHeader += "(_ BitVec " + std::to_string(signal.lindex - signal.rindex + 1) + ")";
            functionHeader += ") ";
        }
        if(signal.type == SignalType::BOOLEAN){
            functionHeader += "("+signal.toSygusName() + " ";
            functionHeader += "Bool";
            functionHeader += ") ";
        }
    }

    //If this is a LTL synthesis function, then we need next signals
    if(latency > 0){
        for(auto signal:signals){
            if(signal.type == SignalType::BITS){
                functionHeader += "("+ signal.toSygusName() + "_"+ std::to_string(latency) + " ";
                functionHeader += "(_ BitVec " + std::to_string(signal.lindex - signal.rindex + 1) + ")";
                functionHeader += ") ";
            }
            if(signal.type == SignalType::BOOLEAN){
                functionHeader += "("+signal.toSygusName() + "_"+ std::to_string(latency) + " ";
                functionHeader += "Bool";
                functionHeader += ") ";
            }
        }
    }
    //end of the function header
    functionHeader += ") Bool\n";
    return functionHeader;
}

std::string SyGuSGenerater::createFunctionGrammar(int latency)
{
    std::string functionGrammar = "(\n";

    //functionGrammar += "(Expr Bool)";
    std::string functionGrammarDetail = "";
    if(latency > 0){
        functionGrammar += "(ExprX Bool)\n";
        functionGrammar += "(Atom Bool)\n";
        functionGrammar += "(AtomX Bool)\n";
        functionGrammarDetail += createExprXGrammar();
        functionGrammarDetail += createAtomGrammar(true);
        functionGrammarDetail += createAtomXGrammar(latency);   
    }
    else{
        functionGrammar += "(Expr Bool) ";
        functionGrammar += "(Atom Bool)\n";
        functionGrammarDetail += createExprGrammar();
        functionGrammarDetail += createAtomGrammar(false);
    }

    for(auto signals : sameTypeSignals){
        if(signals.first.first == SignalType::BITS){
            //assert(signals.second.size() > 1);
            functionGrammarDetail += createMixBvGrammar(signals.second,0);
            functionGrammar += "(";
            functionGrammar += "MixBv"+std::to_string(signals.first.second)+" ";
            functionGrammar += " (_ ";
            functionGrammar += "BitVec ";
            functionGrammar += std::to_string(signals.first.second);
            functionGrammar += "))\n";
        }   
    }
    if(latency > 0){
        for(auto signals : sameTypeSignals){
            if(signals.first.first == SignalType::BITS){
                //assert(signals.second.size() > 1);
                functionGrammarDetail += createMixBvGrammar(signals.second,latency);
                functionGrammar += "(";
                functionGrammar += "MixBvX"+std::to_string(signals.first.second)+" ";
                functionGrammar += " (_ ";
                functionGrammar += "BitVec ";
                functionGrammar += std::to_string(signals.first.second);
                functionGrammar += "))\n";
            }
        }
    }
    if(bvPredicateMode == BvPredicateMode::Unsigned){
        for(const auto& typeSignals : sameTypeSignals){
            if(typeSignals.first.first != SignalType::BITS ||
               typeSignals.second.size() < 2)
                continue;
            functionGrammarDetail += createCmpBvGrammar(typeSignals.second,0);
            functionGrammar += "(CmpBv" +
                               std::to_string(typeSignals.first.second) +
                               " (_ BitVec " +
                               std::to_string(typeSignals.first.second) + "))\n";
        }
        if(latency > 0){
            for(const auto& typeSignals : sameTypeSignals){
                if(typeSignals.first.first != SignalType::BITS ||
                   typeSignals.second.size() < 2)
                    continue;
                functionGrammarDetail +=
                    createCmpBvGrammar(typeSignals.second,latency);
                functionGrammar += "(CmpBvX" +
                                   std::to_string(typeSignals.first.second) +
                                   " (_ BitVec " +
                                   std::to_string(typeSignals.first.second) +
                                   "))\n";
            }
        }
    }
    functionGrammar += ")\n";
    functionGrammar += "(\n";
    functionGrammar += functionGrammarDetail;
    functionGrammar += ")\n";

    return functionGrammar;
}

std::string SyGuSGenerater::createSingleBvGrammar(Signal signal)
{   
    std::string startName = "Single_"+signal.toSygusName();

    std::string bvGrammar=std::string("("+startName+" (_ BitVec " + std::to_string(signal.getWidth()) + ") \n") +std::string("    ( \n");
    bvGrammar += std::string("\t")+signal.toSygusName()+"\n";
    bvGrammar += std::string("\t(bvneg ")+ startName + ")\n";
    bvGrammar += std::string("\t(bvnot ")+ startName + ")\n";
    bvGrammar += std::string("\t(bvand ")+ startName + " " + startName + ")\n";
    bvGrammar += std::string("\t(bvor ")+ startName + " " + startName + ")\n";
    bvGrammar += std::string("\t(bvxor ")+ startName + " " + startName + ")\n";
    bvGrammar += std::string("\t(bvadd ")+ startName + " " + startName + ")\n";
    bvGrammar += std::string("\t(bvsub ")+ startName + " " + startName + ")\n";
    bvGrammar += std::string("\t(bvmul ")+ startName + " " + startName + ")\n";
    // bvGrammar += std::string("\t(bvudiv ")+ startName + " " + startName + ")\n";
    // bvGrammar += std::string("\t(bvlshr ")+ startName + " " + startName + ")\n";
    // bvGrammar += std::string("\t(bvshl ")+ startName + " " + startName + ")\n";
    bvGrammar += std::string("\t)\n")+
    std::string(")\n");
    return bvGrammar;
}

std::string SyGuSGenerater::createMixBvGrammar(std::vector<Signal> signals, int latency){
    std::string mixBvGrammar = "";
    if(latency == 0){
        
        std::string startName = "MixBv"+std::to_string(signals[0].getWidth());
        mixBvGrammar += std::string("("+startName+" (_ BitVec " + std::to_string(signals[0].getWidth()) + ")\n") +std::string("    (\n");
        for(auto signal : signals){
            mixBvGrammar += std::string("\t")+signal.toSygusName()+"\n";
        }
        mixBvGrammar += std::string("\t(bvneg ")+ startName + ")\n";
        mixBvGrammar += std::string("\t(bvnot ")+ startName + ")\n";
        mixBvGrammar += std::string("\t(bvand ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvor ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvadd ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvsub ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvmul ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t)\n")+
        std::string(")\n");
    }
    else{
        std::string startName = "MixBvX"+std::to_string(signals[0].getWidth());
        mixBvGrammar += std::string("("+startName+" (_ BitVec " + std::to_string(signals[0].getWidth()) + ")\n") +std::string("    (\n");
        for(auto signal : signals){
            mixBvGrammar += std::string("\t")+signal.toSygusName()+"_"+std::to_string(latency)+"\n";
        }
        mixBvGrammar += std::string("\t(bvneg ")+ startName + ")\n";
        mixBvGrammar += std::string("\t(bvnot ")+ startName + ")\n";
        mixBvGrammar += std::string("\t(bvand ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvor ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvadd ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvsub ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t(bvmul ")+ startName + " " + startName + ")\n";
        mixBvGrammar += std::string("\t)\n")+
        std::string(")\n");
    }
    
    return mixBvGrammar;
}

std::string SyGuSGenerater::createCmpBvGrammar(
    const std::vector<Signal>& signals, int latency)
{
    assert(!signals.empty());
    const int width = signals.front().lindex - signals.front().rindex + 1;
    const std::string suffix = latency == 0 ? "" : "X";
    const std::string startName =
        "CmpBv" + suffix + std::to_string(width);
    std::string grammar = "(" + startName + " (_ BitVec " +
                          std::to_string(width) + ") \n" + "    ( \n";
    for(auto signal : signals){
        grammar += "\t" + signal.toSygusName();
        if(latency > 0) grammar += "_" + std::to_string(latency);
        grammar += "\n";
    }
    grammar += "\t)\n)\n";
    return grammar;
}

std::string SyGuSGenerater::createBvPredicateProductions(int latency) const
{
    if(bvPredicateMode == BvPredicateMode::Off) return "";

    std::string productions;
    for(const auto& typeSignals : sameTypeSignals){
        if(typeSignals.first.first != SignalType::BITS ||
           typeSignals.second.size() < 2)
            continue;
        const std::string nonterminal =
            "CmpBv" + std::string(latency == 0 ? "" : "X") +
            std::to_string(typeSignals.first.second);
        productions += "\t(= " + nonterminal + " " + nonterminal + ")\n";
        productions +=
            "\t(bvult " + nonterminal + " " + nonterminal + ")\n";
        productions +=
            "\t(bvule " + nonterminal + " " + nonterminal + ")\n";
    }
    return productions;
}

std::string SyGuSGenerater::createAtomGrammar(bool isLTL)
{   
    std::string boolGra =
        std::string("(Atom Bool\n")+
        std::string("\t(\n");

    if(!isLTL){
        boolGra += std::string("\t(= Atom Atom)\n");
    }    
    boolGra +=
    std::string("\t(not Atom)\n")+
    std::string("\t(and Atom Atom)\n")+
    std::string("\t(or Atom Atom)\n");
    
    //add the important checker for True return
    boolGra += createKeyGrammar(0);
    boolGra += createBvPredicateProductions(0);
    boolGra += std::string("\t)\n")+ std::string(")\n");
    return boolGra;
}

std::string SyGuSGenerater::createAtomXGrammar(int latency)
{   
    std::string boolXGra =
    std::string("(AtomX Bool\n")+
    std::string("\t(\n")+
    //std::string("; true false\n")+
    std::string("\t(= AtomX AtomX)\n")+
    std::string("\t(not AtomX)\n")+
    std::string("\t(and AtomX AtomX)\n")+
    std::string("\t(or AtomX AtomX)\n");

    // //add the important checker for True return
    boolXGra += createKeyGrammar(latency);
    boolXGra += createBvPredicateProductions(latency);
    boolXGra += std::string("\t)\n")+ std::string(")\n");
    return boolXGra;
}

std::string SyGuSGenerater::createExprGrammar()
{
    std::string exprGra =
    std::string("(Expr Bool\n")+
    std::string("\t(\n")+
    std::string("\t Atom\n")+
    std::string("\t (=> Atom Atom)\n");
    exprGra += std::string("\t)\n")+ std::string(")\n");
    return exprGra;
}

std::string SyGuSGenerater::createExprXGrammar()
{
    std::string exprXGra =
    std::string("(ExprX Bool\n")+
    std::string("\t(\n")+
    std::string("\t (=> Atom Atom)\n")+
    std::string("\t (=> Atom AtomX)\n");
    exprXGra += std::string("\t)\n")+ std::string(")\n");
    return exprXGra;
}

std::string SyGuSGenerater::sygusSort(const Signal& signal) const
{
    if(signal.type == SignalType::BITS)
        return "(_ BitVec " + std::to_string(signal.lindex - signal.rindex + 1) + ")";
    return "Bool";
}

// One `(inv ...)` argument list.
//
// An undefined value means "any value of this signal gives the same
// behaviour" — which is what EBMC reports when a counterexample does not
// depend on a signal. Throwing the whole constraint away for it (what this
// code used to do) loses everything the OTHER signals in that state say, and
// on a design with wide signals that is most of the counterexamples: CEGIS
// then learns nothing and the same refuted candidate comes back every
// refinement round.
//
// Undefined positions are filled with a concrete zero instead. That is sound:
// if the state is reachable for EVERY value of the signal then it is reachable
// with zero, so any true invariant holds there — and because the counterexample
// violates the candidate for every value, the zero instantiation rules that
// candidate out, which is the whole point of feeding it back.
//
// Universally quantifying the position instead would say more, and was tried:
// it makes the SyGuS problem so much harder that the number of blocks
// returning any candidate at all inside the per-call limit dropped from 139
// to 9 on plena_data_flow_control_flat. Saying less, cheaply, is worth more
// here than saying everything.
std::string SyGuSGenerater::renderArguments(
    const std::vector<std::vector<Value*>>& values, int index,
    std::vector<std::string>& bound) const
{
    (void)bound;  // no quantified positions any more; kept for the signature
    std::string arguments;
    for(std::size_t i = 0; i < values.size(); ++i){
        Value* value = values[i][index];
        if(value->isUndefined() && i < signals.size()){
            const Signal& signal = signals[i];
            if(signal.type == SignalType::BITS){
                const int width = signal.lindex - signal.rindex + 1;
                arguments += "#b" + std::string(width > 0 ? width : 1, '0') + " ";
            }
            else{
                arguments += "false ";
            }
        }
        else{
            arguments += value->toSyGusString() + " ";
        }
    }
    return arguments;
}

std::string SyGuSGenerater::createConstraint(bool constraintType,int index)
{
    const auto& selected = constraintType ? constraints : falseConstraints;
    assert(index >= 0 && !selected.empty() &&
           static_cast<std::size_t>(index) < selected[0].size());

    std::vector<std::string> bound;
    const std::string arguments =
        renderArguments(constraintType ? constraints : falseConstraints, index, bound);

    std::string constraintLine = "(constraint ";
    if(!bound.empty()){
        constraintLine += "(forall (";
        for(const auto& variable : bound) constraintLine += variable;
        constraintLine += ") ";
    }
    constraintLine += "(=(inv " + arguments + ") ";
    constraintLine += constraintType ? "true" : "false";
    constraintLine += ")";
    if(!bound.empty()) constraintLine += ")";
    constraintLine += ")\n";
    return constraintLine;
}

std::string SyGuSGenerater::createLTLConstraint(bool constraintType,int index,int latency)
{
    // printDebug("Creating "+std::to_string(constraintType)+" LTL Constraint at index "+std::to_string(index)+" with latency "+std::to_string(latency),3);
    assert(index >= 0 && static_cast<std::size_t>(index) < constraints[0].size());
    assert(latency >= 0 &&
           static_cast<std::size_t>(index + latency) < constraints[0].size());
    std::string constraintLine;
    
    printDebug("PASS assertion",3);
    // Comment the line out unless EVERY value it is about to print is
    // defined. Both branches below read two states, not one, and an
    // undefined value prints as the literal token `unknown_Bool` /
    // `unknown_bits` — not valid SyGuS, so cvc5 rejects the whole problem and
    // the block dies rather than just losing this constraint. The check for
    // the second state used to be commented out; with 4-state simulation
    // traces (x before the first assignment) that is reachable in practice.
    const bool defined =
        constraintType
            ? (checkConstraintsDefined(index, true) &&
               checkConstraintsDefined(index + latency, true))
            : (checkConstraintsDefined(index, true) &&
               checkConstraintsDefined(index, false));
    if(!defined){
        constraintLine+="; ";
    }
    printDebug("After checking constraints defined",3);

    constraintLine += "(constraint (=(inv ";
    if(constraintType){   
        for(auto constraint : constraints){
            constraintLine += constraint[index]->toSyGusString() + " ";
        }
        for(auto constraint : constraints){
            constraintLine += constraint[index + latency]->toSyGusString() + " ";
        }
    }
    else{
        for(auto constraint : constraints){
            constraintLine += constraint[index]->toSyGusString() + " ";
        }
        for(auto constraint : falseConstraints){
            constraintLine += constraint[index]->toSyGusString() + " ";
        }
    }
    
    constraintLine += ") ";
    constraintLine += constraintType ? "true" : "false";
    constraintLine += "))\n";

    // Last line of defence: a placeholder token here would make the file
    // unparseable, which costs the whole block rather than one constraint.
    if(constraintLine.find("unknown_") != std::string::npos &&
       constraintLine.rfind("; ", 0) != 0){
        constraintLine = "; " + constraintLine;
    }
    return constraintLine;
}

std::string SyGuSGenerater::createKeyGrammar(int latency)
{   
    std::string trueGrammar = "";
    if(latency==0){
        //add true checker for each signal
        for(auto typeSignals : sameTypeSignals){
            SignalType signalType = typeSignals.first.first;
            if(signalType == SignalType::BOOLEAN){
                for(auto signal : typeSignals.second){
                    trueGrammar += "\t" + signal.toSygusName() + "\n";
                }
            }
            else if(signalType == SignalType::BITS){
                // trueGrammar += "\t(bvule  MixBv"+std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvuge MixBv" +std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvult MixBv" +std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvugt MixBv" +std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvslt MixBv" +std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvsgt MixBv" +std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvsle MixBv" +std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvsge MixBv" +std::to_string(signalWidth)+" MixBv"+std::to_string(signalWidth)+" )\n";
            }    
        }
    }
    else{
        for(auto typeSignals : sameTypeSignals){
            SignalType signalType = typeSignals.first.first;
            if(signalType == SignalType::BOOLEAN){
                for(auto signal : typeSignals.second){
                    trueGrammar += "\t" + signal.toSygusName()+"_"+std::to_string(latency) + "\n";
                }
            }
            else if(signalType == SignalType::BITS){
                // trueGrammar += "\t(not (= MixBv"+std::to_string(signalWidth)+" (_ bv0 "+std::to_string(signalWidth)+")))\n";
                // trueGrammar += "\t(= MixBvX"        +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvule  MixBvX"   +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvuge MixBvX"    +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvult MixBvX"    +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvugt MixBvX"    +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvslt MixBvX"    +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvsgt MixBvX"    +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvsle MixBvX"    +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
                // trueGrammar += "\t(bvsge MixBvX"    +std::to_string(signalWidth)+" MixBvX"+std::to_string(signalWidth)+" )\n";
            }    
        }
    }

    return trueGrammar;
}

bool SyGuSGenerater::checkConstraintsDefined(int index,bool trueConstrains)
{   
    if(trueConstrains){
        for(auto &constraint : constraints){
            if(constraint[index]->isUndefined()){
                return false;
            }
        }
        return true;
    }
    else{
        for(auto &constraint : falseConstraints){
            if(constraint[index]->isUndefined()){
                return false;
            }
        }
        return true;
    }

}
