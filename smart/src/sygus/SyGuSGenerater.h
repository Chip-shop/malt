#ifndef SYGUSGENERATER_H
#define SYGUSGENERATER_H
#include <string>
#include <vector>
#include <set>
#include <utility>
#include "Utils.h"
#include "Value.h"
#include "State.h"
std::string cvc5Executable();

class SyGuSGenerater
{
    public:
        SyGuSGenerater();
        ~SyGuSGenerater();
        
        void setSignals(std::vector<Signal>*);
        void addConstraints(std::vector<std::vector<Value*>>,bool);
        void addConstraints(State*,bool);
        void addConstraintComments(std::string,bool);

        // True iff at least one trace segment has enough positive cycles
        // (`length > latency`) to form a positive constraint at `latency`.
        bool hasUsablePositiveExamples(int latency) const;

        // Write the problem to `path`. Returns why its grammar cannot solve
        // it, or "" if it may: see solve().
        std::string printSysgusPath(std::string);
        std::string printLTLSygusPath(std::string,int);
        void debugPrint();

        // Solve the SyGuS problem in `path` and return cvc5's answer verbatim
        // (the `(define-fun inv ...)` block the caller parses).
        std::string runCVC5Sygus(std::string);

        // runCVC5Sygus for a problem this generator just printed, given the
        // verdict that print returned: a non-empty one returns "" at once,
        // without calling cvc5.
        std::string solve(const std::string& path, const std::string& infeasibility);

        // Per-call time limit, in milliseconds. Used to be a hardcoded
        // `timeout 5` on the command line.
        void setSygusTimeoutMs(int);
        // Shell out to the cvc5 BINARY instead of solving in-process. Kept as
        // an A/B switch: the two paths pose the same problem but do not always
        // pick the same solution out of the many that satisfy it.
        void setUseSubprocess(bool);
        // Keep the generated .sl file after solving (--keep-work).
        void setKeepTempFiles(bool);
        // Phase-1 BitVec predicates are deliberately opt-in. The string form
        // mirrors the user-facing option and leaves room for later modes.
        void setBvPredicateMode(const std::string&);

    private:
        //this corelates the signal and its values
        std::vector<Signal> signals;
        std::vector<std::vector<Value*>> constraints; 
        std::vector<std::vector<Value*>> falseConstraints;

        // Per-trace segment bounds within `constraints` so temporal windows
        // (i, i + latency) never cross from the end of one trace into the
        // start of the next independent trace.
        struct TraceSegment {
            int start = 0;
            int length = 0;
        };
        std::vector<TraceSegment> positiveSegments;

        std::map<int,std::string> comments;
        std::map<int,std::string> falseComments;

        //This map contains the same signal type signals
        std::map<std::pair<SignalType,int>,std::vector<Signal>> sameTypeSignals;
        std::map<Signal,std::vector<Value*>> signalValuesMap;
        std::map<std::string, std::string> bitSignalGrammerMap;


        int sygusTimeoutMs = 5000;
        bool useSubprocess = false;
        bool keepTempFiles = false;
        enum class BvPredicateMode { Off, Unsigned };
        BvPredicateMode bvPredicateMode = BvPredicateMode::Off;

        std::string runCVC5SygusInProcess(const std::string&);
        std::string runCVC5SygusSubprocess(const std::string&);
        void removeTempFile(const std::string&);

        std::string createSynthesisFunction(const std::vector<Signal>,int);
        std::string createFunctionHeader(const std::vector<Signal>,int);
        std::string createFunctionGrammar(int);
        std::string createAtomGrammar(bool);
        std::string createAtomXGrammar(int);
        std::string createExprGrammar();
        std::string createExprXGrammar();
        std::string createMixBvGrammar(const std::vector<Signal>,int);
        std::string createCmpBvGrammar(const std::vector<Signal>&,int);
        std::string createBvPredicateProductions(int) const;
        std::string createKeyGrammar(int);
        std::string createConstraint(bool,int);
        std::string createLTLConstraint(bool,int,int);
        // Render one `(inv ...)` argument list, filling undefined values with
        // concrete zeros instead of disqualifying the whole constraint.
        std::string renderArguments(const std::vector<std::vector<Value*>>&, int) const;
        bool checkConstraintsDefined(int,bool) const;
        // Which `inv` arguments a grammar term can depend on, in argument
        // order (signals, then their next-state copies for latency > 0).
        std::vector<bool> readableArguments(int latency) const;
        // infeasibility() for the given emitted constraint lines.
        std::string findInfeasibility(const std::vector<std::string>& positive,
                                      const std::vector<std::string>& negative,
                                      int latency) const;

        

};
#endif // SyGuSGenerater_H
