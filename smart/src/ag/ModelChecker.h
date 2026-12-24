// ModelChecker: EBMC's answers about a design some of whose nets are cut.
//
// Cutting a net replaces its driver by a free input. Cutting a child's input
// ports leaves the child alone with any environment; cutting its output ports
// leaves the environment alone with any child. The design itself is never
// rewritten. This needs an EBMC with --cutpoint and the slang frontend.
//
// All of it may be used from several threads.

#ifndef SMART_AG_MODELCHECKER_H
#define SMART_AG_MODELCHECKER_H

#include <atomic>
#include <condition_variable>
#include <mutex>
#include <optional>
#include <string>
#include <vector>

namespace smart {
namespace ag {

struct Design {
    std::string top;
    std::vector<std::string> files, defines, includeDirs;
    std::string clock, reset;  // ports of the top; the reset may be empty
    bool resetActiveHigh = false;
};

struct Question {
    std::string monitor;  // one more module's source text, or empty
    std::string property;
    std::vector<std::string> cuts;
};

struct Proof {
    enum class Status { Proved, Refuted, Unknown } status = Status::Unknown;
    std::string counterexample;  // the path of a waveform, when Refuted
    int depth = 0;               // of the k-induction that proved it; 0: IC3
};

class ModelChecker {
public:
    // Waveforms and logs go to `workDir`. `timeoutSeconds` limits each proof.
    // At most `jobs` questions are worked on at a time, the others wait.
    ModelChecker(Design design, std::string ebmc, std::string workDir, int timeoutSeconds,
                 int jobs);

    static bool supportsCuts(const std::string& ebmc);

    // The design's own properties. Every proof rests on the assumed ones.
    struct Properties {
        std::vector<std::string> asserted, assumed;
    };
    // Cover properties are left out. Throws std::runtime_error if none is asserted.
    Properties properties();
    static Properties parseProperties(const std::string& output);  // of EBMC

    // Whether the design has a run of so many more cycles after the first one. If
    // its reset or its assumptions allow none, everything can be proved of it.
    // Nothing when out of time.
    std::optional<bool> hasRun(int cycles, int seconds = 0);

    // The shortest counterexample that ends at most `bound` cycles after the
    // first one, which is in reset. Throws std::runtime_error when EBMC gives
    // no verdict other than for lack of time.
    std::optional<std::string> refute(const Question& question, int bound, int seconds = 0);

    // The same, in up to 5 searches, each twice as deep as the one before. The time
    // limit is for all of them.
    std::optional<std::string> refuteFrom(const Question& question, int bound);

    // Races a search for counterexamples up to `bound` against k-induction and
    // IC3. A counterexample is as short as possible. `seconds`: another time limit.
    Proof prove(const Question& question, int bound, int seconds = 0);

    const Design& design() const { return design_; }
    int runs() const { return runs_; }
    double milliseconds() const { return static_cast<double>(microseconds_) / 1000; }

private:
    struct Verdict {
        std::size_t command = 0;
        std::string status;  // as EBMC prints it; empty when out of time
    };
    // The command up to the engine. `id` names the question's files.
    std::vector<std::string> command(const Question& question, int id) const;
    std::vector<std::string> searching(const Question& question, int id, int bound) const;
    std::string waveform(const Question& question, int id) const;
    // Runs the commands at the same time until one of them is conclusive.
    Verdict race(const std::vector<std::vector<std::string>>& commands, int id,
                 const std::string& property, int seconds);

    Design design_;
    std::string ebmc_, workDir_;
    int timeoutSeconds_;
    int idle_;  // jobs
    std::mutex mutex_;
    std::condition_variable freed_;
    std::atomic<int> questions_{0}, runs_{0};
    std::atomic<long long> microseconds_{0};
};

}  // namespace ag
}  // namespace smart

#endif  // SMART_AG_MODELCHECKER_H
