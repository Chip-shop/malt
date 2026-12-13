#ifndef SMART_HELPER_EBMCRESIDENT_H
#define SMART_HELPER_EBMCRESIDENT_H

#include "Ebmc.h"

#include <cstdint>
#include <string>
#include <vector>

namespace smart::helper {

// Probes (and caches per executable path) whether `ebmcPath` supports EBMC's
// `--resident-worker` JSON-lines protocol. Empty `ebmcPath` uses ebmcExecutable().
bool supportsResidentWorker(const std::string& ebmcPath = {});

// Validates an unclocked assertion/assumption expression (rejecting temporal
// operators that require a clock) and rewrites a single outermost Boolean
// `lhs |-> rhs` into `(!(lhs) || (rhs))`.
// Throws std::runtime_error on unsupported temporal operators or unbalanced delimiters.
std::string normalizeUnclockedExpression(const std::string& expr);

// Formats a labeled concurrent `assert property` or `assume property` module item
// suitable for EBMC's resident-worker JSON `inject` array.
// `kind` must be "assert" or "assume".
std::string formatResidentPropertyItem(const std::string& kind,
                                       const std::string& label,
                                       const std::string& expr,
                                       const std::string& clock);

struct ResidentInjectItem {
    std::string module;
    std::string item;
};

struct ResidentPropertyVerdict {
    std::string identifier;
    std::string name;
    std::string status;
    std::string witnessPath;
    std::string reason;
    bool hasBound = false;
    std::size_t bound = 0;
};

struct ResidentCheckResponse {
    bool ok = false;
    bool timedOut = false;
    bool poisoned = false;
    int exitCode = -1;
    std::string errorKind;
    std::string errorMessage;
    std::vector<ResidentPropertyVerdict> properties;
};

struct ResidentOpenOptions {
    std::string ebmc;
    std::vector<std::string> files;
    std::string topModule;
    std::vector<std::string> defines;
    std::vector<std::string> includeDirs;
    std::string scratchDir;
    bool allowConstantOobRead = false;
};

struct ResidentCheckOptions {
    bool unbounded = true;
    int bound = 10;
    int timeoutSeconds = 0;  // 0 = no timeout
    std::vector<std::string> properties;  // optional --property filters
    std::string vcdPrefix;   // optional --vcd prefix (inside scratchDir)
    std::string logPath;     // optional per-check log path (inside scratchDir)
};

// Persistent client for `ebmc --resident-worker` over stdin/stdout JSON lines.
// Opens and elaborates the design ONCE, then serves repeated property checks
// with dynamic assertion/assumption injection and bounded timeouts.
// Destructor cleanly closes and reaps the child process (zero zombies).
class EbmcResident {
public:
    explicit EbmcResident(ResidentOpenOptions options);
    ~EbmcResident();

    EbmcResident(const EbmcResident&) = delete;
    EbmcResident& operator=(const EbmcResident&) = delete;

    // Spawns `ebmc --resident-worker` and executes `open_design`.
    // Returns true on success; on failure populates `*errorOut` and reaps child.
    bool open(std::string* errorOut = nullptr, int timeoutSeconds = 60);

    bool isOpen() const { return alive_ && !poisoned_; }
    bool isPoisoned() const { return poisoned_; }
    const std::string& ebmcVersion() const { return ebmcVersion_; }
    const std::string& resolvedTop() const { return resolvedTop_; }
    const ResidentOpenOptions& openOptions() const { return options_; }

    // Session-level assumption management (applied to every subsequent check).
    // Returns the assigned unique assumption label.
    std::string addAssumption(const std::string& module,
                              const std::string& expr,
                              const std::string& clock = {});
    bool removeAssumption(const std::string& label);
    void clearAssumptions();
    void setAssumptions(const std::string& module,
                        const std::vector<std::string>& exprs,
                        const std::string& clock = {});
    std::size_t assumptionCount() const { return assumptions_.size(); }

    // Low-level `check` request combining active session assumptions with `extraInject`.
    ResidentCheckResponse checkRaw(const std::vector<ResidentInjectItem>& extraInject,
                                   const ResidentCheckOptions& opts);

    // High-level assertion check matching smart::helper::checkProperty semantics.
    // Fail-closed: any inject/parse/protocol error returns EbmcStatus::Error.
    EbmcResult checkAssertion(const std::string& injectModule,
                              const std::string& expr,
                              const std::string& clock,
                              const std::string& label,
                              const ResidentCheckOptions& opts,
                              const std::string& traceDest = {},
                              const std::string& preferredScope = {});

    // Cleanly sends `close`, closes pipes, and reaps the worker process.
    void close();

private:
    struct ActiveAssumption {
        std::string label;
        ResidentInjectItem item;
    };

    bool spawnWorker(std::string* errorOut);
    enum class IoStatus { Ok, TimedOut, Eof, Error };
    IoStatus writeLineWithDeadline(const std::string& line,
                                   bool hasDeadline,
                                   std::int64_t deadlineSteadyMs,
                                   std::string* errorOut);
    IoStatus readLineWithDeadline(std::string& lineOut,
                                  bool hasDeadline,
                                  std::int64_t deadlineSteadyMs,
                                  std::string* errorOut);
    void killAndReap();
    std::string nextScratchLog(const std::string& tag);

    ResidentOpenOptions options_;
    int pid_ = -1;
    int inFd_ = -1;
    int outFd_ = -1;
    bool alive_ = false;
    bool poisoned_ = false;
    std::uint64_t sessionId_ = 0;
    std::uint64_t nextRequestId_ = 1;
    std::uint64_t nextAssumptionId_ = 1;
    std::string readBuffer_;
    std::string ebmcVersion_;
    std::string resolvedTop_;
    std::vector<ActiveAssumption> assumptions_;
};

}  // namespace smart::helper

#endif  // SMART_HELPER_EBMCRESIDENT_H
