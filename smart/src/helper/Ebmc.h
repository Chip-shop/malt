#ifndef SMART_HELPER_EBMC_H
#define SMART_HELPER_EBMC_H

#include <string>
#include <vector>

namespace smart::helper {

struct EbmcOptions {
    std::string ebmc;
    std::string topModule;
    int bound = 10;
    bool unbounded = true;
    bool legacyOutput = false;
    int timeoutSeconds = 0;  // A synthesis block already has its own deadline.
    std::vector<std::string> extraFiles;
    std::size_t designFileIndex = 0;
    std::vector<std::string> defines;      // --define
    std::vector<std::string> includeDirs;  // --include-dir
    std::string scratchDir;                // optional scratch dir for logs/VCDs (never user RTL dir)
};

enum class EbmcStatus { Verified, Refuted, Unknown, TimedOut, Error };
const char* statusName(EbmcStatus status);

struct EbmcResult {
    EbmcStatus status;
    std::string detail;
    std::string counterexample{};  // Set only for the requested property and instance.
};

std::string ebmcExecutable();
// True when SMART runs with --allow-constant-oob-read (SMART_ALLOW_CONSTANT_OOB_READ=1):
// EBMC reads the out-of-range bits of a compile-time constant select as x.
bool allowConstantOobRead();
std::string ebmcCommand(const std::string& designFile, const EbmcOptions& options);
std::string freshPropertyLabel(const std::string& source,
                               const std::vector<std::string>& extraFiles);
EbmcResult checkProperty(const std::string& designFile, const EbmcOptions& options,
                         const std::string& label, const std::string& trace = {},
                         const std::string& preferredScope = {});

// Verifies that relocating `originalFile` to `relocatedFile` (inside a private
// empty scratch directory) with `relocatedIncludeDirs` produces identical
// `ebmc --preprocess` output to `originalFile` with `origIncludeDirs`.
// Fails closed (returns false, sets `*errorOut`) when `hasEarlierFiles` is true,
// when either `--preprocess` run fails/times out, or when outputs differ.
bool verifyLegacyRelocationParity(const std::string& ebmcPath,
                                  const std::string& originalFile,
                                  const std::string& relocatedFile,
                                  const std::vector<std::string>& defines,
                                  const std::vector<std::string>& origIncludeDirs,
                                  const std::vector<std::string>& relocatedIncludeDirs,
                                  bool hasEarlierFiles,
                                  int timeoutSeconds,
                                  std::string* errorOut);

}  // namespace smart::helper

#endif
