#include "AssertionWriter.h"

#include "CstExport.h"
#include "../Version.h"
#include "../helper/EbmcResident.h"

#include <algorithm>
#include <atomic>
#include <chrono>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <thread>

namespace smart {
namespace emit {
namespace {

namespace fs = std::filesystem;

std::string readFile(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot read " + path);
    std::ostringstream text;
    text << in.rdbuf();
    return text.str();
}

std::string formatAssertionsBlock(const std::vector<std::string>& assertions,
                                  const std::string& clock,
                                  const std::string& label) {
    std::ostringstream injected;
    injected << "\n";
    for (const auto& assertion : assertions) {
        injected << "    ";
        if (clock.empty()) injected << "always_comb ";
        if (!label.empty()) injected << label << ": ";
        if (clock.empty())
            injected << "assert (" << helper::normalizeUnclockedExpression(assertion) << ");\n";
        else
            injected << "assert property (@(posedge " << clock << ") " << assertion << ");\n";
    }
    return injected.str();
}

std::string formatAssumesBlock(const std::vector<std::string>& assumes,
                               const std::string& clock,
                               bool withComment) {
    std::ostringstream injected;
    injected << "\n";
    if (withComment) {
        injected << "    // Active CLI assumptions under which the assertions below were verified:\n";
    }
    for (const auto& assume : assumes) {
        injected << "    ";
        if (clock.empty())
            injected << "always_comb assume (" << helper::normalizeUnclockedExpression(assume) << ");\n";
        else
            injected << "assume property (@(posedge " << clock << ") " << assume << ");\n";
    }
    return injected.str();
}

std::string insertBeforeEndmoduleCST(const std::string& source,
                                     const std::string& moduleName,
                                     const std::string& block) {
    const std::size_t endmodule = findModuleEndmoduleOffsetCST(source, moduleName);
    return source.substr(0, endmodule) + block + source.substr(endmodule);
}

std::vector<std::string> assembleDesignFiles(const std::string& designFile,
                                             const CheckOptions& options) {
    if (designFile.empty()) return options.extraFiles;
    if (options.designFileIndex > options.extraFiles.size())
        throw std::runtime_error("invalid EBMC design file index");
    auto files = options.extraFiles;
    files.insert(files.begin() + static_cast<std::ptrdiff_t>(options.designFileIndex), designFile);
    return files;
}

std::string freshLabelForFiles(const std::vector<std::string>& files) {
    if (files.empty()) return "__crisp_smart_property";
    return helper::freshPropertyLabel(std::string{}, files);
}

}  // namespace

std::string ebmcCommand(const std::string& designFile, const CheckOptions& options) {
    return helper::ebmcCommand(designFile, options);
}

std::string fileDeclaringModule(const std::vector<std::string>& files,
                                const std::string& name) {
    for (const auto& file : files) {
        std::error_code error;
        if (!fs::exists(file, error)) continue;
        const auto source = readFile(file);
        if (sourceDeclaresModuleCST(source, name)) return file;
    }
    return {};
}

std::string injectAssertions(const std::string& source, const std::string& top,
                             const std::vector<std::string>& assertions,
                             const std::string& clock, const std::string& label) {
    if (assertions.empty()) return source;
    return insertBeforeEndmoduleCST(source, top, formatAssertionsBlock(assertions, clock, label));
}

std::string injectAssumptions(const std::string& source, const std::string& top,
                              const std::vector<std::string>& assumes,
                              const std::string& clock) {
    if (assumes.empty()) return source;
    return insertBeforeEndmoduleCST(source, top, formatAssumesBlock(assumes, clock, false));
}

std::vector<CheckResult> checkAssertions(const std::string& designFile,
                                         const std::vector<std::string>& assertions,
                                         const CheckOptions& options) {
    std::vector<CheckResult> results(assertions.size());
    if (assertions.empty()) return results;

    if (!options.scratchDir.empty())
        fs::create_directories(options.scratchDir);

    const std::string targetModule =
        options.injectModule.empty() ? options.topModule : options.injectModule;
    const std::string assumeModule =
        options.assumeModule.empty() ? options.topModule : options.assumeModule;
    const std::string assumeClock =
        options.assumeClock.empty() ? options.clock : options.assumeClock;

    const int workers =
        std::max(1, std::min<int>(options.jobs, static_cast<int>(assertions.size())));

    // Preferred path: EBMC 6.3 --resident-worker with JSON `inject` and zero RTL copying.
    if (!options.legacyOutput && helper::supportsResidentWorker(options.ebmc)) {
        const auto allFiles = assembleDesignFiles(designFile, options);
        const auto label = freshLabelForFiles(allFiles);

        std::atomic<std::size_t> next{0};
        std::vector<std::thread> pool;
        pool.reserve(workers);

        for (int worker = 0; worker < workers; ++worker) {
            pool.emplace_back([&] {
                helper::ResidentOpenOptions openOpts;
                openOpts.ebmc = options.ebmc;
                openOpts.files = allFiles;
                openOpts.topModule = options.topModule;
                openOpts.defines = options.defines;
                openOpts.includeDirs = options.includeDirs;
                openOpts.scratchDir = options.scratchDir;
                openOpts.allowConstantOobRead = helper::allowConstantOobRead();

                helper::EbmcResident resident(openOpts);
                std::string openError;
                bool opened = resident.open(&openError);
                if (opened && !options.assumes.empty()) {
                    try {
                        resident.setAssumptions(assumeModule, options.assumes, assumeClock);
                    } catch (const std::exception& e) {
                        opened = false;
                        openError = e.what();
                    }
                }

                for (;;) {
                    const std::size_t index = next.fetch_add(1);
                    if (index >= assertions.size()) return;

                    CheckResult& result = results[index];
                    result.assertion = assertions[index];

                    const auto start = std::chrono::steady_clock::now();
                    if (!opened) {
                        result.status = CheckStatus::Error;
                        result.detail = openError;
                    } else {
                        if (!resident.isOpen()) {
                            std::string reopenErr;
                            opened = resident.open(&reopenErr);
                            if (!opened) {
                                result.status = CheckStatus::Error;
                                result.detail = reopenErr;
                                result.seconds = std::chrono::duration<double>(
                                                     std::chrono::steady_clock::now() - start)
                                                     .count();
                                continue;
                            }
                        }

                        helper::ResidentCheckOptions checkOpts;
                        checkOpts.unbounded = options.unbounded;
                        checkOpts.bound = options.bound;
                        checkOpts.timeoutSeconds = options.timeoutSeconds;

                        const auto checked = resident.checkAssertion(
                            targetModule, assertions[index], options.clock, label, checkOpts);
                        result.status = checked.status;
                        result.detail = checked.detail;
                    }

                    result.seconds = std::chrono::duration<double>(
                                         std::chrono::steady_clock::now() - start)
                                         .count();
                }
            });
        }
        for (auto& thread : pool) thread.join();
        return results;
    }

    // Legacy / non-resident fallback: inject into a scratch copy via slang CST.
    CheckOptions fallbackOpts = options;
    std::string actualDesignFile = designFile;
    if (actualDesignFile.empty()) {
        actualDesignFile = fileDeclaringModule(fallbackOpts.extraFiles, targetModule);
        if (actualDesignFile.empty()) {
            for (std::size_t i = 0; i < assertions.size(); ++i) {
                results[i].assertion = assertions[i];
                results[i].status = CheckStatus::Error;
                results[i].detail = "cannot locate module " + targetModule;
            }
            return results;
        }
        const auto it = std::find(fallbackOpts.extraFiles.begin(),
                                  fallbackOpts.extraFiles.end(), actualDesignFile);
        fallbackOpts.designFileIndex =
            static_cast<std::size_t>(it - fallbackOpts.extraFiles.begin());
        fallbackOpts.extraFiles.erase(it);
    }

    // Preserve relative includes for the copied target file when possible.
    const auto origDir = fs::path(actualDesignFile).parent_path();
    if (!origDir.empty()) {
        const auto origDirAbs = fs::absolute(origDir).string();
        if (std::find(fallbackOpts.includeDirs.begin(), fallbackOpts.includeDirs.end(),
                      origDirAbs) == fallbackOpts.includeDirs.end()) {
            fallbackOpts.includeDirs.insert(fallbackOpts.includeDirs.begin(), origDirAbs);
        }
    }

    auto source = readFile(actualDesignFile);
    if (!fallbackOpts.assumes.empty()) {
        if (assumeModule == targetModule) {
            source = insertBeforeEndmoduleCST(
                source, assumeModule, formatAssumesBlock(fallbackOpts.assumes, assumeClock, false));
        } else {
            const auto assumeFile = fileDeclaringModule(fallbackOpts.extraFiles, assumeModule);
            if (!assumeFile.empty()) {
                const auto assumeCopy = (fs::path(fallbackOpts.scratchDir) /
                    (fs::path(assumeFile).stem().string() + "_assumes" +
                     fs::path(assumeFile).extension().string())).string();
                std::ofstream out(assumeCopy);
                out.exceptions(std::ios::failbit | std::ios::badbit);
                out << insertBeforeEndmoduleCST(
                    readFile(assumeFile), assumeModule,
                    formatAssumesBlock(fallbackOpts.assumes, assumeClock, false));
                out.close();
                for (auto& f : fallbackOpts.extraFiles) {
                    if (f == assumeFile) f = assumeCopy;
                }
            }
        }
    }

    const auto label = helper::freshPropertyLabel(source, fallbackOpts.extraFiles);
    const auto stem = fs::path(actualDesignFile).stem().string();
    const auto extension = fs::path(actualDesignFile).extension().string();

    std::atomic<std::size_t> next{0};
    std::vector<std::thread> pool;
    pool.reserve(workers);
    for (int worker = 0; worker < workers; ++worker) {
        pool.emplace_back([&] {
            for (;;) {
                const std::size_t index = next.fetch_add(1);
                if (index >= assertions.size()) return;

                CheckResult& result = results[index];
                result.assertion = assertions[index];

                const auto start = std::chrono::steady_clock::now();
                const auto candidate = fallbackOpts.scratchDir + "/" + stem + "_check" +
                                       std::to_string(index) + extension;
                try {
                    std::ofstream out(candidate);
                    out.exceptions(std::ios::failbit | std::ios::badbit);
                    out << injectAssertions(source, targetModule,
                                            {assertions[index]}, fallbackOpts.clock, label);
                    out.close();

                    const auto checked = helper::checkProperty(candidate, fallbackOpts, label);
                    result.status = checked.status;
                    result.detail = checked.detail;
                } catch (const std::exception& e) {
                    result.status = CheckStatus::Error;
                    result.detail = e.what();
                }

                result.seconds = std::chrono::duration<double>(
                                     std::chrono::steady_clock::now() - start)
                                     .count();

                if (result.status == CheckStatus::Verified) {
                    std::error_code error;
                    fs::remove(candidate, error);
                }
            }
        });
    }
    for (auto& thread : pool) thread.join();

    return results;
}

void writeAssertionFile(const std::string& designFile, const std::string& output,
                        const std::string& top,
                        const std::vector<std::string>& assertions,
                        const std::string& configJson,
                        VerificationMode verification, int bound,
                        const std::string& clock,
                        const std::vector<std::string>& assumes,
                        const std::string& assumeModule,
                        const std::string& assumeClock) {
    const auto source = readFile(designFile);

    std::ostringstream header;
    header << "// Generated by SMART " << smart::version() << ": "
           << assertions.size() << " ";
    switch (verification) {
        case VerificationMode::KInduction:
            header << "k-induction-proved invariant";
            break;
        case VerificationMode::Bounded:
            header << "bounded-verified assertion";
            break;
        case VerificationMode::Unchecked:
            header << "unverified candidate assertion";
            break;
    }
    header << (assertions.size() == 1 ? "" : "s") << " added to module " << top
           << ".\n";
    if (verification == VerificationMode::Bounded)
        header << "// Holds only through bound " << bound
               << "; this output is not an invariant.\n";
    if (verification == VerificationMode::Unchecked)
        header << "// Final formal checking was disabled; prove before use.\n";

    const bool assumesInThisModule =
        !assumes.empty() && (assumeModule.empty() || assumeModule == top);
    if (!assumes.empty() && !assumesInThisModule) {
        header << "// Active CLI assumptions on module " << assumeModule << ":\n";
        for (const auto& assume : assumes)
            header << "//   assume: " << assume << "\n";
    }

    header << "//\n"
           << "// Settings that produced this file:\n";
    std::istringstream configLines(configJson);
    std::string line;
    while (std::getline(configLines, line)) header << "//   " << line << "\n";
    header << "\n";

    std::string body = source;
    if (assumesInThisModule && !assertions.empty()) {
        const std::string effectiveAssumeClock =
            assumeClock.empty() ? clock : assumeClock;
        const std::string combined =
            formatAssumesBlock(assumes, effectiveAssumeClock, true) +
            formatAssertionsBlock(assertions, clock, {});
        body = insertBeforeEndmoduleCST(source, top, combined);
    } else if (assumesInThisModule) {
        const std::string effectiveAssumeClock =
            assumeClock.empty() ? clock : assumeClock;
        body = insertBeforeEndmoduleCST(
            source, top, formatAssumesBlock(assumes, effectiveAssumeClock, true));
    } else {
        body = injectAssertions(source, top, assertions, clock);
    }

    std::ofstream out(output);
    if (!out) throw std::runtime_error("cannot write " + output);
    out << header.str() << body;
}

}  // namespace emit
}  // namespace smart
