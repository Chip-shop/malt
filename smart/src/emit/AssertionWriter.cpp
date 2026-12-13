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
#include <unistd.h>

namespace smart {
namespace emit {
namespace {

namespace fs = std::filesystem;

std::atomic<std::uint64_t> gLegacyRelocSeq{1};

std::string readFile(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot read " + path);
    std::ostringstream text;
    text << in.rdbuf();
    return text.str();
}

void writeFileText(const std::string& path, const std::string& text) {
    std::ofstream out(path);
    out.exceptions(std::ios::failbit | std::ios::badbit);
    out << text;
    out.close();
}

std::string insertAtOffset(const std::string& source,
                           std::size_t offset,
                           const std::string& block) {
    return source.substr(0, offset) + block + source.substr(offset);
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

std::vector<std::string> appendIncludeDir(std::vector<std::string> dirs,
                                          const fs::path& parentDir) {
    if (!parentDir.empty()) {
        const auto absDir = fs::absolute(parentDir).string();
        if (std::find(dirs.begin(), dirs.end(), absDir) == dirs.end()) {
            dirs.push_back(absDir);
        }
    }
    return dirs;
}

std::vector<CheckResult> makeAllError(const std::vector<std::string>& assertions,
                                      const std::string& detail) {
    std::vector<CheckResult> results(assertions.size());
    for (std::size_t i = 0; i < assertions.size(); ++i) {
        results[i].assertion = assertions[i];
        results[i].status = CheckStatus::Error;
        results[i].detail = detail;
    }
    return results;
}

}  // namespace

std::string ebmcCommand(const std::string& designFile, const CheckOptions& options) {
    return helper::ebmcCommand(designFile, options);
}

std::string fileDeclaringModule(const std::vector<std::string>& files,
                                const std::string& name,
                                const CstContext& ctx) {
    CstContext effectiveCtx = ctx;
    if (effectiveCtx.files.empty()) effectiveCtx.files = files;
    for (const auto& file : files) {
        std::error_code error;
        if (!fs::exists(file, error)) continue;
        if (fileDeclaresModuleCST(file, name, effectiveCtx)) return file;
    }
    return {};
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

std::string formatAssumptionsBlock(const std::vector<std::string>& assumes,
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

std::string spliceBlocksAtOffsets(const std::string& source,
                                  std::size_t offA, const std::string& blockA,
                                  std::size_t offB, const std::string& blockB) {
    if (offA == offB)
        return source.substr(0, offA) + blockA + blockB + source.substr(offA);
    if (offA > offB) {
        std::string tmp = insertAtOffset(source, offA, blockA);
        return insertAtOffset(tmp, offB, blockB);
    }
    std::string tmp = insertAtOffset(source, offB, blockB);
    return insertAtOffset(tmp, offA, blockA);
}

std::string injectAssertions(const std::string& source, const std::string& top,
                             const std::vector<std::string>& assertions,
                             const std::string& clock, const std::string& label,
                             const CstContext& ctx) {
    if (assertions.empty()) return source;
    const std::size_t endmodule = findModuleEndmoduleOffsetCST(source, top, ctx);
    return insertAtOffset(source, endmodule, formatAssertionsBlock(assertions, clock, label));
}

std::string injectAssumptions(const std::string& source, const std::string& top,
                              const std::vector<std::string>& assumes,
                              const std::string& clock,
                              const CstContext& ctx) {
    if (assumes.empty()) return source;
    const std::size_t endmodule = findModuleEndmoduleOffsetCST(source, top, ctx);
    return insertAtOffset(source, endmodule, formatAssumptionsBlock(assumes, clock, false));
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
        options.assumeClock.has_value() ? *options.assumeClock : options.clock;

    const auto allFiles = assembleDesignFiles(designFile, options);
    const int workers =
        std::max(1, std::min<int>(options.jobs, static_cast<int>(assertions.size())));

    // Preferred path: EBMC 6.3 --resident-worker with JSON `inject` and zero RTL copying.
    if (!options.legacyOutput && helper::supportsResidentWorker(options.ebmc)) {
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

    // Legacy / non-resident fallback: relocate into a private empty scratch subdir
    // after verifying ebmc --preprocess parity, and inject via slang CST.
    CstContext cstCtx;
    cstCtx.files = allFiles;
    cstCtx.defines = options.defines;
    cstCtx.includeDirs = options.includeDirs;

    CheckOptions fallbackOpts = options;
    std::string actualDesignFile = designFile;
    if (actualDesignFile.empty()) {
        actualDesignFile = fileDeclaringModule(fallbackOpts.extraFiles, targetModule, cstCtx);
        if (actualDesignFile.empty())
            return makeAllError(assertions, "cannot locate module " + targetModule);
        const auto it = std::find(fallbackOpts.extraFiles.begin(),
                                  fallbackOpts.extraFiles.end(), actualDesignFile);
        fallbackOpts.designFileIndex =
            static_cast<std::size_t>(it - fallbackOpts.extraFiles.begin());
        fallbackOpts.extraFiles.erase(it);
    }

    const fs::path privateScratch =
        fs::path(fallbackOpts.scratchDir) /
        ("legacy_reloc_" + std::to_string(::getpid()) + "_" +
         std::to_string(gLegacyRelocSeq.fetch_add(1, std::memory_order_relaxed)));
    fs::create_directories(privateScratch);

    std::string source;
    std::size_t targetEndOffset = 0;
    bool injectAssumeInTargetFile = false;
    std::size_t assumeEndOffset = 0;
    std::string assumeBlock;
    std::vector<fs::path> cleanupDirs{privateScratch};

    try {
        source = readFile(actualDesignFile);
        targetEndOffset = findModuleEndmoduleOffsetInFileCST(actualDesignFile, targetModule, cstCtx);

        // Append origParent AFTER user -I (never prepend) and verify preprocess parity
        // at the exact candidate directory/filename before splicing.
        const auto origIncludeDirs = options.includeDirs;
        fallbackOpts.includeDirs =
            appendIncludeDir(origIncludeDirs, fs::path(actualDesignFile).parent_path());

        const bool hasEarlierFiles = fallbackOpts.designFileIndex > 0;
        const fs::path origFilename = fs::path(actualDesignFile).filename();

        if (!fallbackOpts.assumes.empty()) {
            assumeBlock = formatAssumptionsBlock(fallbackOpts.assumes, assumeClock, false);
            if (assumeModule == targetModule) {
                injectAssumeInTargetFile = true;
                assumeEndOffset = targetEndOffset;
            } else if (fileDeclaresModuleCST(actualDesignFile, assumeModule, cstCtx)) {
                injectAssumeInTargetFile = true;
                assumeEndOffset =
                    findModuleEndmoduleOffsetInFileCST(actualDesignFile, assumeModule, cstCtx);
            } else {
                const auto assumeFile =
                    fileDeclaringModule(fallbackOpts.extraFiles, assumeModule, cstCtx);
                if (assumeFile.empty()) {
                    std::error_code ignored;
                    fs::remove_all(privateScratch, ignored);
                    return makeAllError(
                        assertions,
                        "cannot locate module '" + assumeModule + "' for CLI --assume");
                }
                const auto assumePosInAll =
                    std::find(allFiles.begin(), allFiles.end(), assumeFile);
                const bool assumeHasEarlier =
                    assumePosInAll != allFiles.end() && assumePosInAll != allFiles.begin();

                const fs::path assumeSubdir = privateScratch / "assume_copy";
                fs::create_directories(assumeSubdir);
                const fs::path assumeCopy = assumeSubdir / fs::path(assumeFile).filename();
                const std::string assumeSrc = readFile(assumeFile);
                writeFileText(assumeCopy.string(), assumeSrc);

                fallbackOpts.includeDirs =
                    appendIncludeDir(fallbackOpts.includeDirs, fs::path(assumeFile).parent_path());

                std::string assumeParityErr;
                if (!helper::verifyLegacyRelocationParity(
                        fallbackOpts.ebmc, assumeFile, assumeCopy.string(),
                        fallbackOpts.defines, origIncludeDirs, fallbackOpts.includeDirs,
                        assumeHasEarlier, fallbackOpts.timeoutSeconds, &assumeParityErr)) {
                    std::error_code ignored;
                    fs::remove_all(privateScratch, ignored);
                    return makeAllError(assertions, assumeParityErr);
                }

                const std::size_t extAssumeOffset =
                    findModuleEndmoduleOffsetInFileCST(assumeFile, assumeModule, cstCtx);
                writeFileText(assumeCopy.string(),
                              insertAtOffset(assumeSrc, extAssumeOffset, assumeBlock));
                for (auto& f : fallbackOpts.extraFiles) {
                    if (f == assumeFile) f = assumeCopy.string();
                }
            }
        }
    } catch (const std::exception& e) {
        std::error_code ignored;
        fs::remove_all(privateScratch, ignored);
        return makeAllError(assertions, e.what());
    }

    const auto origIncludeDirs = options.includeDirs;
    const bool hasEarlierFiles = fallbackOpts.designFileIndex > 0;
    const auto label = helper::freshPropertyLabel(source, fallbackOpts.extraFiles);
    const fs::path origFilename = fs::path(actualDesignFile).filename();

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
                // Each candidate runs in its own isolated parent directory (`iso_<i>/cand/<origFilename>`)
                // and verifies `ebmc --preprocess` parity on that exact path before splicing.
                const fs::path isoRoot = privateScratch / ("iso_" + std::to_string(index));
                const fs::path candDir = isoRoot / "cand";
                std::error_code dirEc;
                fs::create_directories(candDir, dirEc);
                const auto candidate = (candDir / origFilename).string();
                try {
                    writeFileText(candidate, source);
                    std::string parityErr;
                    if (!helper::verifyLegacyRelocationParity(
                            fallbackOpts.ebmc, actualDesignFile, candidate,
                            fallbackOpts.defines, origIncludeDirs, fallbackOpts.includeDirs,
                            hasEarlierFiles, fallbackOpts.timeoutSeconds, &parityErr)) {
                        result.status = CheckStatus::Error;
                        result.detail = parityErr;
                        result.seconds = std::chrono::duration<double>(
                                             std::chrono::steady_clock::now() - start)
                                             .count();
                        std::error_code ignored;
                        fs::remove_all(isoRoot, ignored);
                        continue;
                    }

                    const std::string assertBlock =
                        formatAssertionsBlock({assertions[index]}, fallbackOpts.clock, label);
                    const std::string emitted = injectAssumeInTargetFile
                        ? spliceBlocksAtOffsets(source, assumeEndOffset, assumeBlock,
                                                targetEndOffset, assertBlock)
                        : insertAtOffset(source, targetEndOffset, assertBlock);
                    writeFileText(candidate, emitted);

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
                    fs::remove_all(isoRoot, error);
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
                        std::optional<std::string> assumeClock,
                        const CstContext& ctx) {
    const auto source = readFile(designFile);

    CstContext effectiveCtx = ctx;
    if (effectiveCtx.files.empty()) {
        effectiveCtx.files.push_back(designFile);
    } else if (std::find(effectiveCtx.files.begin(), effectiveCtx.files.end(), designFile) ==
               effectiveCtx.files.end()) {
        effectiveCtx.files.push_back(designFile);
    }

    const bool assumesInTop =
        !assumes.empty() && (assumeModule.empty() || assumeModule == top);
    const bool assumesInSameFileOtherModule =
        !assumes.empty() && !assumesInTop &&
        fileDeclaresModuleCST(designFile, assumeModule, effectiveCtx);
    const bool assumesExternal =
        !assumes.empty() && !assumesInTop && !assumesInSameFileOtherModule;

    std::string externalAssumeFile;
    if (assumesExternal) {
        externalAssumeFile = fileDeclaringModule(effectiveCtx.files, assumeModule, effectiveCtx);
    }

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

    if (assumesExternal) {
        header << "// CONDITIONAL PROOF: Verified under external CLI assumptions on module '"
               << assumeModule << "'";
        if (!externalAssumeFile.empty())
            header << " (declared in " << externalAssumeFile << ")";
        header << ":\n";
        for (const auto& assume : assumes)
            header << "//   assume: " << assume << "\n";
    }

    header << "//\n"
           << "// Settings that produced this file:\n";
    std::istringstream configLines(configJson);
    std::string line;
    while (std::getline(configLines, line)) header << "//   " << line << "\n";
    header << "\n";

    const std::string effectiveAssumeClock =
        assumeClock.has_value() ? *assumeClock : clock;

    std::string body = source;
    if (assumesInTop) {
        const std::size_t topEnd = findModuleEndmoduleOffsetInFileCST(designFile, top, effectiveCtx);
        std::string combined = formatAssumptionsBlock(assumes, effectiveAssumeClock, true);
        if (!assertions.empty())
            combined += formatAssertionsBlock(assertions, clock, {});
        body = insertAtOffset(source, topEnd, combined);
    } else if (assumesInSameFileOtherModule) {
        const std::size_t assumeEnd =
            findModuleEndmoduleOffsetInFileCST(designFile, assumeModule, effectiveCtx);
        const std::string assumeBlock = formatAssumptionsBlock(assumes, effectiveAssumeClock, true);
        if (!assertions.empty()) {
            const std::size_t topEnd =
                findModuleEndmoduleOffsetInFileCST(designFile, top, effectiveCtx);
            const std::string assertBlock = formatAssertionsBlock(assertions, clock, {});
            body = spliceBlocksAtOffsets(source, assumeEnd, assumeBlock, topEnd, assertBlock);
        } else {
            body = insertAtOffset(source, assumeEnd, assumeBlock);
        }
    } else if (!assertions.empty()) {
        const std::size_t topEnd = findModuleEndmoduleOffsetInFileCST(designFile, top, effectiveCtx);
        body = insertAtOffset(source, topEnd, formatAssertionsBlock(assertions, clock, {}));
    }

    std::ofstream out(output);
    if (!out) throw std::runtime_error("cannot write " + output);
    out << header.str() << body;
}

}  // namespace emit
}  // namespace smart
