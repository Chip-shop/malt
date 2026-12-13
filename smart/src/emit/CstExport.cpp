#include "CstExport.h"

#include <filesystem>
#include <fstream>
#include <optional>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <vector>

#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/parsing/Lexer.h"
#include "slang/parsing/Parser.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/syntax/SyntaxVisitor.h"
#include "slang/text/SourceManager.h"
#include "slang/util/Bag.h"

namespace smart {
namespace emit {
namespace {

namespace fs = std::filesystem;
using namespace slang;
using namespace slang::parsing;
using namespace slang::syntax;

std::string normalizeDefineForSlang(const std::string& define) {
    if (define.find('=') == std::string::npos) return define + "=";
    return define;
}

bool moduleNameMatches(std::string_view tokenValue, std::string_view target) {
    if (tokenValue == target) return true;
    if (!target.empty() && target.front() == '\\' && tokenValue == target.substr(1))
        return true;
    if (!tokenValue.empty() && tokenValue.front() == '\\' && tokenValue.substr(1) == target)
        return true;
    return false;
}

std::string macroNameOf(const std::string& define) {
    const auto eq = define.find('=');
    return eq == std::string::npos ? define : define.substr(0, eq);
}

Bag makeParseBag(const CstContext& ctx) {
    Bag bag;
    LexerOptions lexOpts;
    lexOpts.maxErrors = 64;
    bag.set(lexOpts);

    ParserOptions parseOpts;
    parseOpts.maxRecursionDepth = 2048;
    bag.set(parseOpts);

    PreprocessorOptions ppOpts;
    bool userDefinesFormal = false;
    for (const auto& define : ctx.defines) {
        if (macroNameOf(define) == "FORMAL") userDefinesFormal = true;
    }
    // Match EBMC's implicit `-D FORMAL` (bare macro -> empty body) unless the
    // user supplied their own FORMAL definition.
    if (!userDefinesFormal)
        ppOpts.predefines.push_back("FORMAL=");
    for (const auto& define : ctx.defines)
        ppOpts.predefines.push_back(normalizeDefineForSlang(define));
    bag.set(ppOpts);
    return bag;
}

void checkParseDiagnostics(const SourceManager& sm, const Diagnostics& diags,
                           const std::string& contextDesc) {
    DiagnosticEngine engine(sm);
    Diagnostics errors;
    for (const auto& d : diags) {
        if (engine.getSeverity(d.code, d.location) >= DiagnosticSeverity::Error)
            errors.push_back(d);
    }
    if (!errors.empty()) {
        throw std::runtime_error("slang CST parse error for " + contextDesc + ": " +
                                 DiagnosticEngine::reportAll(sm, errors));
    }
}

class ModuleFinder : public SyntaxVisitor<ModuleFinder> {
public:
    ModuleFinder(const SourceManager& sm, BufferID targetBuffer, std::string_view targetName)
        : sm_(sm), targetBuffer_(targetBuffer), targetName_(targetName) {}

    void handle(const ModuleDeclarationSyntax& syntax) {
        if (syntax.kind == SyntaxKind::ModuleDeclaration && syntax.header &&
            !syntax.header->name.isMissing() &&
            moduleNameMatches(syntax.header->name.valueText(), targetName_)) {
            const SourceLocation headerOrig =
                sm_.getFullyOriginalLoc(syntax.header->name.location());
            if (!targetBuffer_ || headerOrig.buffer() == targetBuffer_) {
                foundInTarget_ = true;
                if (syntax.endmodule.isMissing()) {
                    missingEndmodule_ = true;
                } else {
                    const SourceLocation rawEnd = syntax.endmodule.location();
                    if (sm_.isMacroLoc(rawEnd)) {
                        macroEndmodule_ = true;
                    } else {
                        const SourceLocation origEnd = sm_.getFullyOriginalLoc(rawEnd);
                        if (!origEnd || (targetBuffer_ && origEnd.buffer() != targetBuffer_)) {
                            foreignEndmodule_ = true;
                        } else if (endmoduleOffset_.has_value()) {
                            duplicateModule_ = true;
                        } else {
                            endmoduleOffset_ = origEnd.offset();
                        }
                    }
                }
            }
        }
        visitDefault(syntax);
    }

    bool foundInTarget() const { return foundInTarget_; }
    bool missingEndmodule() const { return missingEndmodule_; }
    bool macroEndmodule() const { return macroEndmodule_; }
    bool foreignEndmodule() const { return foreignEndmodule_; }
    bool duplicateModule() const { return duplicateModule_; }
    std::optional<std::size_t> endmoduleOffset() const { return endmoduleOffset_; }

private:
    const SourceManager& sm_;
    BufferID targetBuffer_;
    std::string_view targetName_;
    bool foundInTarget_ = false;
    bool missingEndmodule_ = false;
    bool macroEndmodule_ = false;
    bool foreignEndmodule_ = false;
    bool duplicateModule_ = false;
    std::optional<std::size_t> endmoduleOffset_;
};

std::string readFileText(const std::string& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot read " + path);
    std::ostringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

BufferID findTargetBuffer(const SyntaxTree& tree, const SourceManager& sm,
                          const std::string& targetFile, const std::vector<std::string>& orderedFiles) {
    const auto buffers = tree.getSourceBufferIds();
    for (std::size_t i = 0; i < orderedFiles.size() && i < buffers.size(); ++i) {
        if (orderedFiles[i] == targetFile) return buffers[i];
    }
    for (const auto buf : buffers) {
        std::error_code ec;
        if (fs::equivalent(sm.getFullPath(buf), targetFile, ec) && !ec)
            return buf;
    }
    return BufferID{};
}

}  // namespace

bool sourceDeclaresModuleCST(const std::string& source,
                             const std::string& moduleName,
                             const CstContext& ctx) {
    if (moduleName.empty()) return false;
    SourceManager sm;
    for (const auto& dir : ctx.includeDirs)
        (void)sm.addUserDirectories(dir);

    auto bag = makeParseBag(ctx);
    auto tree = SyntaxTree::fromText(source, sm, "<memory>", "", bag);
    if (!tree) return false;

    const auto buffers = tree->getSourceBufferIds();
    const BufferID targetBuf = buffers.empty() ? BufferID{} : buffers.front();
    ModuleFinder finder(sm, targetBuf, moduleName);
    tree->root().visit(finder);
    return finder.foundInTarget();
}

std::size_t findModuleEndmoduleOffsetCST(const std::string& source,
                                         const std::string& moduleName,
                                         const CstContext& ctx) {
    if (moduleName.empty())
        throw std::runtime_error("cannot locate module with empty name");

    SourceManager sm;
    for (const auto& dir : ctx.includeDirs)
        (void)sm.addUserDirectories(dir);

    auto bag = makeParseBag(ctx);
    auto tree = SyntaxTree::fromText(source, sm, "<memory>", "", bag);
    if (!tree)
        throw std::runtime_error("slang failed to parse source for module '" + moduleName + "'");

    checkParseDiagnostics(sm, tree->diagnostics(), "module '" + moduleName + "'");

    const auto buffers = tree->getSourceBufferIds();
    const BufferID targetBuf = buffers.empty() ? BufferID{} : buffers.front();
    ModuleFinder finder(sm, targetBuf, moduleName);
    tree->root().visit(finder);

    if (!finder.foundInTarget())
        throw std::runtime_error("module '" + moduleName + "' not found in the design");
    if (finder.macroEndmodule())
        throw std::runtime_error("endmodule for module '" + moduleName +
                                 "' comes from a macro expansion; cannot safely inject");
    if (finder.foreignEndmodule())
        throw std::runtime_error("endmodule for module '" + moduleName +
                                 "' comes from an included file; cannot safely inject");
    if (finder.duplicateModule())
        throw std::runtime_error("multiple active declarations of module '" + moduleName + "'");
    if (finder.missingEndmodule() || !finder.endmoduleOffset().has_value())
        throw std::runtime_error("no endmodule for module '" + moduleName + "'");

    const std::size_t offset = *finder.endmoduleOffset();
    if (offset > source.size() || source.compare(offset, 9, "endmodule") != 0)
        throw std::runtime_error("no endmodule for module '" + moduleName + "'");
    return offset;
}

bool fileDeclaresModuleCST(const std::string& targetFile,
                           const std::string& moduleName,
                           const CstContext& ctx) {
    if (moduleName.empty() || targetFile.empty()) return false;
    std::error_code ec;
    if (!fs::exists(targetFile, ec)) return false;

    std::vector<std::string> files = ctx.files;
    if (files.empty()) {
        files.push_back(targetFile);
    } else if (std::find(files.begin(), files.end(), targetFile) == files.end()) {
        files.push_back(targetFile);
    }

    SourceManager sm;
    for (const auto& dir : ctx.includeDirs)
        (void)sm.addUserDirectories(dir);

    auto bag = makeParseBag(ctx);
    std::vector<std::string_view> fileViews;
    fileViews.reserve(files.size());
    for (const auto& f : files) fileViews.emplace_back(f);

    auto treeOrErr = SyntaxTree::fromFiles(fileViews, sm, bag);
    if (!treeOrErr) return false;
    auto& tree = *treeOrErr;

    const BufferID targetBuf = findTargetBuffer(*tree, sm, targetFile, files);
    if (!targetBuf) return false;

    ModuleFinder finder(sm, targetBuf, moduleName);
    tree->root().visit(finder);
    return finder.foundInTarget();
}

std::size_t findModuleEndmoduleOffsetInFileCST(const std::string& targetFile,
                                               const std::string& moduleName,
                                               const CstContext& ctx) {
    if (moduleName.empty())
        throw std::runtime_error("cannot locate module with empty name");
    if (targetFile.empty())
        throw std::runtime_error("cannot locate module '" + moduleName + "' in empty file path");

    std::vector<std::string> files = ctx.files;
    if (files.empty()) {
        files.push_back(targetFile);
    } else if (std::find(files.begin(), files.end(), targetFile) == files.end()) {
        files.push_back(targetFile);
    }

    SourceManager sm;
    for (const auto& dir : ctx.includeDirs)
        (void)sm.addUserDirectories(dir);

    auto bag = makeParseBag(ctx);
    std::vector<std::string_view> fileViews;
    fileViews.reserve(files.size());
    for (const auto& f : files) fileViews.emplace_back(f);

    auto treeOrErr = SyntaxTree::fromFiles(fileViews, sm, bag);
    if (!treeOrErr) {
        throw std::runtime_error("cannot read " + std::string(treeOrErr.error().second) + ": " +
                                 treeOrErr.error().first.message());
    }
    auto& tree = *treeOrErr;

    checkParseDiagnostics(sm, tree->diagnostics(), "module '" + moduleName + "' in " + targetFile);

    const BufferID targetBuf = findTargetBuffer(*tree, sm, targetFile, files);
    if (!targetBuf)
        throw std::runtime_error("target file '" + targetFile + "' not found in syntax tree");

    ModuleFinder finder(sm, targetBuf, moduleName);
    tree->root().visit(finder);

    if (!finder.foundInTarget())
        throw std::runtime_error("module '" + moduleName + "' not found in " + targetFile);
    if (finder.macroEndmodule())
        throw std::runtime_error("endmodule for module '" + moduleName + "' in " + targetFile +
                                 " comes from a macro expansion; cannot safely inject");
    if (finder.foreignEndmodule())
        throw std::runtime_error("endmodule for module '" + moduleName + "' in " + targetFile +
                                 " comes from an included file; cannot safely inject");
    if (finder.duplicateModule())
        throw std::runtime_error("multiple active declarations of module '" + moduleName + "' in " +
                                 targetFile);
    if (finder.missingEndmodule() || !finder.endmoduleOffset().has_value())
        throw std::runtime_error("no endmodule for module '" + moduleName + "' in " + targetFile);

    const std::string source = readFileText(targetFile);
    const std::size_t offset = *finder.endmoduleOffset();
    if (offset > source.size() || source.compare(offset, 9, "endmodule") != 0)
        throw std::runtime_error("no endmodule for module '" + moduleName + "' in " + targetFile);
    return offset;
}

}  // namespace emit
}  // namespace smart
