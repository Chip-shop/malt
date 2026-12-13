#include "SimPrep.h"

#include "../helper/Shell.h"

#include <cstdlib>
#include <filesystem>
#include <fstream>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include <sys/wait.h>

#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/parsing/Lexer.h"
#include "slang/parsing/Parser.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxPrinter.h"
#include "slang/syntax/SyntaxRewriter.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/syntax/SyntaxVisitor.h"
#include "slang/text/SourceManager.h"
#include "slang/util/Bag.h"

namespace smart {
namespace simgen {
namespace {

namespace fs = std::filesystem;
using namespace slang;
using namespace slang::parsing;
using namespace slang::syntax;

std::string readFileText(const fs::path& path) {
    std::ifstream in(path);
    if (!in) throw std::runtime_error("cannot read " + path.string());
    std::ostringstream ss;
    ss << in.rdbuf();
    return ss.str();
}

int runShellCommand(const std::string& command) {
    const int status = std::system(command.c_str());
    if (status == -1) return -1;
    return WIFEXITED(status) ? WEXITSTATUS(status) : -1;
}

std::string formatLocation(const SourceManager& sm, SourceLocation loc) {
    if (!loc) return "<unknown>:0";
    const auto file = sm.getFileName(loc);
    const auto line = sm.getLineNumber(loc);
    const auto col = sm.getColumnNumber(loc);
    std::ostringstream os;
    os << (file.empty() ? std::string_view("<unknown>") : file) << ":" << line;
    if (col > 0) os << ":" << col;
    return os.str();
}

bool isStrippableImmediate(SyntaxKind kind) {
    return kind == SyntaxKind::ImmediateAssertStatement ||
           kind == SyntaxKind::ImmediateAssumeStatement ||
           kind == SyntaxKind::ImmediateCoverStatement;
}

bool isStrippableConcurrent(SyntaxKind kind) {
    return kind == SyntaxKind::AssertPropertyStatement ||
           kind == SyntaxKind::AssumePropertyStatement ||
           kind == SyntaxKind::CoverPropertyStatement ||
           kind == SyntaxKind::CoverSequenceStatement ||
           kind == SyntaxKind::RestrictPropertyStatement;
}

bool isPureSystemFunction(std::string_view name) {
    static const std::unordered_set<std::string_view> kPure = {
        "$past",
        "$rose",
        "$fell",
        "$stable",
        "$changed",
        "$sampled",
        "$onehot",
        "$onehot0",
        "$isunknown",
        "$countones",
        "$countbits",
        "$bits",
        "$signed",
        "$unsigned",
        "$clog2",
        "$size",
        "$left",
        "$right",
        "$high",
        "$low",
        "$increment",
        "$dimensions",
        "$unpacked_dimensions",
        "$typename",
        "$initstate",
        "$global_clock",
        "$inferred_clock",
        "$inferred_disable",
        "$itor",
        "$rtoi",
        "$bitstoreal",
        "$realtobits",
        "$shortrealtobits",
        "$bitstoshortreal",
        "$pow",
        "$sqrt",
        "$ln",
        "$log10",
        "$exp",
        "$sin",
        "$cos",
        "$tan",
        "$asin",
        "$acos",
        "$atan",
        "$atan2",
        "$hypot",
        "$sinh",
        "$cosh",
        "$tanh",
        "$asinh",
        "$acosh",
        "$atanh",
        "$ceil",
        "$floor",
    };
    return kPure.count(name) > 0;
}

bool isEmptyActionStmt(const SyntaxNode* stmt) {
    if (!stmt) return true;
    if (stmt->kind == SyntaxKind::EmptyStatement) return true;
    if (stmt->kind == SyntaxKind::SequentialBlockStatement) {
        const auto& blk = stmt->as<BlockStatementSyntax>();
        return blk.items.empty();
    }
    return false;
}

bool isSingleMemberGenerateParent(const SyntaxNode* parent) {
    if (!parent) return false;
    switch (parent->kind) {
        case SyntaxKind::IfGenerate:
        case SyntaxKind::ElseClause:
        case SyntaxKind::LoopGenerate:
        case SyntaxKind::StandardCaseItem:
        case SyntaxKind::DefaultCaseItem:
            return true;
        default:
            return false;
    }
}

// Walks an assertion's condition / property spec looking for expressions that
// may have observable side effects (assignments, ++/--, user function calls,
// or non-pure system calls).
class SideEffectFinder : public SyntaxVisitor<SideEffectFinder> {
public:
    explicit SideEffectFinder(const SourceManager& sm) : sm_(sm) {}

    std::vector<std::string> findings;

    void handle(const BinaryExpressionSyntax& expr) {
        switch (expr.kind) {
            case SyntaxKind::AssignmentExpression:
            case SyntaxKind::AddAssignmentExpression:
            case SyntaxKind::SubtractAssignmentExpression:
            case SyntaxKind::MultiplyAssignmentExpression:
            case SyntaxKind::DivideAssignmentExpression:
            case SyntaxKind::ModAssignmentExpression:
            case SyntaxKind::AndAssignmentExpression:
            case SyntaxKind::OrAssignmentExpression:
            case SyntaxKind::XorAssignmentExpression:
            case SyntaxKind::LogicalLeftShiftAssignmentExpression:
            case SyntaxKind::LogicalRightShiftAssignmentExpression:
            case SyntaxKind::ArithmeticLeftShiftAssignmentExpression:
            case SyntaxKind::ArithmeticRightShiftAssignmentExpression:
            case SyntaxKind::NonblockingAssignmentExpression:
                findings.push_back(formatLocation(sm_, expr.getFirstToken().location()) +
                                   ": side-effecting assignment inside assertion expression");
                break;
            default:
                break;
        }
        visitDefault(expr);
    }

    void handle(const PrefixUnaryExpressionSyntax& expr) {
        if (expr.kind == SyntaxKind::UnaryPreincrementExpression ||
            expr.kind == SyntaxKind::UnaryPredecrementExpression) {
            findings.push_back(formatLocation(sm_, expr.getFirstToken().location()) +
                               ": side-effecting increment/decrement inside assertion expression");
        }
        visitDefault(expr);
    }

    void handle(const PostfixUnaryExpressionSyntax& expr) {
        if (expr.kind == SyntaxKind::PostincrementExpression ||
            expr.kind == SyntaxKind::PostdecrementExpression) {
            findings.push_back(formatLocation(sm_, expr.getFirstToken().location()) +
                               ": side-effecting increment/decrement inside assertion expression");
        }
        visitDefault(expr);
    }

    void handle(const SystemNameSyntax& expr) {
        const std::string_view callee = expr.systemIdentifier.valueText();
        if (!isPureSystemFunction(callee)) {
            findings.push_back(formatLocation(sm_, expr.systemIdentifier.location()) +
                               ": potential side-effecting system call '" +
                               std::string(callee) + "' inside assertion expression");
        }
        visitDefault(expr);
    }

    void handle(const InvocationExpressionSyntax& expr) {
        if (expr.left->kind != SyntaxKind::SystemName) {
            const auto tok = expr.left->getFirstToken();
            const std::string_view callee = tok.valueText();
            if (callee.empty() || callee.front() != '$' || !isPureSystemFunction(callee)) {
                findings.push_back(formatLocation(sm_, tok.location()) +
                                   ": potential side-effecting function call '" +
                                   std::string(callee) + "' inside assertion expression");
            }
        }
        visitDefault(expr);
    }

private:
    const SourceManager& sm_;
};

// Detects any parse recovery (missing or skipped tokens) in addition to
// reported error diagnostics.
class ParseRecoveryChecker : public SyntaxVisitor<ParseRecoveryChecker> {
public:
    explicit ParseRecoveryChecker(const SourceManager& sm) : sm_(sm) {}

    std::string firstIssue;

    void visitToken(Token tok) {
        if (!firstIssue.empty()) return;
        if (tok.isMissing()) {
            firstIssue = formatLocation(sm_, tok.location()) +
                         ": parser recovery inserted missing token";
            return;
        }
        for (const auto& tr : tok.trivia()) {
            if (tr.kind == TriviaKind::SkippedTokens || tr.kind == TriviaKind::SkippedSyntax) {
                firstIssue = formatLocation(sm_, tok.location()) +
                             ": parser recovery skipped invalid syntax";
                return;
            }
        }
    }

private:
    const SourceManager& sm_;
};

// Verifies that no strippable assertions/assumptions/covers remain after rewrite.
class RemainingAssertionChecker : public SyntaxVisitor<RemainingAssertionChecker> {
public:
    explicit RemainingAssertionChecker(const SourceManager& sm) : sm_(sm) {}

    std::string firstRemaining;

    void handle(const ImmediateAssertionStatementSyntax& stmt) {
        if (firstRemaining.empty() && isStrippableImmediate(stmt.kind)) {
            firstRemaining = formatLocation(sm_, stmt.getFirstToken().location()) +
                             ": remaining immediate assertion after strip";
        }
    }

    void handle(const ConcurrentAssertionStatementSyntax& stmt) {
        if (firstRemaining.empty() && isStrippableConcurrent(stmt.kind)) {
            firstRemaining = formatLocation(sm_, stmt.getFirstToken().location()) +
                             ": remaining concurrent assertion after strip";
        }
    }

private:
    const SourceManager& sm_;
};

class AssertionStripper : public SyntaxRewriter<AssertionStripper> {
public:
    AssertionStripper(const SourceManager& sm, SideEffectPolicy policy)
        : sm_(sm), policy_(policy) {}

    std::size_t strippedImmediate = 0;
    std::size_t strippedConcurrent = 0;
    std::vector<std::string> errors;
    std::vector<std::string> warnings;

    void handle(const ImmediateAssertionMemberSyntax& member) {
        if (!isStrippableImmediate(member.statement->kind)) {
            visitDefault(member);
            return;
        }
        checkSideEffects(*member.statement, *member.statement->expr, *member.statement->action);
        ++strippedImmediate;
        replaceOrRemoveMember(member, member.statement->label);
    }

    void handle(const ConcurrentAssertionMemberSyntax& member) {
        if (!isStrippableConcurrent(member.statement->kind)) {
            visitDefault(member);
            return;
        }
        checkSideEffects(*member.statement, *member.statement->propertySpec,
                         *member.statement->action);
        ++strippedConcurrent;
        replaceOrRemoveMember(member, member.statement->label);
    }

    void handle(const ImmediateAssertionStatementSyntax& stmt) {
        if (!isStrippableImmediate(stmt.kind)) {
            visitDefault(stmt);
            return;
        }
        checkSideEffects(stmt, *stmt.expr, *stmt.action);
        ++strippedImmediate;
        replace(stmt, makeStatementPlaceholder(stmt.label), /*preserveTrivia=*/true);
    }

    void handle(const ConcurrentAssertionStatementSyntax& stmt) {
        if (!isStrippableConcurrent(stmt.kind)) {
            visitDefault(stmt);
            return;
        }
        checkSideEffects(stmt, *stmt.propertySpec, *stmt.action);
        ++strippedConcurrent;
        replace(stmt, makeStatementPlaceholder(stmt.label), /*preserveTrivia=*/true);
    }

private:
    void recordSideEffect(const std::string& message) {
        if (policy_ == SideEffectPolicy::Error)
            errors.push_back(message);
        else
            warnings.push_back(message);
    }

    void checkSideEffects(const StatementSyntax& stmt, const SyntaxNode& condNode,
                          const ActionBlockSyntax& action) {
        if (!isEmptyActionStmt(action.statement)) {
            recordSideEffect(formatLocation(sm_, action.statement->getFirstToken().location()) +
                             ": non-empty pass action block in assertion cannot be silently stripped");
        }
        if (action.elseClause && !isEmptyActionStmt(action.elseClause->clause)) {
            recordSideEffect(
                formatLocation(sm_, action.elseClause->clause->getFirstToken().location()) +
                ": non-empty else action block in assertion cannot be silently stripped");
        }

        SideEffectFinder finder(sm_);
        condNode.visit(finder);
        for (const auto& finding : finder.findings) recordSideEffect(finding);
        (void)stmt;
    }

    NamedLabelSyntax* cloneLabel(const NamedLabelSyntax* label) {
        if (!label) return nullptr;
        return &factory.namedLabel(makeId(label->name.rawText()),
                                   makeToken(TokenKind::Colon, ":"));
    }

    StatementSyntax& makeStatementPlaceholder(const NamedLabelSyntax* label) {
        if (label) {
            auto* labelCopy = cloneLabel(label);
            auto beginTok = makeToken(TokenKind::BeginKeyword, "begin", {&SingleSpace, 1});
            auto endTok = makeToken(TokenKind::EndKeyword, "end", {&SingleSpace, 1});
            return factory.blockStatement(SyntaxKind::SequentialBlockStatement, labelCopy, {},
                                          beginTok, nullptr, {}, endTok, nullptr);
        }
        return factory.emptyStatement(nullptr, {}, makeToken(TokenKind::Semicolon, ";"));
    }

    void replaceOrRemoveMember(const MemberSyntax& member, const NamedLabelSyntax* label) {
        if (!isSingleMemberGenerateParent(member.parent)) {
            remove(member);
            return;
        }
        auto* labelCopy = cloneLabel(label);
        auto beginTok = labelCopy
                            ? makeToken(TokenKind::BeginKeyword, "begin", {&SingleSpace, 1})
                            : makeToken(TokenKind::BeginKeyword, "begin");
        auto endTok = makeToken(TokenKind::EndKeyword, "end", {&SingleSpace, 1});
        auto& genBlk = factory.generateBlock({}, labelCopy, beginTok, nullptr, {}, endTok, nullptr);
        replace(member, genBlk, /*preserveTrivia=*/true);
    }

    const SourceManager& sm_;
    SideEffectPolicy policy_;
};

Bag makeParserOptions() {
    Bag bag;
    LexerOptions lexOpts;
    lexOpts.maxErrors = 64;
    bag.set(lexOpts);

    ParserOptions parseOpts;
    parseOpts.maxRecursionDepth = 2048;
    bag.set(parseOpts);

    PreprocessorOptions ppOpts;
    bag.set(ppOpts);
    return bag;
}

void ensureParsedCleanly(SyntaxTree& tree, const SourceManager& sm,
                         const std::string& phase) {
    bool hasError = false;
    for (const auto& d : tree.diagnostics()) {
        if (d.isError()) {
            hasError = true;
            break;
        }
    }
    if (hasError) {
        const auto report = DiagnosticEngine::reportAll(sm, tree.diagnostics());
        throw std::runtime_error("simprep " + phase + " failed:\n" + report);
    }

    ParseRecoveryChecker checker(sm);
    tree.root().visit(checker);
    if (!checker.firstIssue.empty()) {
        throw std::runtime_error("simprep " + phase + " rejected parse recovery: " +
                                 checker.firstIssue);
    }
}

bool hasLineDirectives(std::string_view text) {
    std::size_t pos = 0;
    while (pos < text.size()) {
        while (pos < text.size() && (text[pos] == ' ' || text[pos] == '\t' || text[pos] == '\r'))
            ++pos;
        if (text.compare(pos, 5, "`line") == 0 &&
            (pos + 5 == text.size() || text[pos + 5] == ' ' || text[pos + 5] == '\t')) {
            return true;
        }
        const auto nl = text.find('\n', pos);
        if (nl == std::string_view::npos) break;
        pos = nl + 1;
    }
    return false;
}

}  // namespace

SimPrepResult stripAssertionsCST(const std::string& svText,
                                 const std::string& virtualName,
                                 SideEffectPolicy sideEffectPolicy) {
    SourceManager sm;
    const auto opts = makeParserOptions();
    auto tree = SyntaxTree::fromFileInMemory(svText, sm, virtualName, "", opts);
    ensureParsedCleanly(*tree, sm, "parse");

    AssertionStripper stripper(sm, sideEffectPolicy);
    auto rewritten = stripper.transform(tree);

    if (!stripper.errors.empty()) {
        std::ostringstream os;
        os << "simprep refused to strip assertion(s) with side effects:";
        for (const auto& err : stripper.errors) os << "\n  " << err;
        throw std::runtime_error(os.str());
    }

    SyntaxPrinter printer(sm);
    printer.setIncludeTrivia(true)
        .setIncludeComments(true)
        .setIncludeDirectives(true)
        .setExpandIncludes(true)
        .setExpandMacros(true)
        .setIncludeMissing(false)
        .setIncludeSkipped(false);
    printer.print(*rewritten);

    SimPrepResult result;
    result.text = printer.str();
    result.strippedImmediate = stripper.strippedImmediate;
    result.strippedConcurrent = stripper.strippedConcurrent;
    result.warnings = std::move(stripper.warnings);

    // Reparse the emitted RTL to guarantee valid SystemVerilog and zero
    // remaining strippable assertions.
    SourceManager reparseSm;
    auto reparsed = SyntaxTree::fromFileInMemory(result.text, reparseSm, "sim_design.sv", "", opts);
    ensureParsedCleanly(*reparsed, reparseSm, "reparse");

    RemainingAssertionChecker remaining(reparseSm);
    reparsed->root().visit(remaining);
    if (!remaining.firstRemaining.empty()) {
        throw std::runtime_error("simprep verification failed: " + remaining.firstRemaining);
    }

    return result;
}

SimPrepResult prepareSimulationDesign(const std::vector<std::string>& designFiles,
                                      const std::string& scratchDir,
                                      const SimPrepOptions& options) {
    if (designFiles.empty())
        throw std::runtime_error("simprep: no design files to preprocess");

    fs::create_directories(scratchDir);
    const fs::path preOutPath = fs::path(scratchDir) / "sim_preprocessed.sv";
    const fs::path preErrPath = fs::path(scratchDir) / "sim_preprocess.err";

    // Normalize bare `-D NAME` (without `=`) to `NAME=` so Icarus Verilog
    // expands it to empty (matching EBMC, Verilator, and SlangFrontend) rather
    // than Icarus's default `1`.
    std::vector<std::string> normalizedDefines;
    normalizedDefines.reserve(options.defines.size());
    for (const auto& def : options.defines) {
        if (def.find('=') == std::string::npos)
            normalizedDefines.push_back(def + "=");
        else
            normalizedDefines.push_back(def);
    }

    std::ostringstream cmd;
    if (options.backend == SimPrepBackend::Verilator) {
        const std::string tool = options.toolPath.empty() ? "verilator" : options.toolPath;
        cmd << helper::shellQuote(tool) << " -E -Wno-fatal --relative-includes"
            << helper::preprocessorFlags(normalizedDefines, options.includeDirs);
        for (const auto& file : designFiles) cmd << " " << helper::shellQuote(file);
        cmd << " > " << helper::shellQuote(preOutPath.string())
            << " 2> " << helper::shellQuote(preErrPath.string());
    } else {
        const std::string tool = options.toolPath.empty() ? "iverilog" : options.toolPath;
        cmd << helper::shellQuote(tool) << " -E -g2012 -grelative-include -o "
            << helper::shellQuote(preOutPath.string())
            << helper::preprocessorFlags(normalizedDefines, options.includeDirs);
        for (const auto& file : designFiles) cmd << " " << helper::shellQuote(file);
        cmd << " > /dev/null 2> " << helper::shellQuote(preErrPath.string());
    }

    const std::string command = cmd.str();
    const int exitCode = runShellCommand(command);
    if (exitCode != 0) {
        std::string errText;
        if (fs::exists(preErrPath)) errText = readFileText(preErrPath);
        throw std::runtime_error(
            std::string(options.backend == SimPrepBackend::Verilator ? "verilator" : "iverilog") +
            " preprocessing failed:\n" + errText + "\ncommand: " + command);
    }

    const std::string preprocessed = readFileText(preOutPath);
    // When the native preprocessor omits `line markers (e.g. iverilog -E),
    // report locations against the actual generated preprocessed file rather
    // than attributing included lines to designFiles.front().
    const std::string virtualName =
        hasLineDirectives(preprocessed) ? designFiles.front() : preOutPath.string();
    auto result = stripAssertionsCST(preprocessed, virtualName, options.sideEffectPolicy);
    result.preprocessCommand = command;
    return result;
}

}  // namespace simgen
}  // namespace smart
