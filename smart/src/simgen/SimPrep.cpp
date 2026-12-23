#include "SimPrep.h"

#include "../frontend/SVModule.h"
#include "../helper/Shell.h"

#include <cstdlib>
#include <deque>
#include <filesystem>
#include <fstream>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_set>
#include <vector>

#include <sys/wait.h>

#include "slang/ast/Compilation.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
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
        "$sformatf",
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

// Whether an action only prints a message, so that leaving it out changes no
// value in the simulation. $fatal is not such a one: it ends the run.
bool onlyReports(const SourceManager& sm, const SyntaxNode& stmt) {
    if (stmt.kind == SyntaxKind::SequentialBlockStatement) {
        const auto& items = stmt.as<BlockStatementSyntax>().items;
        return std::all_of(items.begin(), items.end(),
                           [&](const SyntaxNode* item) { return onlyReports(sm, *item); });
    }
    if (stmt.kind != SyntaxKind::ExpressionStatement) return false;
    const auto& expr = *stmt.as<ExpressionStatementSyntax>().expr;
    if (expr.kind != SyntaxKind::InvocationExpression) return false;
    const auto& call = expr.as<InvocationExpressionSyntax>();
    const auto name = call.left->getFirstToken().valueText();
    if (name != "$error" && name != "$warning" && name != "$info" && name != "$display") return false;
    SideEffectFinder finder(sm);
    if (call.arguments != nullptr) call.arguments->visit(finder);
    return finder.findings.empty();
}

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

bool isFormalOnlySystemFunction(std::string_view name) {
    static const std::unordered_set<std::string_view> kFormalOnly = {
        "$past",
        "$rose",
        "$fell",
        "$stable",
        "$changed",
        "$sampled",
        "$initstate",
        "$global_clock",
        "$inferred_clock",
        "$inferred_disable",
    };
    return kFormalOnly.count(name) > 0;
}

class FormalOnlyFinder : public SyntaxVisitor<FormalOnlyFinder> {
public:
    bool found = false;

    void handle(const SystemNameSyntax& expr) {
        if (isFormalOnlySystemFunction(expr.systemIdentifier.valueText())) found = true;
        visitDefault(expr);
    }

    void handle(const InvocationExpressionSyntax& expr) {
        if (expr.left->kind != SyntaxKind::SystemName) {
            const auto callee = expr.left->getFirstToken().valueText();
            if (isFormalOnlySystemFunction(callee)) found = true;
        }
        visitDefault(expr);
    }
};

enum class ProcBlockKind { None, Initial, Comb, Seq };

class EdgeEventFinder : public SyntaxVisitor<EdgeEventFinder> {
public:
    bool hasEdge = false;

    void handle(const SignalEventExpressionSyntax& ev) {
        if (ev.edge) hasEdge = true;
        visitDefault(ev);
    }
};

ProcBlockKind classifyProceduralBlock(const ProceduralBlockSyntax& blk,
                                      const StatementSyntax** bodyOut) {
    if (bodyOut) *bodyOut = nullptr;
    switch (blk.kind) {
        case SyntaxKind::InitialBlock:
            if (bodyOut) *bodyOut = blk.statement;
            return ProcBlockKind::Initial;
        case SyntaxKind::AlwaysCombBlock:
        case SyntaxKind::AlwaysLatchBlock:
            if (bodyOut) *bodyOut = blk.statement;
            return ProcBlockKind::Comb;
        case SyntaxKind::AlwaysFFBlock:
            if (bodyOut) *bodyOut = blk.statement;
            return ProcBlockKind::Seq;
        case SyntaxKind::AlwaysBlock: {
            if (blk.statement->kind != SyntaxKind::TimingControlStatement)
                return ProcBlockKind::None;
            const auto& tcStmt = blk.statement->as<TimingControlStatementSyntax>();
            if (bodyOut) *bodyOut = tcStmt.statement;
            const auto tcKind = tcStmt.timingControl->kind;
            if (tcKind == SyntaxKind::ImplicitEventControl) {
                return ProcBlockKind::Comb;
            }
            if (tcKind == SyntaxKind::EventControlWithExpression) {
                EdgeEventFinder edgeFinder;
                tcStmt.timingControl->visit(edgeFinder);
                return edgeFinder.hasEdge ? ProcBlockKind::Seq : ProcBlockKind::Comb;
            }
            return ProcBlockKind::None;
        }
        default:
            return ProcBlockKind::None;
    }
}

class ImmediateAssumeFinder : public SyntaxVisitor<ImmediateAssumeFinder> {
public:
    bool found = false;

    void handle(const ImmediateAssertionStatementSyntax& stmt) {
        if (stmt.kind == SyntaxKind::ImmediateAssumeStatement && stmt.delay == nullptr) {
            found = true;
        }
    }
};

ModuleDeclarationSyntax& extractParsedModule(SyntaxNode& root) {
    if (root.kind == SyntaxKind::ModuleDeclaration) {
        return root.as<ModuleDeclarationSyntax>();
    }
    if (root.kind == SyntaxKind::CompilationUnit) {
        auto& cu = root.as<CompilationUnitSyntax>();
        if (!cu.members.empty() && cu.members[0]->kind == SyntaxKind::ModuleDeclaration) {
            return cu.members[0]->as<ModuleDeclarationSyntax>();
        }
    }
    throw std::runtime_error("simprep: failed to parse synthetic helper module");
}

class ReservedAssumeNameChecker : public SyntaxVisitor<ReservedAssumeNameChecker> {
public:
    explicit ReservedAssumeNameChecker(const SourceManager& sm) : sm_(sm) {}

    std::string firstCollision;

    void visitToken(Token tok) {
        if (!firstCollision.empty()) return;
        if (tok.kind == TokenKind::Identifier) {
            const std::string_view text = tok.valueText();
            if (text == "__smart_assume_ok" || text.rfind("__smart_assume_site_", 0) == 0) {
                firstCollision = formatLocation(sm_, tok.location()) +
                                 ": design defines or references reserved identifier '" +
                                 std::string(text) + "'";
            }
        }
    }

private:
    const SourceManager& sm_;
};

// Wraps single-statement combinational block bodies that contain a non-deferred
// immediate `assume` in `begin ... end` so the main instrumentation pass can
// cleanly insert per-site default `= 1'b1;` assignments at the top of the block.
// Skips generate blocks because assumes inside generate blocks are reported as
// unmonitored coverage gaps rather than instrumented.
class CombBlockNormalizer : public SyntaxRewriter<CombBlockNormalizer> {
public:
    explicit CombBlockNormalizer(const SourceManager& sm) : sm_(sm) {}

    void handle(const GenerateRegionSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const IfGenerateSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const LoopGenerateSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const CaseGenerateSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const GenerateBlockSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }

    void handle(const ProceduralBlockSyntax& blk) {
        if (generateDepth_ > 0) return;
        const StatementSyntax* body = nullptr;
        const auto kind = classifyProceduralBlock(blk, &body);
        if (kind == ProcBlockKind::Comb && body != nullptr &&
            body->kind != SyntaxKind::SequentialBlockStatement) {
            ImmediateAssumeFinder finder;
            body->visit(finder);
            if (finder.found) {
                SyntaxPrinter bodyPrinter(sm_);
                bodyPrinter.setIncludeTrivia(true)
                    .setIncludeComments(true)
                    .setExpandMacros(true);
                bodyPrinter.print(*body);
                parsedStrings_.push_back("module __smart_tmp; initial begin " +
                                         bodyPrinter.str() + " end endmodule");
                auto& mod = extractParsedModule(parse(parsedStrings_.back()));
                auto& initBlk = mod.members[0]->as<ProceduralBlockSyntax>();
                replace(*body, *initBlk.statement, /*preserveTrivia=*/true);
                return;
            }
        }
        visitDefault(blk);
    }

private:
    const SourceManager& sm_;
    int generateDepth_ = 0;
    std::deque<std::string> parsedStrings_;
};

class AssertionStripper : public SyntaxRewriter<AssertionStripper> {
public:
    AssertionStripper(const SourceManager& sm, SideEffectPolicy policy,
                      bool monitorImmediateAssumes)
        : sm_(sm), policy_(policy), monitorImmediateAssumes_(monitorImmediateAssumes) {}

    std::size_t strippedImmediate = 0;
    std::size_t strippedConcurrent = 0;
    std::size_t monitoredImmediateAssumes = 0;
    std::vector<std::string> monitoredModules;
    std::vector<std::string> unmonitoredAssumes;
    std::vector<std::string> errors;
    std::vector<std::string> warnings;

    void handle(const ModuleDeclarationSyntax& mod) {
        ModuleCtx ctx;
        ctx.name = std::string(mod.header->name.valueText());
        moduleStack_.push_back(std::move(ctx));
        visitDefault(mod);
        ModuleCtx finished = std::move(moduleStack_.back());
        moduleStack_.pop_back();

        if (!finished.sites.empty()) {
            // Insert site registers at the front of the module (after any
            // leading package imports) so both Verilator and Icarus see them
            // before every procedural block, and insert the combinational
            // __smart_assume_ok wire at the back. Never anchor on a member that
            // may have been removed (e.g. a leading concurrent assertion).
            const MemberSyntax* lastLeadingImport = nullptr;
            for (const auto* member : mod.members) {
                if (member->kind == SyntaxKind::PackageImportDeclaration) {
                    lastLeadingImport = member;
                } else {
                    break;
                }
            }

            // Insert in reverse order when prepending at front so site_0..site_N
            // appear in natural order.
            if (lastLeadingImport != nullptr) {
                for (const auto& site : finished.sites) {
                    const std::string declText =
                        site.isComb
                            ? ("  logic __smart_assume_site_" + std::to_string(site.index) + ";\n")
                            : ("  logic __smart_assume_site_" + std::to_string(site.index) +
                               " = 1'b1;\n");
                    insertAfter(*lastLeadingImport, parseMember(declText));
                }
            } else {
                for (auto it = finished.sites.rbegin(); it != finished.sites.rend(); ++it) {
                    const std::string declText =
                        it->isComb
                            ? ("  logic __smart_assume_site_" + std::to_string(it->index) + ";\n")
                            : ("  logic __smart_assume_site_" + std::to_string(it->index) +
                               " = 1'b1;\n");
                    insertAtFront(mod.members, parseMember(declText));
                }
            }

            std::ostringstream okExpr;
            okExpr << "  wire __smart_assume_ok = (";
            for (std::size_t i = 0; i < finished.sites.size(); ++i) {
                if (i > 0) okExpr << " && ";
                okExpr << "(__smart_assume_site_" << finished.sites[i].index << " === 1'b1)";
            }
            okExpr << ");\n";
            insertAtBack(mod.members, parseMember(okExpr.str()));
            monitoredModules.push_back(finished.name);
        }
    }

    void handle(const GenerateRegionSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const IfGenerateSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const LoopGenerateSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const CaseGenerateSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }
    void handle(const GenerateBlockSyntax& node) { ++generateDepth_; visitDefault(node); --generateDepth_; }

    void handle(const FunctionDeclarationSyntax& fn) {
        procStack_.push_back({ProcBlockKind::None, nullptr, {}});
        visitDefault(fn);
        procStack_.pop_back();
    }

    void handle(const ProceduralBlockSyntax& blk) {
        const StatementSyntax* body = nullptr;
        const ProcBlockKind kind = classifyProceduralBlock(blk, &body);
        const BlockStatementSyntax* combBody =
            (kind == ProcBlockKind::Comb && body != nullptr &&
             body->kind == SyntaxKind::SequentialBlockStatement)
                ? &body->as<BlockStatementSyntax>()
                : nullptr;

        procStack_.push_back({kind, combBody, {}});
        visitDefault(blk);
        ProcCtx finished = std::move(procStack_.back());
        procStack_.pop_back();

        if (finished.kind == ProcBlockKind::Comb && !finished.combSites.empty() &&
            finished.combBody != nullptr) {
            const SyntaxNode* lastLeadingDecl = nullptr;
            for (const auto* item : finished.combBody->items) {
                if (!StatementSyntax::isKind(item->kind)) {
                    lastLeadingDecl = item;
                } else {
                    break;
                }
            }
            if (lastLeadingDecl != nullptr) {
                for (std::size_t siteIdx : finished.combSites) {
                    insertAfter(*lastLeadingDecl,
                                parseStatement("__smart_assume_site_" + std::to_string(siteIdx) +
                                               " = 1'b1;\n"));
                }
            } else {
                for (auto it = finished.combSites.rbegin(); it != finished.combSites.rend(); ++it) {
                    insertAtFront(finished.combBody->items,
                                  parseStatement("__smart_assume_site_" + std::to_string(*it) +
                                                 " = 1'b1;\n"));
                }
            }
        }
    }

    void handle(const ImmediateAssertionMemberSyntax& member) {
        if (!isStrippableImmediate(member.statement->kind)) {
            visitDefault(member);
            return;
        }
        checkSideEffects(*member.statement, *member.statement->expr, *member.statement->action);
        if (monitorImmediateAssumes_ &&
            member.statement->kind == SyntaxKind::ImmediateAssumeStatement) {
            unmonitoredAssumes.push_back(
                formatLocation(sm_, member.statement->getFirstToken().location()) +
                ": unmonitored module-level deferred immediate assume");
        }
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
        if (monitorImmediateAssumes_ &&
            member.statement->kind == SyntaxKind::AssumePropertyStatement) {
            unmonitoredAssumes.push_back(
                formatLocation(sm_, member.statement->getFirstToken().location()) +
                ": unmonitored concurrent assume property");
        }
        ++strippedConcurrent;
        replaceOrRemoveMember(member, member.statement->label);
    }

    void handle(const ImmediateAssertionStatementSyntax& stmt) {
        if (!isStrippableImmediate(stmt.kind)) {
            visitDefault(stmt);
            return;
        }
        const std::size_t errBefore = errors.size();
        checkSideEffects(stmt, *stmt.expr, *stmt.action);
        const bool hadSideEffect = (errors.size() > errBefore);

        if (monitorImmediateAssumes_ && stmt.kind == SyntaxKind::ImmediateAssumeStatement &&
            !hadSideEffect) {
            const std::string loc = formatLocation(sm_, stmt.getFirstToken().location());
            if (stmt.delay != nullptr) {
                unmonitoredAssumes.push_back(loc + ": unmonitored deferred immediate assume");
            } else if (generateDepth_ > 0) {
                unmonitoredAssumes.push_back(loc + ": unmonitored immediate assume inside generate block");
            } else {
                FormalOnlyFinder formalFinder;
                stmt.expr->visit(formalFinder);
                if (formalFinder.found) {
                    unmonitoredAssumes.push_back(
                        loc + ": unmonitored immediate assume using formal-only system function");
                } else if (moduleStack_.empty() || procStack_.empty() ||
                           procStack_.back().kind == ProcBlockKind::None) {
                    unmonitoredAssumes.push_back(
                        loc + ": unmonitored immediate assume outside supported procedural block");
                } else {
                    auto& mctx = moduleStack_.back();
                    auto& pctx = procStack_.back();
                    const std::size_t siteIdx = mctx.sites.size();
                    const bool isComb = (pctx.kind == ProcBlockKind::Comb);
                    const bool isSeq = (pctx.kind == ProcBlockKind::Seq);
                    mctx.sites.push_back({siteIdx, isComb});
                    if (isComb) pctx.combSites.push_back(siteIdx);

                    SyntaxPrinter exprPrinter(sm_);
                    exprPrinter.setIncludeTrivia(false)
                        .setIncludeComments(false)
                        .setExpandMacros(true);
                    exprPrinter.print(*stmt.expr->expression);
                    const std::string exprText = exprPrinter.str();

                    // Strict 4-state truth check: 1'b1 iff every bit is known
                    // (reduction XOR !== 1'bx) AND value is non-zero (reduction
                    // OR === 1'b1). Any 0, X, or Z evaluates conservatively to 1'b0.
                    const std::string cond =
                        "(((^(" + exprText + ")) !== 1'bx) && ((|(" + exprText + ")) === 1'b1))";
                    const std::string siteName =
                        "__smart_assume_site_" + std::to_string(siteIdx);
                    const std::string assignOp = isSeq ? "<=" : "=";
                    std::string replText;
                    if (stmt.label != nullptr) {
                        replText += std::string(stmt.label->name.rawText()) + ": ";
                    }
                    replText += "begin if (!(" + cond + ")) " + siteName + " " + assignOp +
                                " 1'b0; end";

                    replace(stmt, parseStatement(replText), /*preserveTrivia=*/true);
                    ++monitoredImmediateAssumes;
                    return;
                }
            }
        }

        ++strippedImmediate;
        replace(stmt, makeStatementPlaceholder(stmt), /*preserveTrivia=*/true);
    }

    void handle(const ConcurrentAssertionStatementSyntax& stmt) {
        if (!isStrippableConcurrent(stmt.kind)) {
            visitDefault(stmt);
            return;
        }
        checkSideEffects(stmt, *stmt.propertySpec, *stmt.action);
        if (monitorImmediateAssumes_ && stmt.kind == SyntaxKind::AssumePropertyStatement) {
            unmonitoredAssumes.push_back(
                formatLocation(sm_, stmt.getFirstToken().location()) +
                ": unmonitored concurrent assume property");
        }
        ++strippedConcurrent;
        replace(stmt, makeStatementPlaceholder(stmt), /*preserveTrivia=*/true);
    }

private:
    struct SiteInfo {
        std::size_t index = 0;
        bool isComb = false;
    };
    struct ModuleCtx {
        std::string name;
        std::vector<SiteInfo> sites;
    };
    struct ProcCtx {
        ProcBlockKind kind = ProcBlockKind::None;
        const BlockStatementSyntax* combBody = nullptr;
        std::vector<std::size_t> combSites;
    };

    StatementSyntax& parseStatement(const std::string& stmtText) {
        parsedStrings_.push_back(
            "module __smart_tmp; initial begin " + stmtText + " end endmodule");
        auto& mod = extractParsedModule(parse(parsedStrings_.back()));
        auto& initBlk = mod.members[0]->as<ProceduralBlockSyntax>();
        auto& seqBlk = initBlk.statement->as<BlockStatementSyntax>();
        return seqBlk.items[0]->as<StatementSyntax>();
    }

    MemberSyntax& parseMember(const std::string& memberText) {
        parsedStrings_.push_back("module __smart_tmp;\n" + memberText + "\nendmodule\n");
        auto& mod = extractParsedModule(parse(parsedStrings_.back()));
        return *mod.members[0];
    }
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
        if (action.elseClause && !isEmptyActionStmt(action.elseClause->clause) &&
            !onlyReports(sm_, *action.elseClause->clause)) {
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

    StatementSyntax& makeStatementPlaceholder(const StatementSyntax& stmt) {
        const bool needsBlock =
            stmt.label != nullptr ||
            (stmt.parent != nullptr && ProceduralBlockSyntax::isKind(stmt.parent->kind));
        if (needsBlock) {
            auto* labelCopy = cloneLabel(stmt.label);
            auto beginTok = labelCopy
                                ? makeToken(TokenKind::BeginKeyword, "begin", {&SingleSpace, 1})
                                : makeToken(TokenKind::BeginKeyword, "begin");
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
    bool monitorImmediateAssumes_ = false;
    int generateDepth_ = 0;
    std::vector<ModuleCtx> moduleStack_;
    std::vector<ProcCtx> procStack_;
    std::deque<std::string> parsedStrings_;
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

bool isInternalAssumeName(std::string_view name) {
    return name == "__smart_assume_ok" || name.rfind("__smart_assume_site_", 0) == 0;
}

std::string joinSvRef(const std::string& prefix, const std::string& seg) {
    return prefix.empty() ? seg : prefix + "." + seg;
}

void collectElaboratedHierarchy(const slang::ast::Scope& scope,
                                const std::string& dotPrefix,
                                const std::string& refPrefix,
                                bool collectMonitors,
                                std::vector<std::string>& monitorPaths,
                                std::set<std::string>& declaredSignals);

void visitElaboratedMember(const slang::ast::Symbol& member,
                           const std::string& dotPrefix,
                           const std::string& refPrefix,
                           bool collectMonitors,
                           std::vector<std::string>& monitorPaths,
                           std::set<std::string>& declaredSignals) {
    using namespace slang::ast;
    switch (member.kind) {
        case SymbolKind::Port:
        case SymbolKind::Variable:
        case SymbolKind::Net: {
            const std::string_view name = member.name;
            if (!name.empty() && !isInternalAssumeName(name)) {
                declaredSignals.insert(joinSvRef(dotPrefix, std::string(name)));
            }
            break;
        }
        case SymbolKind::Instance: {
            const auto& inst = member.as<InstanceSymbol>();
            if (!inst.isModule()) return;
            std::string segDot;
            std::string segRef;
            if (!inst.arrayPath.empty()) {
                SmallVector<ConstantRange, 8> dims;
                inst.getArrayDimensions(dims);
                const std::string baseName(inst.getArrayName());
                std::string idxSuffix;
                for (std::size_t i = 0; i < dims.size() && i < inst.arrayPath.size(); ++i) {
                    const int32_t svIdx =
                        static_cast<int32_t>(inst.arrayPath[i]) + dims[i].lower();
                    idxSuffix += "[" + std::to_string(svIdx) + "]";
                }
                segDot = baseName + idxSuffix;
                segRef = frontend::escapedIdentifier(baseName) + idxSuffix;
            } else {
                segDot = std::string(inst.name);
                segRef = frontend::escapedIdentifier(segDot);
            }
            const std::string fullDot = joinSvRef(dotPrefix, segDot);
            const std::string fullRef = joinSvRef(refPrefix, segRef);
            if (collectMonitors && inst.body.find("__smart_assume_ok") != nullptr) {
                monitorPaths.push_back(fullRef + ".__smart_assume_ok");
            }
            collectElaboratedHierarchy(inst.body, fullDot, fullRef, collectMonitors,
                                       monitorPaths, declaredSignals);
            break;
        }
        case SymbolKind::InstanceArray: {
            const auto& arr = member.as<InstanceArraySymbol>();
            for (const auto* elem : arr.elements) {
                if (elem) {
                    visitElaboratedMember(*elem, dotPrefix, refPrefix, collectMonitors,
                                          monitorPaths, declaredSignals);
                }
            }
            break;
        }
        case SymbolKind::GenerateBlockArray: {
            const auto& genArr = member.as<GenerateBlockArraySymbol>();
            const std::string extName = genArr.getExternalName();
            for (const auto* entry : genArr.entries) {
                if (!entry || entry->isUninstantiated) continue;
                std::string idx;
                if (entry->arrayIndex) idx = entry->arrayIndex->toString();
                const std::string fullDot = joinSvRef(dotPrefix, extName + "[" + idx + "]");
                const std::string fullRef = joinSvRef(
                    refPrefix, frontend::escapedIdentifier(extName) + "[" + idx + "]");
                collectElaboratedHierarchy(*entry, fullDot, fullRef, collectMonitors,
                                           monitorPaths, declaredSignals);
            }
            break;
        }
        case SymbolKind::GenerateBlock: {
            const auto& gen = member.as<GenerateBlockSymbol>();
            if (gen.isUninstantiated) return;
            const std::string extName = gen.getExternalName();
            const std::string fullDot =
                extName.empty() ? dotPrefix : joinSvRef(dotPrefix, extName);
            const std::string fullRef =
                extName.empty() ? refPrefix
                                : joinSvRef(refPrefix, frontend::escapedIdentifier(extName));
            collectElaboratedHierarchy(gen, fullDot, fullRef, collectMonitors,
                                       monitorPaths, declaredSignals);
            break;
        }
        default:
            break;
    }
}

void collectElaboratedHierarchy(const slang::ast::Scope& scope,
                                const std::string& dotPrefix,
                                const std::string& refPrefix,
                                bool collectMonitors,
                                std::vector<std::string>& monitorPaths,
                                std::set<std::string>& declaredSignals) {
    for (const auto& member : scope.members()) {
        visitElaboratedMember(member, dotPrefix, refPrefix, collectMonitors,
                              monitorPaths, declaredSignals);
    }
}

void discoverPreparedHierarchy(
    const std::shared_ptr<SyntaxTree>& reparsed,
    const std::string& topModule,
    bool collectMonitors,
    std::vector<std::string>& monitorPaths,
    std::set<std::string>& declaredSignals) {
    if (topModule.empty()) return;

    slang::ast::CompilationOptions compOpts;
    compOpts.topModules.emplace(topModule);
    Bag compBag;
    compBag.set(compOpts);
    slang::ast::Compilation comp(compBag);
    comp.addSyntaxTree(reparsed);

    const slang::ast::InstanceSymbol* topInst = nullptr;
    for (const auto* inst : comp.getRoot().topInstances) {
        if (inst != nullptr && inst->name == topModule) {
            topInst = inst;
            break;
        }
    }
    if (topInst == nullptr) return;

    if (collectMonitors && topInst->body.find("__smart_assume_ok") != nullptr) {
        monitorPaths.push_back("__smart_assume_ok");
    }
    collectElaboratedHierarchy(topInst->body, "", "", collectMonitors,
                               monitorPaths, declaredSignals);
}

}  // namespace

SimPrepResult stripAssertionsCST(const std::string& svText,
                                 const std::string& virtualName,
                                 SideEffectPolicy sideEffectPolicy,
                                 bool monitorImmediateAssumes,
                                 const std::string& topModule) {
    SourceManager sm;
    const auto opts = makeParserOptions();
    auto tree = SyntaxTree::fromFileInMemory(svText, sm, virtualName, "", opts);
    ensureParsedCleanly(*tree, sm, "parse");

    if (monitorImmediateAssumes) {
        // Fail closed unconditionally if the design uses reserved
        // __smart_assume_ok / __smart_assume_site_* identifiers, even when
        // zero instrumentable assumes are present.
        ReservedAssumeNameChecker reservedChecker(sm);
        tree->root().visit(reservedChecker);
        if (!reservedChecker.firstCollision.empty()) {
            throw std::runtime_error("simprep: " + reservedChecker.firstCollision);
        }

        CombBlockNormalizer normalizer(sm);
        auto normalized = normalizer.transform(tree);
        if (normalized != tree) {
            SyntaxPrinter normPrinter(sm);
            normPrinter.setIncludeTrivia(true)
                .setIncludeComments(true)
                .setIncludeDirectives(true)
                .setExpandIncludes(true)
                .setExpandMacros(true)
                .setIncludeMissing(false)
                .setIncludeSkipped(false);
            normPrinter.print(*normalized);
            tree = SyntaxTree::fromFileInMemory(normPrinter.str(), sm, virtualName, "", opts);
            ensureParsedCleanly(*tree, sm, "normalize");
        }
    }

    AssertionStripper stripper(sm, sideEffectPolicy, monitorImmediateAssumes);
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
    result.monitoredImmediateAssumes = stripper.monitoredImmediateAssumes;
    result.monitoredModules = std::move(stripper.monitoredModules);
    result.unmonitoredAssumes = std::move(stripper.unmonitoredAssumes);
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

    if (!topModule.empty()) {
        const bool collectMonitors =
            monitorImmediateAssumes && !result.monitoredModules.empty();
        discoverPreparedHierarchy(reparsed, topModule, collectMonitors,
                                  result.monitorInstancePaths, result.declaredSignals);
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
    auto result = stripAssertionsCST(preprocessed, virtualName, options.sideEffectPolicy,
                                     options.monitorImmediateAssumes, options.topModule);
    result.preprocessCommand = command;
    return result;
}

}  // namespace simgen
}  // namespace smart
