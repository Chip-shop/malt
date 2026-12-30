#include <algorithm>
#include <concepts>
#include <deque>
#include <utility>
#include <set>
#include <map>
#include "slang/ast/ASTVisitor.h"
#include "slang/ast/expressions/SelectExpressions.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/expressions/AssignmentExpressions.h"
#include "slang/ast/expressions/MiscExpressions.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/AttributeSymbol.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/MemberSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/AllTypes.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/diagnostics/DeclarationsDiags.h"
#include "slang/diagnostics/ExpressionsDiags.h"
#include "slang/diagnostics/ParserDiags.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/syntax/SyntaxPrinter.h"
#include "slang/syntax/SyntaxVisitor.h"
#include "slang/text/SourceManager.h"

using namespace slang;
using namespace slang::ast;
using namespace slang::syntax;
using std::string;

// The row array and every string it references have a single owner.
struct Row {
    const char *tag, *owner, *name, *value;
    uint64_t a, b;
};
struct Result {
    std::deque<string> strings;
    std::vector<Row> rows;
    const char* save(std::string_view s) { return strings.emplace_back(s).c_str(); }
    void add(const char* tag, std::string_view owner, std::string_view name,
             std::string_view value = {}, uint64_t a = 0, uint64_t b = 0) {
        rows.push_back({tag, save(owner), save(name), save(value), a, b});
    }
};

struct Locations : SyntaxVisitor<Locations> {
    SourceManager& sm;
    Result& out;
    Locations(SourceManager& sm, Result& out) : sm(sm), out(out) {}
    void handle(const ModuleDeclarationSyntax& node) {
        auto start = node.header->moduleKeyword.location();
        auto end = node.endmodule.location();
        if (node.kind == SyntaxKind::ModuleDeclaration && sm.isFileLoc(start) &&
            sm.isFileLoc(end) && start.buffer() == end.buffer() && !node.endmodule.isMissing())
            out.add("module", sm.getFullPath(start.buffer()).string(), node.header->name.valueText(),
                    "", start.offset(), end.offset());
        visitDefault(node);
    }
    void strip(const SyntaxNode& n, bool member) {
        auto r = n.sourceRange();
        auto start = r.start(), end = r.end();
        if (!sm.isFileLoc(start) || !sm.isFileLoc(end) || start.buffer() != end.buffer()) {
            out.add("macro", "", "");
            return;
        }
        out.add("strip", sm.getFullPath(start.buffer()).string(), member ? "member" : "stmt",
                toString(n.kind), start.offset(), end.offset());
    }
    void handle(const ConcurrentAssertionMemberSyntax& n) { strip(n,true); }
    void handle(const ImmediateAssertionMemberSyntax& n) { strip(n,true); }
    void handle(const ConcurrentAssertionStatementSyntax& n) { strip(n,false); }
    void handle(const ImmediateAssertionStatementSyntax& n) { strip(n,false); }
    void handle(const PropertyDeclarationSyntax& n) { strip(n,true); }
    void handle(const SequenceDeclarationSyntax& n) { strip(n,true); }
};

static bool signal(const Symbol* s) {
    return s->kind == SymbolKind::Variable || s->kind == SymbolKind::Net;
}

using Symbols = std::set<const Symbol*>;
struct Dependencies {
    Symbols comb, clocked;
};
struct Uses : ASTVisitor<Uses, VisitFlags::AllGood> {
    Symbols reads, writes, state, controls;
    Symbols structural, reset_guard;
    bool clocked = false;
    unsigned depth = 0;
    std::map<const Symbol*, Symbols> locals;
    std::map<const Symbol*, Dependencies>* dependencies = nullptr;
    std::vector<std::pair<const Symbol*, uint64_t>> indexes;

    void handle(const ValueExpressionBase& e) {
        if (auto it = locals.find(&e.symbol); it != locals.end())
            reads.insert(it->second.begin(), it->second.end());
        else reads.insert(&e.symbol);
    }
    void record_index(const ElementSelectExpression& e) {
        if (auto* v = e.selector().getSymbolReference()) {
            if (auto* t = e.value().type->getCanonicalType().as_if<PackedArrayType>())
                indexes.emplace_back(v, t->range.width());
        }
    }
    void handle(const ElementSelectExpression& e) {
        record_index(e);
        visitDefault(e);
    }
    void collect_lhs(const Expression& e, Symbols& targets, Symbols& index_reads) {
        auto collect = [&](const Expression& base) { collect_lhs(base, targets, index_reads); };
        auto index = [&](const Expression& expr) {
            index_reads.swap(reads);
            expr.visit(*this);
            index_reads.swap(reads);
        };
        if (auto* v = e.as_if<ValueExpressionBase>())
            targets.insert(&v->symbol);
        else if (auto* m = e.as_if<MemberAccessExpression>())
            collect(m->value());
        else if (auto* sel = e.as_if<ElementSelectExpression>()) {
            record_index(*sel);
            collect(sel->value());
            index(sel->selector());
        } else if (auto* range = e.as_if<RangeSelectExpression>()) {
            collect(range->value());
            index(range->left());
            index(range->right());
        } else if (auto* cat = e.as_if<ConcatenationExpression>()) {
            for (auto* part : cat->operands()) collect(*part);
        } else if (auto* conv = e.as_if<ConversionExpression>())
            collect(conv->operand());
        else if (e.kind == ExpressionKind::SimpleAssignmentPattern ||
                 e.kind == ExpressionKind::StructuredAssignmentPattern ||
                 e.kind == ExpressionKind::ReplicatedAssignmentPattern) {
            for (auto* part : static_cast<const AssignmentPatternExpressionBase&>(e).elements())
                collect(*part);
        }
    }
    void handle(const SignalEventControl& event) {
        if (event.edge != EdgeKind::None) {
            clocked = true;
            Symbols outer;
            outer.swap(reads);
            event.expr.visit(*this);
            structural.insert(reads.begin(), reads.end());
            reads.merge(outer);
        } else event.expr.visit(*this);
        if (event.iffCondition) event.iffCondition->visit(*this);
    }
    void handle(const ConcurrentAssertionStatement&) {}
    void handle(const ImmediateAssertionStatement&) {}

    // Slang separates headers (including patterns, case items, loop steps and
    // timing controls) from the statements they govern.
    template<typename T>
        requires std::derived_from<T, Statement> && requires(const T& s, Uses& u) {
            s.visitExprs(u);
            s.visitStmts(u);
        }
    void handle(const T& s) {
        auto outer = controls;
        bool was_clocked = clocked;
        reads.clear();
        s.visitExprs(*this);
        if constexpr (std::same_as<T, ForLoopStatement>) {
            for (auto* var : s.loopVars) {
                auto& init = locals[var];
                reads.insert(init.begin(), init.end());
            }
        }
        if constexpr (std::same_as<T, ConditionalStatement>) {
            if (clocked && depth == 0) reset_guard = reads;
        }
        controls.insert(reads.begin(), reads.end());
        if constexpr (!std::same_as<T, TimedStatement>) ++depth;
        s.visitStmts(*this);
        if constexpr (!std::same_as<T, TimedStatement>) --depth;
        if constexpr (std::same_as<T, ConditionalStatement>) {
            if (depth == 0) reset_guard.clear();
        }
        clocked = was_clocked;
        controls = std::move(outer);
    }
    void handle(const VariableDeclStatement& s) {
        auto& deps = locals[&s.symbol];
        if (auto* init = s.symbol.getInitializer()) {
            reads.clear();
            init->visit(*this);
            deps = controls;
            deps.insert(reads.begin(), reads.end());
        }
    }
    void handle(const AssignmentExpression& e) {
        Symbols lhs, outer, index_reads;
        outer.swap(reads);
        collect_lhs(e.left(), lhs, index_reads);
        if (e.timingControl) e.timingControl->visit(*this);
        e.right().visit(*this);
        bool registered = clocked && e.isNonBlocking();
        // A top-level branch loading a constant is a synchronous reset candidate.
        if (registered && depth == 1 && std::none_of(reads.begin(), reads.end(), signal))
            structural.insert(reset_guard.begin(), reset_guard.end());
        reads.merge(index_reads);
        for (auto* w : lhs) {
            if (registered) state.insert(w);
            if (!dependencies) {
                writes.insert(w);
                continue;
            }
            auto& deps = locals.contains(w) ? locals.at(w) :
                         registered ? (*dependencies)[w].clocked : (*dependencies)[w].comb;
            deps.insert(controls.begin(), controls.end());
            deps.insert(reads.begin(), reads.end());
        }
        // A nested assignment also contributes its value to the enclosing expression.
        outer.merge(reads);
        reads.swap(outer);
    }
};

struct Properties : ASTVisitor<Properties, VisitFlags::Statements> {
    std::map<string, Symbols> refs;
    string prefix;
    size_t module_prefix;
    void handle(const GenerateBlockSymbol& b) {
        if (b.isUninstantiated) return;
        auto outer = prefix;
        prefix = b.getHierarchicalPath().substr(module_prefix) + ".";
        visitDefault(b);
        prefix = std::move(outer);
    }
    void handle(const BlockStatement& b) {
        auto outer = prefix;
        // Slang also wraps a labeled assertion in its own statement block.
        if (b.blockSymbol && !b.blockSymbol->name.empty() && b.syntax != b.body.syntax)
            prefix += string(b.blockSymbol->name) + ".";
        visitDefault(b);
        prefix = std::move(outer);
    }
    void handle(const InstanceSymbol&) {}
    template<typename T>
    void collect(const T& s) {
        string label;
        if (s.assertionKind != AssertionKind::Assume) {
            if (s.assertionKind != AssertionKind::Assert || !s.syntax || !s.syntax->label) return;
            label = prefix + string(s.syntax->label->name.valueText());
        }
        Uses u;
        s.visitExprs(u);
        refs[label].insert(u.reads.begin(), u.reads.end());
    }
    void handle(const ImmediateAssertionStatement& s) { collect(s); }
    void handle(const ConcurrentAssertionStatement& s) { collect(s); }
};

struct Extract {
    Compilation& comp;
    Result& out;
    string root_prefix;
    std::map<const Symbol*, Dependencies> dependencies;
    std::map<const Symbol*, std::set<string>> drivers;
    std::map<std::pair<string,string>, Symbols> inputs;

    bool relative(const Symbol* s, string& out_path) const {
        auto hp = s->getHierarchicalPath();
        if (hp.size() <= root_prefix.size() || !hp.starts_with(root_prefix))
            return false;
        out_path = hp.substr(root_prefix.size());
        return true;
    }

    void slices(const Type& type, const string& path, std::string_view port,
                const string& select, uint64_t offset) {
        const Type& t = type.getCanonicalType();
        auto width = t.getBitWidth();
        if (auto* record = t.as_if<PackedStructType>()) {
            for (auto& f : record->membersOfType<FieldSymbol>())
                slices(f.getType(), path, port, select + "." + string(f.name), offset + f.bitOffset);
            return;
        }
        if (auto* array = t.as_if<PackedArrayType>()) {
            const auto& elem = array->elementType.getCanonicalType();
            if (width == 2 || elem.as_if<PackedStructType>() || elem.as_if<PackedArrayType>()) {
                int64_t index = array->range.right;
                for (uint64_t i = 0; i < width; i += elem.getBitWidth()) {
                    slices(elem, path, port, select + "[" + std::to_string(index) + "]", offset+i);
                    index += array->range.left < array->range.right ? -1 : 1;
                }
                return;
            }
        }
        out.add(t.isSigned() ? "signed" : "slice", path, port, select, width, offset);
    }

    string sv_decl(const Type& type, const string& var_name) const {
        if (auto* alias = type.as_if<TypeAliasType>()) {
            if (auto* scope = alias->getParentScope()) {
                auto& sym = scope->asSymbol();
                if (sym.kind == SymbolKind::Package && !sym.name.empty() && sym.name != "$unit")
                    return string(sym.name) + "::" + string(alias->name) + " " + var_name;
                if (sym.kind == SymbolKind::CompilationUnit || sym.name == "$unit")
                    return string(alias->name) + " " + var_name;
            }
        }
        const Type& t = type.getCanonicalType();
        if (t.isIntegral() && t.getBitWidth() > 0) {
            return (t.isSigned() ? "logic signed [" : "logic [") +
                   std::to_string(t.getBitWidth() - 1) + ":0] " + var_name;
        }
        if (auto* arr = t.as_if<FixedSizeUnpackedArrayType>()) {
            return sv_decl(arr->elementType,
                           var_name + "[" + std::to_string(arr->range.left) + ":" +
                               std::to_string(arr->range.right) + "]");
        }
        if (auto* st = t.as_if<UnpackedStructType>()) {
            string body = "struct { ";
            bool any = false;
            for (auto& f : st->membersOfType<FieldSymbol>()) {
                auto d = sv_decl(f.getType(), string(f.name));
                if (d.empty()) return "";
                body += d + "; ";
                any = true;
            }
            return any ? body + "} " + var_name : "";
        }
        return "";
    }

    bool unpacked_leaves(const Type& type, const string& select,
                         std::vector<std::pair<string, uint64_t>>& leaves) const {
        const Type& t = type.getCanonicalType();
        if (t.isIntegral() && t.getBitWidth() > 0) {
            leaves.emplace_back(select, t.getBitWidth());
            return true;
        }
        if (auto* st = t.as_if<UnpackedStructType>()) {
            size_t before = leaves.size();
            for (auto& f : st->membersOfType<FieldSymbol>())
                if (!unpacked_leaves(f.getType(), select + "." + string(f.name), leaves))
                    return false;
            return leaves.size() > before;
        }
        if (auto* arr = t.as_if<FixedSizeUnpackedArrayType>()) {
            int64_t idx = arr->range.left;
            int64_t step = arr->range.left <= arr->range.right ? 1 : -1;
            for (uint64_t k = 0; k < arr->range.width(); ++k, idx += step)
                if (!unpacked_leaves(arr->elementType,
                                     select + "[" + std::to_string(idx) + "]", leaves))
                    return false;
            return arr->range.width() > 0;
        }
        return false;
    }

    string attr(const Symbol& s) {
        string result;
        for (auto* a : comp.getAttributes(s)) {
            if ((a->name == "anyseq" || a->name == "anyconst") && a->getValue().isTrue()) {
                if (a->name == "anyseq") return "anyseq";
                result = a->name;
            }
        }
        return result;
    }
    std::map<string, std::vector<const ValueSymbol*>> vars;
    Symbols state, combinational;
    std::set<std::pair<const Symbol*, uint64_t>> indexes;

    void instance(const InstanceSymbol& inst, bool top) {
        string path = top ? "" : inst.getHierarchicalPath().substr(root_prefix.size());
        out.add("instance", path, inst.getDefinition().name);
        Properties props;
        props.module_prefix = inst.getHierarchicalPath().size() + 1;
        inst.body.visit(props);
        for (auto& [label, refs] : props.refs) {
            if (label.empty()) out.add("assume", path, "");
            for (auto* ref : refs) {
                string rel;
                if (signal(ref) && relative(ref, rel))
                    out.add("reference", path, label, rel);
            }
        }
        for (auto* p : inst.body.getPortList()) {
            auto* port = p->as_if<PortSymbol>();
            if (!port || port->direction == ArgumentDirection::Ref)
                throw std::runtime_error("unsupported port " + string(p->name));
            auto& t = port->getType();
            auto width = t.isIntegral() ? t.getBitWidth() : 0;
            auto dir = port->direction == ArgumentDirection::In ? "input" :
                       port->direction == ArgumentDirection::Out ? "output" : "inout";
            out.add("port", path, p->name, dir, width, t.isSigned());
            if (width) slices(t, path, p->name, "", 0);
            else if (top && port->direction == ArgumentDirection::In) {
                std::vector<std::pair<string, uint64_t>> leaves;
                auto decl = sv_decl(t, string(p->name));
                if (!decl.empty() && unpacked_leaves(t, "", leaves) && !leaves.empty()) {
                    out.add("decl", path, p->name, decl);
                    for (auto& [sel, w] : leaves) out.add("leaf", path, p->name, sel, w);
                }
            }
            if (!attr(*port).empty()) out.add("attribute",path,p->name,attr(*port),width);
            if (top) continue;
            auto* connection = inst.getPortConnection(*port);
            if (!connection || !connection->getExpression()) continue;
            Uses u;
            connection->getExpression()->visit(u);
            if (port->direction == ArgumentDirection::In) {
                if (std::none_of(u.reads.begin(), u.reads.end(), signal))
                    out.add("fixed",path,p->name);
                inputs[{path,string(p->name)}] = u.reads;
            } else {
                for (auto* s : u.writes) {
                    if (!signal(s)) continue;
                    drivers[s].insert(path);
                    auto& deps = dependencies[s].comb;
                    deps.insert(u.reads.begin(), u.reads.end());
                    if (port->internalSymbol) deps.insert(port->internalSymbol);
                    string rel;
                    if (relative(s, rel))
                        out.add("output", path, rel, path + "." + string(p->name));
                }
            }
        }
        scan(inst.body, path);
    }

    void emit(const string& path, const std::vector<const ValueSymbol*>& values) {
        for (auto* v : values) {
            string name;
            if (!relative(v, name)) continue;
            auto& t = v->getType().getCanonicalType();
            if (t.isIntegral()) {
                out.add("net", path, name, "", t.getBitWidth());
                if (state.contains(v)) {
                    auto* array = t.as_if<PackedArrayType>();
                    auto len = array && array->range.right == 0 && array->range.left >= 0
                                   ? array->range.width() : 0;
                    out.add("state", path, name, "", t.getBitWidth(), len);
                }
                for (auto [sym, len] : indexes)
                    if (v == sym) out.add("index", path, name, "", t.getBitWidth(), len);
                if (combinational.contains(v)) out.add("comb", path, name);
            }
            auto& deps = dependencies[v];
            for (auto* group : {&deps.comb, &deps.clocked}) {
                for (auto* dep : *group) {
                    string rel;
                    if (dep == v || !signal(dep) || !relative(dep, rel)) continue;
                    bool comb = group == &deps.comb;
                    out.add(comb ? "comb_gate" : "clocked_gate", path, name, rel);
                    if (comb || !deps.comb.contains(dep)) out.add("gate", path, name, rel);
                }
            }
        }
    }

    void scan(const Scope& scope, const string& path) {
        for (auto& s : scope.members()) {
            Uses u;
            if (auto* i = s.as_if<InstanceSymbol>()) {
                if (i->isModule()) instance(*i,false);
            } else if (auto* a = s.as_if<InstanceArraySymbol>()) scan(*a,path);
            else if (auto* a = s.as_if<GenerateBlockArraySymbol>()) {
                for (auto* b : a->entries) if (!b->isUninstantiated) scan(*b,path);
            } else if (auto* b = s.as_if<GenerateBlockSymbol>()) {
                if (!b->isUninstantiated) scan(*b,path);
            } else if (auto* p = s.as_if<ProceduralBlockSymbol>()) {
                if (p->procedureKind == ProceduralBlockKind::Initial ||
                    p->procedureKind == ProceduralBlockKind::Final) continue;
                u.clocked = p->procedureKind == ProceduralBlockKind::AlwaysFF;
                u.dependencies = &dependencies;
                p->getBody().visit(u);
                for (auto* control : u.structural) {
                    string rel;
                    if (signal(control) && relative(control, rel)) out.add("control", path, rel);
                }
            } else if (auto* c = s.as_if<ContinuousAssignSymbol>()) {
                c->getAssignment().visit(u);
                if (auto* a = c->getAssignment().as_if<AssignmentExpression>()) {
                    if (auto* lhs = a->left().as_if<ValueExpressionBase>())
                        combinational.insert(&lhs->symbol);
                }
            } else if (auto* p = s.as_if<ParameterSymbol>()) {
                auto& v = p->getValue();
                if (v.isInteger() && !v.integer().hasUnknown())
                    out.add("param", path, s.name, v.integer().toString(LiteralBase::Decimal,false));
            } else if (s.kind == SymbolKind::Net || s.kind == SymbolKind::Variable) {
                auto& value = s.as<ValueSymbol>();
                if (auto* expr = value.getInitializer()) {
                    expr->visit(u);
                    u.writes.insert(&s);
                    if (s.kind == SymbolKind::Net) combinational.insert(&s);
                }
                auto& t = value.getType();
                if (!s.name.empty()) {
                    vars[path].push_back(&value);
                    if (t.isIntegral()) {
                        auto kind = attr(s);
                        out.add("variable", path, s.name, kind, t.getBitWidth(), t.isSigned());
                    }
                }
            }
            state.insert(u.state.begin(), u.state.end());
            indexes.insert(u.indexes.begin(), u.indexes.end());
            for (auto* w : u.writes)
                dependencies[w].comb.insert(u.reads.begin(), u.reads.end());
        }
    }
    void resolve() {
        for (auto& [path, values] : vars) emit(path, values);
        for (auto& [key, pending] : inputs) {
            for (auto* v : pending) {
                string rel;
                if (signal(v) && relative(v, rel)) {
                    out.add("gate", key.first, key.first + "." + key.second, rel);
                    out.add("comb_gate", key.first, key.first + "." + key.second, rel);
                }
            }
            Symbols seen;
            std::set<string> paths;
            while (!pending.empty()) {
                auto* s = *pending.begin();
                pending.erase(s);
                if (!seen.insert(s).second) continue;
                for (auto& path : drivers[s]) paths.insert(path);
                auto& deps = dependencies[s];
                pending.insert(deps.comb.begin(), deps.comb.end());
                pending.insert(deps.clocked.begin(), deps.clocked.end());
            }
            for (auto& path : paths)
                if (path != key.first) out.add("driver", key.first, key.second, path);
        }
    }
};

extern "C" Result* slang_ffi_read(const char* top, const char* const* files, size_t count,
    const char* const* inc, size_t ni, const char* const* defs, size_t nd,
    bool preprocess, bool relaxed, const Row** rows, size_t* len) noexcept {
    try {
        auto result = std::make_unique<Result>();
        try {
            SourceManager sm;
            for (size_t i=0; i<ni; ++i) (void)sm.addUserDirectories(inc[i]);
            parsing::PreprocessorOptions pp;
            for (size_t i=0; i<nd; ++i) pp.predefines.emplace_back(defs[i]);
            CompilationOptions opts;
            if (top && !preprocess) opts.flags |= CompilationFlags::DisableInstanceCaching;
            if (relaxed) opts.flags |= CompilationFlags::AllowUseBeforeDeclare;
            if (top) opts.topModules.emplace(top);
            Bag bag;
            bag.set(pp);
            bag.set(opts);
            std::vector<std::string_view> paths(files, files+count);
            auto tree = SyntaxTree::fromFiles(paths, sm, bag);
            if (!tree) throw std::runtime_error(tree.error().first.message());
            Compilation comp(bag);
            comp.addSyntaxTree(*tree);
            DiagnosticEngine engine(sm);
            engine.setBaselineSeverity(diag::AlwaysInChecker, DiagnosticSeverity::Ignored);
            engine.setBaselineSeverity(diag::RangeWidthOOB, relaxed ? DiagnosticSeverity::Warning
                                                                     : DiagnosticSeverity::Error);
            if (relaxed) {
                // Slang v11 diagnoses out-of-range enum values separately.
                engine.setBaselineSeverity(diag::EnumValueSizeMismatch, DiagnosticSeverity::Warning);
                engine.setBaselineSeverity(diag::DeclarationsAtStart, DiagnosticSeverity::Warning);
            }
            Diagnostics errors;
            for (auto& d : (top || preprocess) ? comp.getAllDiagnostics() : comp.getParseDiagnostics())
                if (engine.getSeverity(d.code,d.location) >= DiagnosticSeverity::Error)
                    errors.push_back(d);
            if (!errors.empty()) throw std::runtime_error(DiagnosticEngine::reportAll(sm,errors));
            if (!preprocess) {
                Locations loc(sm,*result);
                (*tree)->root().visit(loc);
            }
            if (top || preprocess) {
                auto instances = comp.getRoot().topInstances;
                if (instances.empty()) throw std::runtime_error("no top-level module");
                if (instances.size() != 1) {
                    string message = "multiple top-level modules";
                    for (auto* inst : instances) message += " " + string(inst->name);
                    throw std::runtime_error(message + "; specify --top");
                }
                if (preprocess) {
                    SyntaxPrinter printer(sm);
                    printer.setExpandMacros(true).setExpandIncludes(true);
                    // Files need a separator even when the previous one lacks a trailing newline.
                    for (auto* member : (*tree)->root().as<CompilationUnitSyntax>().members)
                        printer.print(*member).append("\n");
                    result->add("source", instances[0]->name, printer.str());
                } else {
                    Extract e{comp,*result,instances[0]->getHierarchicalPath()+"."};
                    e.instance(*instances[0],true);
                    e.resolve();
                }
            }
        } catch (const std::exception& e) {
            result->add("error","",e.what());
        }
        *rows = result->rows.data();
        *len = result->rows.size();
        return result.release();
    } catch (...) { return nullptr; }
}
extern "C" void slang_ffi_result_free(Result* r) { delete r; }
