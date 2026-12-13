#include "SlangFrontend.h"

#include <algorithm>
#include <cctype>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <limits>
#include <map>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <string_view>
#include <unordered_map>
#include <unordered_set>
#include <vector>

#include "slang/ast/ASTVisitor.h"
#include "slang/ast/Compilation.h"
#include "slang/ast/statements/MiscStatements.h"
#include "slang/ast/symbols/AttributeSymbol.h"
#include "slang/ast/symbols/BlockSymbols.h"
#include "slang/ast/symbols/CompilationUnitSymbols.h"
#include "slang/ast/symbols/InstanceSymbols.h"
#include "slang/ast/symbols/ParameterSymbols.h"
#include "slang/ast/symbols/PortSymbols.h"
#include "slang/ast/symbols/ValueSymbol.h"
#include "slang/ast/symbols/VariableSymbols.h"
#include "slang/ast/types/Type.h"
#include "slang/diagnostics/DiagnosticEngine.h"
#include "slang/parsing/Lexer.h"
#include "slang/parsing/Parser.h"
#include "slang/parsing/Preprocessor.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/text/SourceManager.h"
#include "slang/util/Bag.h"

namespace smart {
namespace frontend {
namespace {

namespace fs = std::filesystem;
using namespace slang;
using namespace slang::ast;
using namespace slang::parsing;
using namespace slang::syntax;

int widthOf(const Type& type, const std::string& name) {
    if (type.isError() || !type.isIntegral())
        throw std::runtime_error("unsupported type for '" + name + "'");
    const uint64_t width = type.getBitWidth();
    if (width == 0 || width > static_cast<uint64_t>(std::numeric_limits<int>::max()))
        throw std::runtime_error("unsupported width for '" + name + "'");
    return static_cast<int>(width);
}

// Evaluate `(* anyseq *)`, `(* anyseq = 1 *)`, `(* anyseq = 0 *)`,
// `(* anyconst *)`, `(* anyconst = 0 *)`, etc. using slang's constant
// attribute evaluation rather than mere attribute presence.
std::string freeRegKindFromAttrs(std::span<const AttributeSymbol* const> attrs) {
    bool hasAnyseq = false;
    bool hasAnyconst = false;
    for (const auto* attr : attrs) {
        if (!attr) continue;
        if (attr->name != "anyseq" && attr->name != "anyconst") continue;
        const auto& val = attr->getValue();
        const bool truthy = !val.bad() && val.isTrue();
        if (attr->name == "anyseq")
            hasAnyseq = truthy;
        else if (attr->name == "anyconst")
            hasAnyconst = truthy;
    }
    if (hasAnyseq) return "anyseq";
    if (hasAnyconst) return "anyconst";
    return {};
}

std::vector<FreeReg> collectFreeRegs(const Compilation& comp, const InstanceBodySymbol& body) {
    // Attributes on ANSI port declarations may be attached to the PortSymbol
    // rather than its internal ValueSymbol, so check both.
    std::unordered_map<const Symbol*, std::string> portKinds;
    for (const auto* portSym : body.getPortList()) {
        if (!portSym || portSym->kind != SymbolKind::Port) continue;
        const auto& port = portSym->as<PortSymbol>();
        if (!port.internalSymbol) continue;
        const auto kind = freeRegKindFromAttrs(comp.getAttributes(port));
        if (!kind.empty()) portKinds[port.internalSymbol] = kind;
    }

    std::vector<FreeReg> regs;
    std::unordered_set<std::string> seen;
    for (const auto& member : body.members()) {
        if (member.kind != SymbolKind::Variable && member.kind != SymbolKind::Net) continue;
        if (member.name.empty()) continue;

        std::string kind = freeRegKindFromAttrs(comp.getAttributes(member));
        if (kind.empty()) {
            const auto it = portKinds.find(&member);
            if (it != portKinds.end()) kind = it->second;
        }
        if (kind.empty()) continue;

        const std::string name(member.name);
        if (!seen.insert(name).second) continue;

        const auto& valSym = member.as<ValueSymbol>();
        regs.push_back({std::move(kind), widthOf(valSym.getType(), name), name});
    }
    return regs;
}

std::vector<std::string> collectInputPortNames(const InstanceBodySymbol& body) {
    std::vector<std::string> inputPorts;
    for (const auto* portSym : body.getPortList()) {
        if (!portSym || portSym->kind != SymbolKind::Port) continue;
        const auto& port = portSym->as<PortSymbol>();
        if (port.direction == ArgumentDirection::In)
            inputPorts.emplace_back(port.name);
    }
    return inputPorts;
}

// The top's own scalar/integral variables that are not inputs: what the fuzzer
// can hash as state. Generate-block and instance contents are not the top's own.
std::vector<Variable> collectVariables(const InstanceBodySymbol& body) {
    std::unordered_map<const Symbol*, ArgumentDirection> portDirs;
    for (const auto* portSym : body.getPortList()) {
        if (!portSym || portSym->kind != SymbolKind::Port) continue;
        const auto& port = portSym->as<PortSymbol>();
        if (port.internalSymbol) portDirs[port.internalSymbol] = port.direction;
    }

    std::vector<Variable> result;
    std::unordered_set<std::string> seen;
    for (const auto& member : body.members()) {
        if (member.kind != SymbolKind::Variable && member.kind != SymbolKind::Net) continue;
        if (member.name.empty()) continue;

        bool isPort = false;
        const auto portIt = portDirs.find(&member);
        if (portIt != portDirs.end()) {
            if (portIt->second == ArgumentDirection::In) continue;
            if (portIt->second == ArgumentDirection::Out ||
                portIt->second == ArgumentDirection::InOut) {
                isPort = true;
            }
        }

        const auto& valSym = member.as<ValueSymbol>();
        const auto& type = valSym.getType();
        if (type.isError() || !type.isIntegral()) continue;

        const uint64_t width = type.getBitWidth();
        if (width == 0 || width > 64) continue;

        const std::string name(member.name);
        if (!seen.insert(name).second) continue;

        result.push_back({name, static_cast<int>(width), isPort});
    }

    std::sort(result.begin(), result.end(),
              [](const Variable& a, const Variable& b) { return a.name < b.name; });
    return result;
}

class AssumeFinder : public ASTVisitor<AssumeFinder, VisitFlags::Statements> {
public:
    bool found = false;

    void handle(const ImmediateAssertionStatement& stmt) {
        if (stmt.assertionKind == AssertionKind::Assume) found = true;
    }

    void handle(const ConcurrentAssertionStatement& stmt) {
        if (stmt.assertionKind == AssertionKind::Assume) found = true;
    }

    void handle(const InstanceSymbol&) {
        // Do not descend into child module instances; hasAssume is for the top module.
    }

    void handle(const GenerateBlockSymbol& sym) {
        if (!sym.isUninstantiated) visitDefault(sym);
    }
};

std::vector<std::string> collectDeclaredSignalNames(const InstanceBodySymbol& body) {
    std::vector<std::string> names;
    std::set<std::string> seen;
    for (const auto& member : body.members()) {
        if (member.kind == SymbolKind::Port) {
            const std::string name(member.name);
            if (!name.empty() && seen.insert(name).second) names.push_back(name);
        } else if (member.kind == SymbolKind::Variable || member.kind == SymbolKind::Net) {
            const std::string name(member.name);
            if (!name.empty() && seen.insert(name).second) names.push_back(name);
        }
    }
    return names;
}

std::string joinPath(const std::string& prefix, const std::string& seg) {
    return prefix.empty() ? seg : prefix + "." + seg;
}

void collectInstances(const Compilation& comp, const Scope& scope,
                      const std::string& pathPrefix, const std::string& refPrefix,
                      std::vector<ElaboratedInstance>& out);

void visitInstanceMember(const Compilation& comp, const Symbol& member,
                         const std::string& pathPrefix, const std::string& refPrefix,
                         std::vector<ElaboratedInstance>& out) {
    switch (member.kind) {
        case SymbolKind::Instance: {
            const auto& inst = member.as<InstanceSymbol>();
            if (!inst.isModule()) return;

            std::string segPath;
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
                segPath = baseName + idxSuffix;
                segRef = escapedIdentifier(baseName) + idxSuffix;
            } else {
                const std::string name(inst.name);
                segPath = name;
                segRef = escapedIdentifier(name);
            }

            const std::string fullPath = joinPath(pathPrefix, segPath);
            const std::string fullRef = joinPath(refPrefix, segRef);

            out.push_back({fullPath, fullRef, std::string(inst.getDefinition().name),
                           collectFreeRegs(comp, inst.body), collectInputPortNames(inst.body),
                           collectDeclaredSignalNames(inst.body)});

            collectInstances(comp, inst.body, fullPath, fullRef, out);
            break;
        }
        case SymbolKind::InstanceArray: {
            const auto& arr = member.as<InstanceArraySymbol>();
            for (const auto* elem : arr.elements) {
                if (elem) visitInstanceMember(comp, *elem, pathPrefix, refPrefix, out);
            }
            break;
        }
        case SymbolKind::GenerateBlockArray: {
            const auto& genArr = member.as<GenerateBlockArraySymbol>();
            const std::string extName = genArr.getExternalName();
            for (const auto* entry : genArr.entries) {
                if (!entry || entry->isUninstantiated) continue;
                const auto* idx = entry->getArrayIndex();
                const std::string idxStr =
                    idx ? idx->toString(LiteralBase::Decimal, false) : "0";
                const std::string segPath = extName + "[" + idxStr + "]";
                const std::string segRef = escapedIdentifier(extName) + "[" + idxStr + "]";
                collectInstances(comp, *entry, joinPath(pathPrefix, segPath),
                                 joinPath(refPrefix, segRef), out);
            }
            break;
        }
        case SymbolKind::GenerateBlock: {
            const auto& genBlk = member.as<GenerateBlockSymbol>();
            if (genBlk.isUninstantiated) return;
            const std::string extName = genBlk.getExternalName();
            collectInstances(comp, genBlk, joinPath(pathPrefix, extName),
                             joinPath(refPrefix, escapedIdentifier(extName)), out);
            break;
        }
        default:
            break;
    }
}

void collectInstances(const Compilation& comp, const Scope& scope,
                      const std::string& pathPrefix, const std::string& refPrefix,
                      std::vector<ElaboratedInstance>& out) {
    for (const auto& member : scope.members())
        visitInstanceMember(comp, member, pathPrefix, refPrefix, out);
}

ModuleInfo extractModuleInfo(const Compilation& comp, const InstanceSymbol& topInst) {
    ModuleInfo info;
    info.top = std::string(topInst.getDefinition().name);

    const auto& body = topInst.body;
    for (const auto* portSym : body.getPortList()) {
        if (!portSym) continue;
        if (portSym->kind == SymbolKind::Port) {
            const auto& port = portSym->as<PortSymbol>();
            const std::string name(port.name);
            if (port.direction == ArgumentDirection::Ref)
                throw std::runtime_error("unsupported ref port '" + name + "'");
            const std::string dir = port.direction == ArgumentDirection::InOut ? "inout"
                                  : port.direction == ArgumentDirection::Out   ? "output"
                                                                               : "input";
            const auto& type = port.getType();
            info.ports.push_back({dir, widthOf(type, name), name, type.isSigned()});
        } else if (portSym->kind == SymbolKind::MultiPort) {
            const auto& port = portSym->as<MultiPortSymbol>();
            const std::string name(port.name);
            if (port.direction == ArgumentDirection::Ref)
                throw std::runtime_error("unsupported ref port '" + name + "'");
            const std::string dir = port.direction == ArgumentDirection::InOut ? "inout"
                                  : port.direction == ArgumentDirection::Out   ? "output"
                                                                               : "input";
            const auto& type = port.getType();
            info.ports.push_back({dir, widthOf(type, name), name, type.isSigned()});
        } else if (portSym->kind == SymbolKind::InterfacePort) {
            throw std::runtime_error("unsupported interface port '" + std::string(portSym->name) +
                                     "'");
        }
    }

    for (const auto& param : body.membersOfType<ParameterSymbol>()) {
        const auto& val = param.getValue();
        if (!val.isInteger()) continue;
        const auto& sv = val.integer();
        if (sv.hasUnknown()) continue;
        const std::string name(param.name);
        if (sv.isSigned()) {
            const auto v = sv.as<int64_t>();
            if (!v.has_value())
                throw std::runtime_error("parameter '" + name +
                                         "' exceeds SMART's integer range");
            info.params[name] = static_cast<long long>(*v);
        } else {
            const auto v = sv.as<uint64_t>();
            if (!v.has_value() ||
                *v > static_cast<uint64_t>(std::numeric_limits<long long>::max()))
                throw std::runtime_error("parameter '" + name +
                                         "' exceeds SMART's integer range");
            info.params[name] = static_cast<long long>(*v);
        }
    }

    info.freeRegs = collectFreeRegs(comp, body);
    info.variables = collectVariables(body);

    AssumeFinder assumeFinder;
    body.visit(assumeFinder);
    info.hasAssume = assumeFinder.found;

    return info;
}

// Design files to hand to the frontend: the main one, anything the caller
// named, and — unless disabled — its sibling .sv/.v files, which is where
// multi-file designs like the i2c cores keep their submodules.
std::vector<std::string> designFiles(const std::string& path, const std::string& top,
                                     const FrontendOptions& options) {
    std::vector<std::string> files{path};
    auto alreadyListed = [&files](const std::string& candidate) {
        std::error_code error;
        for (const auto& listed : files) {
            if (fs::equivalent(listed, candidate, error)) return true;
        }
        return false;
    };

    for (const auto& extra : options.extraFiles) {
        if (!alreadyListed(extra)) files.push_back(extra);
    }

    if (options.autoDiscoverSiblings) {
        const auto parent = fs::path(path).parent_path();
        std::vector<std::string> siblings;
        std::error_code error;
        for (const auto& entry :
             fs::directory_iterator(parent.empty() ? fs::path(".") : parent, error)) {
            if (!entry.is_regular_file()) continue;
            const auto extension = entry.path().extension().string();
            if (extension != ".sv" && extension != ".v") continue;
            const auto candidate = entry.path().string();
            if (alreadyListed(candidate)) continue;
            // Never pull in a file that redeclares the top module — `smart`
            // writes <top>_assertion.sv next to its input, and a second run in
            // the same directory must not swallow its own previous output.
            if (!top.empty() && declaresModule(candidate, top)) continue;
            if (top.empty()) {
                std::ifstream sibling(candidate);
                std::string header;
                if (std::getline(sibling, header) &&
                    header.rfind("// Generated by SMART ", 0) == 0) {
                    continue;
                }
            }
            siblings.push_back(candidate);
        }
        std::sort(siblings.begin(), siblings.end());
        files.insert(files.end(), siblings.begin(), siblings.end());
    }

    return files;
}

}  // namespace

std::string normalizeDefineForSlang(const std::string& define) {
    if (define.find('=') == std::string::npos) return define + "=";
    return define;
}

bool declaresModule(const std::string& path, const std::string& name) {
    std::ifstream in(path);
    if (!in) return false;

    const std::string keyword = "module";
    std::string line;
    while (std::getline(in, line)) {
        for (std::size_t at = line.find(keyword); at != std::string::npos;
             at = line.find(keyword, at + 1)) {
            const bool startsWord =
                at == 0 || !(std::isalnum(static_cast<unsigned char>(line[at - 1])) ||
                             line[at - 1] == '_');
            if (!startsWord) continue;

            std::size_t after = at + keyword.size();
            if (after >= line.size() || !std::isspace(static_cast<unsigned char>(line[after])))
                continue;
            while (after < line.size() && std::isspace(static_cast<unsigned char>(line[after])))
                ++after;

            const std::size_t nameStart = after;
            while (after < line.size() &&
                   (std::isalnum(static_cast<unsigned char>(line[after])) || line[after] == '_'))
                ++after;
            if (after - nameStart == name.size() &&
                line.compare(nameStart, after - nameStart, name) == 0) {
                return true;
            }
        }
    }
    return false;
}

ModuleInfo parseModuleFile(const std::string& path, const std::string& top,
                           FrontendOptions& options,
                           std::vector<ElaboratedInstance>* instances,
                           std::vector<std::string>* inputs) {
    options.elaborated = true;
    options.elaborationError.clear();

    if (!fs::exists(path))
        throw std::runtime_error("cannot read design file: " + path);

    auto files = designFiles(path, top, options);

    SourceManager sm;
    const auto parent = fs::path(path).parent_path();
    (void)sm.addUserDirectories(parent.empty() ? "." : parent.string());
    for (const auto& include : options.includePaths)
        (void)sm.addUserDirectories(include);

    Bag bag;
    LexerOptions lexOpts;
    lexOpts.maxErrors = 64;
    bag.set(lexOpts);

    ParserOptions parseOpts;
    parseOpts.maxRecursionDepth = 2048;
    bag.set(parseOpts);

    PreprocessorOptions ppOpts;
    for (const auto& define : options.defines)
        ppOpts.predefines.push_back(normalizeDefineForSlang(define));
    bag.set(ppOpts);

    CompilationOptions compOpts;
    if (!top.empty()) compOpts.topModules.emplace(top);
    bag.set(compOpts);

    Compilation compilation(bag);
    std::vector<std::string_view> fileViews;
    fileViews.reserve(files.size());
    for (const auto& file : files) fileViews.emplace_back(file);

    // Use SyntaxTree::fromFiles so ordered inputs share a single compilation
    // unit and macro table, matching EBMC and SimPrep.
    auto treeOrErr = SyntaxTree::fromFiles(fileViews, sm, bag);
    if (!treeOrErr) {
        throw std::runtime_error("cannot read " + std::string(treeOrErr.error().second) + ": " +
                                 treeOrErr.error().first.message());
    }
    compilation.addSyntaxTree(*treeOrErr);

    const auto& root = compilation.getRoot();
    const auto& allDiags = compilation.getAllDiagnostics();

    DiagnosticEngine diagEngine(sm);
    Diagnostics errorDiags;
    for (const auto& diag : allDiags) {
        if (diagEngine.getSeverity(diag.code, diag.location) >= DiagnosticSeverity::Error)
            errorDiags.push_back(diag);
    }
    if (!errorDiags.empty()) {
        throw std::runtime_error("slang frontend failed:\n" +
                                 DiagnosticEngine::reportAll(sm, errorDiags));
    }

    if (root.topInstances.empty()) {
        if (!top.empty())
            throw std::runtime_error("module '" + top + "' not found");
        throw std::runtime_error("no top-level module found");
    }

    std::vector<const InstanceSymbol*> topModules;
    for (const auto* inst : root.topInstances) {
        if (inst && inst->isModule()) topModules.push_back(inst);
    }
    if (topModules.empty()) {
        if (!top.empty())
            throw std::runtime_error("module '" + top + "' not found");
        throw std::runtime_error("no top-level module found");
    }
    if (topModules.size() != 1) {
        std::string message = "multiple top-level modules";
        for (const auto* inst : topModules) {
            message += " ";
            message += inst->getDefinition().name;
        }
        throw std::runtime_error(message + "; specify top explicitly");
    }

    const auto& topInst = *topModules.front();
    if (instances != nullptr) {
        collectInstances(compilation, topInst.body, "", "", *instances);
        std::sort(instances->begin(), instances->end(),
                  [](const ElaboratedInstance& a, const ElaboratedInstance& b) {
                      if (a.path != b.path) return a.path < b.path;
                      return a.reference < b.reference;
                  });
        for (std::size_t i = 1; i < instances->size(); ++i) {
            if ((*instances)[i].path == (*instances)[i - 1].path) {
                throw std::runtime_error(
                    "ambiguous elaborated instance path '" + (*instances)[i].path +
                    "' (references '" + (*instances)[i - 1].reference + "' and '" +
                    (*instances)[i].reference + "')");
            }
        }
    }

    if (inputs != nullptr) *inputs = std::move(files);

    return extractModuleInfo(compilation, topInst);
}

}  // namespace frontend
}  // namespace smart
