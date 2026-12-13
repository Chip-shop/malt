#include "CstExport.h"

#include <optional>
#include <stdexcept>
#include <string>
#include <string_view>

#include "slang/syntax/AllSyntax.h"
#include "slang/syntax/SyntaxTree.h"
#include "slang/syntax/SyntaxVisitor.h"
#include "slang/text/SourceManager.h"

namespace smart {
namespace emit {
namespace {

using namespace slang;
using namespace slang::syntax;

bool moduleNameMatches(std::string_view tokenValue, std::string_view target) {
    if (tokenValue == target) return true;
    // Handle escaped identifier form: "\foo" vs "foo"
    if (!target.empty() && target.front() == '\\' && tokenValue == target.substr(1))
        return true;
    if (!tokenValue.empty() && tokenValue.front() == '\\' && tokenValue.substr(1) == target)
        return true;
    return false;
}

class ModuleFinder : public SyntaxVisitor<ModuleFinder> {
public:
    ModuleFinder(const SourceManager& sm, std::string_view targetName)
        : sm_(sm), targetName_(targetName) {}

    void handle(const ModuleDeclarationSyntax& syntax) {
        if (syntax.kind == SyntaxKind::ModuleDeclaration && syntax.header &&
            !syntax.header->name.isMissing() &&
            moduleNameMatches(syntax.header->name.valueText(), targetName_)) {
            foundModule_ = true;
            if (!syntax.endmodule.isMissing()) {
                const SourceLocation loc = sm_.getFullyOriginalLoc(syntax.endmodule.location());
                if (loc && !endmoduleOffset_.has_value()) {
                    endmoduleOffset_ = loc.offset();
                }
            }
        }
        visitDefault(syntax);
    }

    bool foundModule() const { return foundModule_; }
    std::optional<std::size_t> endmoduleOffset() const { return endmoduleOffset_; }

private:
    const SourceManager& sm_;
    std::string_view targetName_;
    bool foundModule_ = false;
    std::optional<std::size_t> endmoduleOffset_;
};

}  // namespace

bool sourceDeclaresModuleCST(const std::string& source,
                             const std::string& moduleName) {
    if (moduleName.empty()) return false;
    auto tree = SyntaxTree::fromText(source);
    if (!tree) return false;

    ModuleFinder finder(tree->sourceManager(), moduleName);
    tree->root().visit(finder);
    return finder.foundModule();
}

std::size_t findModuleEndmoduleOffsetCST(const std::string& source,
                                         const std::string& moduleName) {
    if (moduleName.empty())
        throw std::runtime_error("cannot locate module with empty name");

    auto tree = SyntaxTree::fromText(source);
    if (!tree)
        throw std::runtime_error("slang failed to parse source for module '" + moduleName + "'");

    ModuleFinder finder(tree->sourceManager(), moduleName);
    tree->root().visit(finder);

    if (!finder.foundModule())
        throw std::runtime_error("module '" + moduleName + "' not found in the design");

    const auto offset = finder.endmoduleOffset();
    if (!offset.has_value() || *offset > source.size() ||
        source.compare(*offset, 9, "endmodule") != 0) {
        throw std::runtime_error("no endmodule for module '" + moduleName + "'");
    }

    return *offset;
}

}  // namespace emit
}  // namespace smart
