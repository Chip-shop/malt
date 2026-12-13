// CST-based SystemVerilog module/endmodule lookup behind a pure C++17 boundary.
// Slang C++20 headers stay private to CstExport.cpp.

#ifndef SMART_EMIT_CSTEXPORT_H
#define SMART_EMIT_CSTEXPORT_H

#include <cstddef>
#include <string>
#include <vector>

namespace smart {
namespace emit {

// Preprocessor & compilation-unit context for slang CST lookups so `ifdef`-gated
// modules and relative includes match the active design configuration.
struct CstContext {
    std::vector<std::string> files;        // Ordered compilation-unit files (optional)
    std::vector<std::string> defines;      // -D defines (bare NAME normalized to NAME=)
    std::vector<std::string> includeDirs;  // -I include directories
};

// Returns true iff `source` declares `module <moduleName>` in slang's active CST
// (ignoring comments, string literals, inactive `ifdef` branches, interfaces, and programs).
bool sourceDeclaresModuleCST(const std::string& source,
                             const std::string& moduleName,
                             const CstContext& ctx = {});

// Returns the exact byte offset in `source` of the `endmodule` token closing
// `module <moduleName>` in slang's active CST.
// Fails closed (throws std::runtime_error) on parse/preprocess errors, missing
// module, macro-expanded `endmodule`, or `endmodule` from an included file.
std::size_t findModuleEndmoduleOffsetCST(const std::string& source,
                                         const std::string& moduleName,
                                         const CstContext& ctx = {});

// File-based CST lookup using `SyntaxTree::fromFiles` with full active preprocessor
// context (`ctx.files`, `ctx.defines`, `ctx.includeDirs`).
bool fileDeclaresModuleCST(const std::string& targetFile,
                           const std::string& moduleName,
                           const CstContext& ctx = {});

// Returns the exact byte offset in `targetFile` of the `endmodule` token closing
// `module <moduleName>` using `SyntaxTree::fromFiles` and verifying that `endmodule`
// belongs directly to `targetFile`'s own source buffer (not a macro or included file).
std::size_t findModuleEndmoduleOffsetInFileCST(const std::string& targetFile,
                                               const std::string& moduleName,
                                               const CstContext& ctx = {});

}  // namespace emit
}  // namespace smart

#endif  // SMART_EMIT_CSTEXPORT_H
