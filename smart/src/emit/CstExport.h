// CST-based SystemVerilog module/endmodule lookup behind a pure C++17 boundary.
// Slang C++20 headers stay private to CstExport.cpp.

#ifndef SMART_EMIT_CSTEXPORT_H
#define SMART_EMIT_CSTEXPORT_H

#include <cstddef>
#include <string>

namespace smart {
namespace emit {

// Returns true iff `source` declares `module <moduleName>` in slang's CST
// (ignoring comments, string literals, interfaces, programs, and other modules).
bool sourceDeclaresModuleCST(const std::string& source,
                             const std::string& moduleName);

// Returns the exact byte offset in `source` of the `endmodule` token closing
// `module <moduleName>`, using slang's CST.
// Throws std::runtime_error if the module is missing, malformed, or unclosed.
std::size_t findModuleEndmoduleOffsetCST(const std::string& source,
                                         const std::string& moduleName);

}  // namespace emit
}  // namespace smart

#endif  // SMART_EMIT_CSTEXPORT_H
