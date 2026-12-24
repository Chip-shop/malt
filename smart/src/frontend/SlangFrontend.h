// SMART's input metadata from the slang SystemVerilog frontend.
// Pure C++17 header boundary: slang C++20 headers stay private to SlangFrontend.cpp.

#ifndef SMART_FRONTEND_SLANGFRONTEND_H
#define SMART_FRONTEND_SLANGFRONTEND_H

#include <string>
#include <vector>

#include "SVModule.h"

namespace smart {
namespace frontend {

struct FrontendOptions {
    // Additional design files to elaborate together with the main one (the
    // plan's multi-file case). The directory of the main file is scanned for
    // sibling `.sv`/`.v` files when `autoDiscoverSiblings` is set.
    std::vector<std::string> extraFiles;
    bool autoDiscoverSiblings = true;

    // `-I` paths for the Verilog preprocessor. The directory holding the
    // design is always searched, so `` `include "ibex_pkg.sv" `` resolves.
    std::vector<std::string> includePaths;
    // Extra `-D` defines, "NAME" or "NAME=VALUE".
    std::vector<std::string> defines;

    // Retained for compatibility with callers that inspect elaboration status.
    bool elaborated = true;
    std::string elaborationError;
};

// A part of a port with a type of its own: an element of a packed array or a
// field of a packed struct, down to scalars and plain vectors. Of a vector of two
// bits each is a part, as they are more often two flags than a number.
struct PortSlice {
    std::string select;  // "" for the whole port, "[1]", ".data", "[0].last"
    int width;
    int lsb;  // position in the port, from its low end
    bool isSigned = false;
};

struct InstancePort {
    std::string name;
    bool isInput;
    int width;                       // 0 if not of an integral type
    std::vector<PortSlice> slices;   // low bits first; empty if width is 0
    // Inputs only: the instances beside this one whose outputs reach the port
    // through the enclosing module's assignments, by path.
    std::vector<std::string> drivers;
};

struct ElaboratedInstance {
    std::string path;  // Dotted path below the top.
    // The same instance as an SV hierarchical reference below the top, each
    // segment escaped and each generate-loop index outside the escape:
    // `\lane [0].\u `. A simulator resolves it, so SMART never spells a
    // simulator's internal names.
    std::string reference;
    std::string module;
    std::vector<FreeReg> freeRegs;
    std::vector<std::string> inputs;
    std::vector<InstancePort> ports;  // inputs and outputs, in order
};

// Normalize a `-D` define for slang's PreprocessorOptions::predefines.
// Native EBMC and Verilator expand a bare `-D NAME` (without `=`) to empty,
// whereas slang defaults bare `NAME` to `1`. Appending `=` keeps slang in
// lockstep with EBMC and Verilator so MALT never elaborates a different
// circuit than the formal checker or simulator.
std::string normalizeDefineForSlang(const std::string& define);

// Parse and elaborate the design with slang, reporting errors via exceptions.
ModuleInfo parseModuleFile(const std::string& path, const std::string& top,
                           FrontendOptions& options,
                           std::vector<ElaboratedInstance>* instances = nullptr,
                           std::vector<std::string>* inputs = nullptr);

inline ModuleInfo parseModuleFile(const std::string& path, const std::string& top) {
    FrontendOptions options;
    return parseModuleFile(path, top, options);
}

// Does `path` declare a module called `name`? A cheap textual scan, used to
// keep a file that redeclares the top module — such as this tool's own
// previous output — out of a design's file list.
bool declaresModule(const std::string& path, const std::string& name);

}  // namespace frontend
}  // namespace smart

#endif  // SMART_FRONTEND_SLANGFRONTEND_H
