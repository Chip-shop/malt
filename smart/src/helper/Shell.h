#ifndef SMART_HELPER_SHELL_H
#define SMART_HELPER_SHELL_H

#include <string>
#include <vector>

namespace smart {
namespace helper {

// Quote one argument for /bin/sh. In particular, a literal apostrophe has to
// close the single-quoted string, be emitted in double quotes, and reopen it.
inline std::string shellQuote(const std::string& text) {
    std::string quoted = "'";
    for (const char c : text) {
        if (c == '\'')
            quoted += "'\"'\"'";
        else
            quoted += c;
    }
    return quoted + "'";
}

// The macro a define ("NAME" or "NAME=VALUE") names.
inline std::string macroName(const std::string& define) {
    return define.substr(0, define.find('='));
}

// Each macro once, its last definition winning (a config file's defines come
// before the command line's). The tools disagree on a repeated macro: EBMC
// keeps the first definition, Verilator and iverilog the last.
inline std::vector<std::string> resolveDefines(const std::vector<std::string>& defines) {
    std::vector<std::string> resolved;
    for (const auto& define : defines) {
        auto same = resolved.begin();
        while (same != resolved.end() && macroName(*same) != macroName(define)) ++same;
        if (same == resolved.end())
            resolved.push_back(define);
        else
            *same = define;
    }
    return resolved;
}

// Preprocessor defines and include directories, spelled as Verilator,
// iverilog and EBMC all accept them.
inline std::string preprocessorFlags(const std::vector<std::string>& defines,
                                     const std::vector<std::string>& includeDirs) {
    std::string flags;
    for (const auto& define : defines) flags += " -D" + shellQuote(define);
    for (const auto& dir : includeDirs) flags += " -I" + shellQuote(dir);
    return flags;
}

}  // namespace helper
}  // namespace smart

#endif  // SMART_HELPER_SHELL_H
