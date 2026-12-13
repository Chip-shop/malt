# External dependencies are installed under .deps/ and otherTools/ by
# install.sh. No third-party source is committed to this repository.
#
# MALT no longer compiles or links against any CBMC/hw-cbmc C++ libraries:
# SystemVerilog parsing/elaboration is handled by slang (`slang_lib`), while
# formal verification invokes the external `ebmc` binary at runtime.

set(SMART_DEPS_ROOT "${CMAKE_SOURCE_DIR}/.deps" CACHE PATH
    "Locally installed SMART dependencies")
set(SMART_HWCBMC_DIR "" CACHE PATH
    "Optional prebuilt hw-cbmc checkout (used only to locate the external ebmc binary and sibling slang)")
set(SMART_EBMC_BIN "" CACHE FILEPATH
    "Optional explicit path to the external ebmc executable")

if(SMART_HWCBMC_DIR)
    get_filename_component(HWCBMC_DIR "${SMART_HWCBMC_DIR}" ABSOLUTE)
else()
    set(HWCBMC_DIR "${SMART_DEPS_ROOT}/hw-cbmc")
endif()

if(SMART_EBMC_BIN)
    get_filename_component(HWCBMC_EBMC "${SMART_EBMC_BIN}" ABSOLUTE)
else()
    set(HWCBMC_EBMC "${HWCBMC_DIR}/src/ebmc/ebmc")
endif()

if(SMART_EXTERNAL_HWCBMC AND NOT EXISTS "${HWCBMC_EBMC}")
    message(FATAL_ERROR
        "Missing external EBMC binary at ${HWCBMC_EBMC}. "
        "Build EBMC in the Crisp checkout first, or set SMART_EBMC_BIN / SMART_HWCBMC_DIR.")
endif()

find_path(NLOHMANN_INCLUDE_DIR nlohmann/json.hpp
    HINTS ${SMART_DEPS_ROOT}/include)
if(NOT NLOHMANN_INCLUDE_DIR)
    message(FATAL_ERROR
        "nlohmann/json.hpp not found. Run ./install.sh, or place it under "
        "${SMART_DEPS_ROOT}/include.")
endif()

# slang: SystemVerilog frontend (SlangFrontend) and CST rewriter (SimPrep).
# Isolated behind C++17 header boundaries so the rest of SMART stays C++17
# while slang itself compiles/links as C++20.
set(SLANG_ROOT "$ENV{SLANG_ROOT}" CACHE PATH "Path to slang source tree (with build/ subdirectory)")
set(SLANG_BUILD_DIR "$ENV{SLANG_BUILD_DIR}" CACHE PATH "Path to slang CMake build directory (defaults to SLANG_ROOT/build)")

if(NOT SLANG_ROOT)
    foreach(_slang_candidate
        "${SMART_DEPS_ROOT}/slang"
        "${HWCBMC_DIR}/../slang")
        if(EXISTS "${_slang_candidate}/include/slang/syntax/SyntaxTree.h")
            set(SLANG_ROOT "${_slang_candidate}")
            break()
        endif()
    endforeach()
endif()

if(SLANG_ROOT)
    get_filename_component(SLANG_ROOT "${SLANG_ROOT}" ABSOLUTE)
endif()
if(NOT SLANG_BUILD_DIR AND SLANG_ROOT)
    set(SLANG_BUILD_DIR "${SLANG_ROOT}/build")
endif()
if(SLANG_BUILD_DIR)
    get_filename_component(SLANG_BUILD_DIR "${SLANG_BUILD_DIR}" ABSOLUTE)
endif()

find_library(SLANG_SVLANG_LIB svlang
    HINTS "${SLANG_BUILD_DIR}/lib64" "${SLANG_BUILD_DIR}/lib"
    NO_DEFAULT_PATH)
find_library(SLANG_FMT_LIB fmt
    HINTS "${SLANG_BUILD_DIR}/lib64" "${SLANG_BUILD_DIR}/lib"
    NO_DEFAULT_PATH)

set(_slang_fmt_target)
set(_slang_fmt_include)
if(SLANG_FMT_LIB AND EXISTS "${SLANG_BUILD_DIR}/_deps/fmt-src/include/fmt/core.h")
    set(_slang_fmt_target "${SLANG_FMT_LIB}")
    set(_slang_fmt_include "${SLANG_BUILD_DIR}/_deps/fmt-src/include")
else()
    find_package(fmt 12.1 QUIET)
    if(TARGET fmt::fmt)
        set(_slang_fmt_target fmt::fmt)
    endif()
endif()

if(NOT SLANG_ROOT
   OR NOT EXISTS "${SLANG_ROOT}/include/slang/syntax/SyntaxTree.h"
   OR NOT EXISTS "${SLANG_BUILD_DIR}/source/slang/syntax/AllSyntax.h"
   OR NOT SLANG_SVLANG_LIB
   OR NOT _slang_fmt_target)
    message(FATAL_ERROR
        "slang static library or generated headers/fmt not found. Run ./install.sh, or pass "
        "-DSLANG_ROOT=<slang-src> (and optionally -DSLANG_BUILD_DIR=<slang-build>) where "
        "include/slang/syntax/SyntaxTree.h, source/slang/syntax/AllSyntax.h, libsvlang.a, "
        "and bundled libfmt.a (or system fmt::fmt) exist.")
endif()

set(SLANG_INCLUDE_DIRS
    "${SLANG_ROOT}/include"
    "${SLANG_ROOT}/external"
    "${SLANG_BUILD_DIR}/source")
if(_slang_fmt_include)
    list(APPEND SLANG_INCLUDE_DIRS "${_slang_fmt_include}")
endif()

add_library(slang_lib INTERFACE)
target_include_directories(slang_lib SYSTEM INTERFACE ${SLANG_INCLUDE_DIRS})
target_compile_definitions(slang_lib INTERFACE SLANG_BOOST_SINGLE_HEADER)
target_link_libraries(slang_lib INTERFACE "${SLANG_SVLANG_LIB}" "${_slang_fmt_target}")
