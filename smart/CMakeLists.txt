# The SMART build. The flex prefix and generated file names must match exactly
# or the VCD parser symbols will not link.

find_package(FLEX REQUIRED)
find_package(BISON REQUIRED)
find_package(Threads REQUIRED)

if(SMART_EXTERNAL_HWCBMC)
    # The pinned static package supplies matching headers, archives and CLI.
    set(CVC5_ROOT "${CMAKE_SOURCE_DIR}/.deps/cvc5-1.4.2" CACHE PATH
        "cvc5 1.4.2 static installation")
    get_filename_component(CVC5_ROOT "${CVC5_ROOT}" ABSOLUTE)
    set(CVC5_EXECUTABLE "${CVC5_ROOT}/bin/cvc5")
    execute_process(COMMAND "${CVC5_EXECUTABLE}" --version
        RESULT_VARIABLE CVC5_VERSION_RESULT OUTPUT_VARIABLE CVC5_VERSION_TEXT)
    if(NOT CVC5_VERSION_RESULT STREQUAL "0" OR
       NOT CVC5_VERSION_TEXT MATCHES "^cvc5 1[.]4[.]2([ \n]|$)")
        message(FATAL_ERROR "Expected cvc5 1.4.2 under ${CVC5_ROOT}. Run 'make deps' or set CVC5_ROOT.")
    endif()

    set(CVC5_LIB_DIR "${CVC5_ROOT}/lib")
    if(NOT EXISTS "${CVC5_LIB_DIR}/libcvc5.a")
        set(CVC5_LIB_DIR "${CVC5_ROOT}/lib64")
    endif()
    set(CVC5_STATIC_LIBS)
    foreach(dep cvc5parser cvc5 cadical picpolyxx picpoly mpfr gmpxx gmp)
        set(archive "${CVC5_LIB_DIR}/lib${dep}.a")
        if(NOT EXISTS "${archive}")
            message(FATAL_ERROR "Missing cvc5 static dependency ${archive}")
        endif()
        list(APPEND CVC5_STATIC_LIBS "${archive}")
    endforeach()
    if(NOT EXISTS "${CVC5_ROOT}/include/cvc5/cvc5_parser.h")
        message(FATAL_ERROR "Missing cvc5 headers under ${CVC5_ROOT}/include")
    endif()

    set(CVC5_INCLUDE_DIR "${CVC5_ROOT}/include")
else()
    # libcvc5: the solver behind SyGuS (WP6) and the MUS/minimiser (WP5). Point
    # CVC5_ROOT at an install prefix (otherTools/cvc5 by default, which is what
    # install.sh builds).
    set(CVC5_ROOT "${CMAKE_SOURCE_DIR}/otherTools/cvc5" CACHE PATH
        "cvc5 install prefix (headers + static libs)")
    find_path(CVC5_INCLUDE_DIR cvc5/cvc5.h HINTS ${CVC5_ROOT}/include)
    find_library(CVC5_LIBRARY cvc5 HINTS ${CVC5_ROOT}/lib64 ${CVC5_ROOT}/lib)
    find_library(CVC5_PARSER_LIBRARY cvc5parser HINTS ${CVC5_ROOT}/lib64 ${CVC5_ROOT}/lib)
    if(NOT CVC5_INCLUDE_DIR OR NOT CVC5_LIBRARY OR NOT CVC5_PARSER_LIBRARY)
        message(FATAL_ERROR
            "libcvc5 not found under ${CVC5_ROOT}. Build it once with "
            "tools/build-cvc5.sh, or pass -DCVC5_ROOT=<prefix>.")
    endif()

    # The static build pulls its own dependencies in; list them explicitly since
    # the install ships no CMake usage requirements for them.
    foreach(dep cadical picpolyxx picpoly gmpxx gmp)
        find_library(CVC5_DEP_${dep} ${dep} HINTS ${CVC5_ROOT}/lib64 ${CVC5_ROOT}/lib)
        if(CVC5_DEP_${dep})
            list(APPEND CVC5_DEPS ${CVC5_DEP_${dep}})
        endif()
    endforeach()
    set(CVC5_STATIC_LIBS
        ${CVC5_PARSER_LIBRARY} ${CVC5_LIBRARY} ${CVC5_DEPS})

    set(CVC5_EXECUTABLE "${CVC5_ROOT}/bin/cvc5")
endif()

add_library(cvc5_api INTERFACE)
target_include_directories(cvc5_api INTERFACE "${CVC5_INCLUDE_DIR}")
target_compile_definitions(cvc5_api INTERFACE SMART_CVC5_PATH="${CVC5_EXECUTABLE}")
target_link_libraries(cvc5_api INTERFACE ${CVC5_STATIC_LIBS})

set(SMART_SRC ${CMAKE_CURRENT_SOURCE_DIR}/src)
set(SMART_GENERATED ${CMAKE_CURRENT_BINARY_DIR}/generated)
file(MAKE_DIRECTORY ${SMART_GENERATED})

# --- VCD parser (flex/bison) ------------------------------------------------
# `-P VCDParser` and the .hpp names are load-bearing: VCDScanner.l includes
# "VCDParser.hpp" and the grammar declares `%define api.prefix {VCDParser}`.
bison_target(VCDParser
    ${SMART_SRC}/parser/VCDParser.ypp
    ${SMART_GENERATED}/VCDParser.cpp
    DEFINES_FILE ${SMART_GENERATED}/VCDParser.hpp
    COMPILE_FLAGS "-v")

flex_target(VCDScanner
    ${SMART_SRC}/parser/VCDScanner.l
    ${SMART_GENERATED}/VCDScanner.cpp
    DEFINES_FILE ${SMART_GENERATED}/VCDScanner.hpp
    COMPILE_FLAGS "-P VCDParser")

add_flex_bison_dependency(VCDScanner VCDParser)

# --- the reusable core ------------------------------------------------------
set(SMART_CORE_SOURCES
    ${SMART_SRC}/parser/SmtFunctionParser.cpp
    ${SMART_SRC}/parser/SygusExpr.cpp
    ${SMART_SRC}/parser/VCDFile.cpp
    ${SMART_SRC}/parser/VCDFileParser.cpp
    ${SMART_SRC}/parser/VCDValue.cpp
    ${SMART_SRC}/tracer/Module.cpp
    ${SMART_SRC}/tracer/State.cpp
    ${SMART_SRC}/tracer/Trace.cpp
    ${SMART_SRC}/tracer/Value.cpp
    ${SMART_SRC}/helper/Timer.cpp
    ${SMART_SRC}/helper/VerilogChecker.cpp
    ${SMART_SRC}/sygus/StateMaker.cpp
    ${SMART_SRC}/sygus/SyGuSGenerater.cpp)

add_library(smart_ebmc STATIC
    ${SMART_SRC}/helper/Ebmc.cpp
    ${SMART_SRC}/helper/EbmcResident.cpp)
target_include_directories(smart_ebmc PRIVATE ${NLOHMANN_INCLUDE_DIR})
target_compile_definitions(smart_ebmc PRIVATE SMART_EBMC_PATH="${HWCBMC_EBMC}")
target_link_libraries(smart_ebmc PUBLIC Threads::Threads)

# --- cst_export: slang CST module/endmodule lookup behind C++17 boundary ----
add_library(smart_cst_export STATIC ${SMART_SRC}/emit/CstExport.cpp)
target_compile_features(smart_cst_export PRIVATE cxx_std_20)
target_include_directories(smart_cst_export PUBLIC ${SMART_SRC}/emit)
target_link_libraries(smart_cst_export PRIVATE slang_lib)

# --- emit (WP7): final EBMC gate + the file the user gets -------------------
add_library(smart_emit STATIC ${SMART_SRC}/emit/AssertionWriter.cpp)
target_include_directories(smart_emit PUBLIC ${SMART_SRC}/emit)
target_link_libraries(smart_emit PUBLIC smart_ebmc PRIVATE smart_cst_export)

add_library(smart_core STATIC
    ${SMART_CORE_SOURCES}
    ${SMART_SRC}/smart.cpp          # runSmartBlock(): one block, one process
    ${BISON_VCDParser_OUTPUTS}
    ${FLEX_VCDScanner_OUTPUTS})

target_include_directories(smart_core PUBLIC
    ${SMART_SRC}
    ${SMART_SRC}/parser
    ${SMART_SRC}/tracer
    ${SMART_SRC}/helper
    ${SMART_SRC}/sygus
    ${SMART_GENERATED}
    ${NLOHMANN_INCLUDE_DIR})

target_link_libraries(smart_core PUBLIC Threads::Threads cvc5_api smart_ebmc smart_emit)

# --- frontend ---------------------------------------------------------------
# SVModule is the frozen regex ORACLE and the ModuleInfo contract (WP2-regex);
# SlangFrontend fills the same struct from slang without any CBMC linkage.
add_library(smart_frontend STATIC ${SMART_SRC}/frontend/SVModule.cpp)
target_include_directories(smart_frontend PUBLIC ${SMART_SRC}/frontend)

# --- executables ------------------------------------------------------------
# smart.out: the single-block worker, kept as its own binary for debugging.
# The block logic itself lives in smart_core as runSmartBlock().
add_executable(smart_out ${SMART_SRC}/smart_main.cpp)
set_target_properties(smart_out PROPERTIES OUTPUT_NAME smart.out)
target_link_libraries(smart_out PRIVATE smart_core)

# Standalone frontend dump + spec tests (WP2-regex evidence, kept green).
add_executable(frontend_dump ${SMART_SRC}/frontend/frontend_dump.cpp)
target_link_libraries(frontend_dump PRIVATE smart_frontend)

add_executable(test_svmodule ${SMART_SRC}/frontend/test_svmodule.cpp)
target_link_libraries(test_svmodule PRIVATE smart_frontend)

# --- the slang-backed frontend ----------------------------------------------
# Compiles SlangFrontend.cpp as C++20 behind a pure C++17 header boundary.
add_library(smart_slang_frontend STATIC
    ${SMART_SRC}/frontend/SlangFrontend.cpp)
target_compile_features(smart_slang_frontend PRIVATE cxx_std_20)
target_link_libraries(smart_slang_frontend PUBLIC smart_frontend PRIVATE slang_lib)

add_executable(slang_frontend_dump ${SMART_SRC}/frontend/slang_frontend_dump.cpp)
target_link_libraries(slang_frontend_dump PRIVATE smart_slang_frontend)

# --- simprep (M1a): slang CST assertion stripper behind C++17 boundary -------
add_library(smart_simprep STATIC ${SMART_SRC}/simgen/SimPrep.cpp)
target_compile_features(smart_simprep PRIVATE cxx_std_20)
target_include_directories(smart_simprep PUBLIC ${SMART_SRC}/simgen)
target_link_libraries(smart_simprep PRIVATE slang_lib)

# --- simgen (WP3): Verilator by default; optional Icarus backend -------------
add_library(smart_simgen STATIC
    ${SMART_SRC}/simgen/Harness.cpp
    ${SMART_SRC}/simgen/Verilator.cpp
    ${SMART_SRC}/simgen/Fuzz.cpp)
target_include_directories(smart_simgen PUBLIC ${SMART_SRC}/simgen)
target_link_libraries(smart_simgen PUBLIC smart_frontend smart_simprep)

add_executable(simgen_run ${SMART_SRC}/simgen/simgen_run.cpp)
target_link_libraries(simgen_run PRIVATE smart_simgen smart_slang_frontend)

add_executable(test_verilator_driver ${SMART_SRC}/simgen/test_verilator_driver.cpp)
target_link_libraries(test_verilator_driver PRIVATE smart_simgen smart_core)

add_executable(test_simprep ${SMART_SRC}/simgen/test_simprep.cpp)
target_link_libraries(test_simprep PRIVATE smart_simgen)

add_executable(test_sampling_and_m2 ${SMART_SRC}/simgen/test_sampling_and_m2.cpp)
target_link_libraries(test_sampling_and_m2 PRIVATE smart_simgen smart_blocks smart_core)
target_compile_definitions(test_sampling_and_m2 PRIVATE
    SMART_BIN_PATH="$<TARGET_FILE:smart>")

# --- pipeline (WP4): options/config, workdir, orchestration ----------------
# Options is separate from the rest of the pipeline because smart_core needs it
# too (a block reads the same config), and smart_core must not depend on the
# orchestration it is orchestrated by.
add_library(smart_pipeline STATIC ${SMART_SRC}/pipeline/Options.cpp)
target_include_directories(smart_pipeline PUBLIC
    ${SMART_SRC}/pipeline
    ${NLOHMANN_INCLUDE_DIR})

target_link_libraries(smart_core PUBLIC smart_pipeline)

add_library(smart_blocks STATIC ${SMART_SRC}/pipeline/Blocks.cpp)
target_include_directories(smart_blocks PUBLIC ${SMART_SRC}/pipeline)
target_link_libraries(smart_blocks PUBLIC smart_core)

add_executable(test_options ${SMART_SRC}/pipeline/test_options.cpp)
target_link_libraries(test_options PRIVATE smart_pipeline)

# --- mus (WP5): MSA/MUS + the assertion minimiser, on libcvc5 ---------------
add_library(smart_mus STATIC ${SMART_SRC}/mus/Mus.cpp)
target_include_directories(smart_mus PUBLIC ${SMART_SRC}/mus)
target_link_libraries(smart_mus PUBLIC cvc5_api)

add_executable(test_mus ${SMART_SRC}/mus/test_mus.cpp)
target_link_libraries(test_mus PRIVATE smart_mus)

add_executable(mus_bench ${SMART_SRC}/mus/mus_bench.cpp)
target_link_libraries(mus_bench PRIVATE smart_mus)

# --- automaton: smallest separating safety automata, on CaDiCaL ------------
# cvc5's static dependencies already bring libcadical.a; nothing else is new.
add_library(smart_automaton STATIC
    ${SMART_SRC}/automaton/AutomatonToSva.cpp
    ${SMART_SRC}/automaton/ObsEquivPredicates.cpp
    ${SMART_SRC}/automaton/SafetyAutomaton.cpp
    ${SMART_SRC}/automaton/SatAutomatonLearner.cpp
    ${SMART_SRC}/automaton/TraceSet.cpp
    ${SMART_SRC}/automaton/VcdTraceReader.cpp)
target_include_directories(smart_automaton PUBLIC ${SMART_SRC}/automaton)
target_link_libraries(smart_automaton PRIVATE cvc5_api smart_core)

add_executable(test_automaton ${SMART_SRC}/automaton/test_automaton.cpp)
target_link_libraries(test_automaton PRIVATE smart_automaton smart_core)

# --- egraph: word-level SVA predicates up to proved equality -----------------
add_library(smart_egraph STATIC
    ${SMART_SRC}/egraph/EGraph.cpp
    ${SMART_SRC}/egraph/SvaExpr.cpp
    ${SMART_SRC}/egraph/SvaPredicatePool.cpp
    ${SMART_SRC}/egraph/SvaRules.cpp)
target_include_directories(smart_egraph PUBLIC ${SMART_SRC}/egraph)
target_link_libraries(smart_egraph PUBLIC smart_automaton)

add_executable(test_egraph ${SMART_SRC}/egraph/test_egraph.cpp)
target_include_directories(test_egraph PRIVATE ${SMART_SRC}/helper)
target_link_libraries(test_egraph PRIVATE smart_egraph smart_ebmc)

# --- counter: what is conserved at an interface, from traces -----------------
add_library(smart_counter STATIC ${SMART_SRC}/counter/BoundedCounterDiscovery.cpp ${SMART_SRC}/counter/LinearLaws.cpp)
target_include_directories(smart_counter PUBLIC ${SMART_SRC}/counter)
target_link_libraries(smart_counter PUBLIC smart_egraph)

add_executable(test_counter ${SMART_SRC}/counter/test_counter.cpp)
target_include_directories(test_counter PRIVATE ${SMART_SRC}/helper)
target_link_libraries(test_counter PRIVATE smart_counter smart_ebmc)

# --- ag: contracts between a child and its environment (smart --ag) --------
add_library(smart_ag STATIC
    ${SMART_SRC}/ag/AssumeGuarantee.cpp
    ${SMART_SRC}/ag/Contract.cpp
    ${SMART_SRC}/ag/Engine.cpp
    ${SMART_SRC}/ag/ModelChecker.cpp)
target_include_directories(smart_ag PUBLIC ${SMART_SRC}/ag)
target_link_libraries(smart_ag PUBLIC smart_automaton smart_egraph smart_mus smart_pipeline
    PRIVATE smart_core smart_simgen smart_slang_frontend)

add_executable(test_ag ${SMART_SRC}/ag/test_ag.cpp)
target_link_libraries(test_ag PRIVATE smart_ag smart_core)

add_executable(test_emit ${SMART_SRC}/emit/test_emit.cpp)
target_link_libraries(test_emit PRIVATE smart_emit)

# --- the smart binary -------------------------------------------------------
# THE product. It belongs in `all`: a plain `cmake --build build` must produce
# the tool, not everything except the tool.
add_executable(smart
    ${SMART_SRC}/main.cpp
    ${SMART_SRC}/pipeline/Pipeline.cpp
    ${SMART_SRC}/pipeline/BlockRunner.cpp
    ${SMART_SRC}/pipeline/WorkDir.cpp)
target_link_libraries(smart PRIVATE
    smart_ag smart_blocks smart_core smart_pipeline smart_simgen smart_emit smart_mus
    smart_slang_frontend)
# The product sits at the top of the build tree, not among the dev tools.
set_target_properties(smart PROPERTIES
    RUNTIME_OUTPUT_DIRECTORY ${CMAKE_BINARY_DIR})

# WP3 acceptance instrument: what the pipeline's OWN trace loader sees in a
# VCD. Builds without hw-cbmc, so it stays in `all`.
add_executable(vcd_signals ${SMART_SRC}/simgen/vcd_signals.cpp)
target_link_libraries(vcd_signals PRIVATE smart_core)

# Which VCD scopes become candidate variables, and under what name.
add_executable(test_trace ${SMART_SRC}/tracer/test_trace.cpp)
target_link_libraries(test_trace PRIVATE smart_blocks)

add_executable(test_blocks ${SMART_SRC}/pipeline/test_blocks.cpp)
target_link_libraries(test_blocks PRIVATE smart_blocks)
# GNU linker's test-only wrapper lets the suite vary the hardware query used
# by Options::defaultJobs without changing production worker scheduling.
target_link_options(test_blocks PRIVATE
    "-Wl,--wrap=_ZNSt6thread20hardware_concurrencyEv")

add_executable(test_smt_parser ${SMART_SRC}/parser/test_smt_parser.cpp)
target_link_libraries(test_smt_parser PRIVATE smart_core)

add_executable(test_bv_predicates ${SMART_SRC}/sygus/test_bv_predicates.cpp)
target_link_libraries(test_bv_predicates PRIVATE smart_core)
target_compile_definitions(test_bv_predicates PRIVATE
    SMART_TEST_SOURCE_DIR="${CMAKE_CURRENT_SOURCE_DIR}")

enable_testing()
# These read benchmark sources by relative path, so they must run from the
# repository root, not from the build tree.
add_test(NAME svmodule COMMAND test_svmodule
         WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
add_test(NAME options COMMAND test_options
         WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
add_test(NAME emit COMMAND test_emit)
add_test(NAME mus COMMAND test_mus)
add_test(NAME automaton COMMAND test_automaton)
add_test(NAME egraph COMMAND test_egraph)
add_test(NAME counter COMMAND test_counter)

add_test(NAME ag COMMAND test_ag)
# Cutting nets needs a newer EBMC than the one the other tests are pinned to.
set(SMART_AG_EBMC "" CACHE FILEPATH "EBMC with --cutpoint for the tests of smart --ag")
add_test(NAME ag_proofs COMMAND test_ag ${SMART_SRC}/ag/testdata
         ${CMAKE_CURRENT_BINARY_DIR}/ag-proofs-test)
set_tests_properties(ag_proofs PROPERTIES TIMEOUT 300 SKIP_RETURN_CODE 77)
if(SMART_AG_EBMC)
    set_tests_properties(ag_proofs PROPERTIES ENVIRONMENT "SMART_EBMC=${SMART_AG_EBMC}")
endif()
add_test(NAME trace COMMAND test_trace)
add_test(NAME blocks COMMAND test_blocks)
add_test(NAME smt_parser COMMAND test_smt_parser)
add_test(NAME bv_predicates COMMAND test_bv_predicates)
add_test(NAME verilator_driver COMMAND test_verilator_driver)
add_test(NAME simprep COMMAND test_simprep ${CMAKE_CURRENT_BINARY_DIR}/simprep-test)
add_test(NAME sampling_and_m2
         COMMAND test_sampling_and_m2 ${CMAKE_CURRENT_BINARY_DIR}/sampling-m2-test)
set_tests_properties(sampling_and_m2 PROPERTIES TIMEOUT 180)
add_test(NAME preprocessor
         COMMAND ${CMAKE_COMMAND} -DSMART=$<TARGET_FILE:smart>
                 -DWORK=${CMAKE_CURRENT_BINARY_DIR}/preprocessor-test
                 -P ${SMART_SRC}/pipeline/testdata/preprocessor/check.cmake)
set_tests_properties(preprocessor PROPERTIES TIMEOUT 300)
add_executable(test_slang_frontend ${SMART_SRC}/frontend/test_slang_frontend.cpp)
target_link_libraries(test_slang_frontend PRIVATE smart_slang_frontend)
add_test(NAME slang_frontend COMMAND test_slang_frontend)

add_executable(test_resident_ebmc ${SMART_SRC}/helper/test_resident_ebmc.cpp)
target_link_libraries(test_resident_ebmc PRIVATE smart_core smart_emit)
if(SMART_EXTERNAL_HWCBMC)
    add_test(NAME resident_ebmc
             COMMAND test_resident_ebmc ${CMAKE_CURRENT_BINARY_DIR}/resident-ebmc-test)
    set_tests_properties(resident_ebmc PROPERTIES TIMEOUT 180)
endif()

# The legacy benchmark generator is not in the product pipeline, but it is
# still shipped and has self-contained regression tests.
find_package(Python3 COMPONENTS Interpreter)
if(Python3_Interpreter_FOUND)
    add_test(NAME gen_bench
             COMMAND ${Python3_EXECUTABLE} -B
                     ${SMART_SRC}/python/test_gen_bench.py
             WORKING_DIRECTORY ${CMAKE_SOURCE_DIR})
    add_test(NAME bv_ab_plumbing
             COMMAND ${Python3_EXECUTABLE} -B
                     ${CMAKE_SOURCE_DIR}/tools/experiments/test_bv_ab.py)
endif()

# Also called by Crisp's test-smart integration suite.
add_executable(test_smart_ebmc ${SMART_SRC}/helper/test_smart_ebmc.cpp)
target_link_libraries(test_smart_ebmc PRIVATE smart_core smart_emit)
set_target_properties(test_smart_ebmc PROPERTIES
    RUNTIME_OUTPUT_DIRECTORY ${CMAKE_BINARY_DIR})

file(MAKE_DIRECTORY "${CMAKE_CURRENT_BINARY_DIR}/ebmc-tests")
foreach(checker IN ITEMS named legacy)
    set(checker_arg)
    if(checker STREQUAL "legacy")
        set(checker_arg legacy)
    endif()
    set(scope_fixture "${CMAKE_CURRENT_BINARY_DIR}/ebmc-tests/${checker}.sv")
    configure_file("${SMART_SRC}/helper/testdata/ebmc-scopes.sv" "${scope_fixture}" COPYONLY)
    add_test(NAME ebmc_${checker} COMMAND test_smart_ebmc "${scope_fixture}"
        "${CMAKE_CURRENT_BINARY_DIR}/ebmc-tests/${checker}.vcd" ${checker_arg})
    set_tests_properties(ebmc_${checker} PROPERTIES TIMEOUT 30)
endforeach()
