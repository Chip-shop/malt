# The preprocessor options reach every tool: the frontend, the simulator and
# EBMC. Run as cmake -DSMART=<smart> -DWORK=<dir> -P check.cmake.
set(fixture "${CMAKE_CURRENT_LIST_DIR}")
file(REMOVE_RECURSE "${WORK}")
file(MAKE_DIRECTORY "${WORK}")

# The header is not beside the design, so without -I no tool can read it.
execute_process(COMMAND "${SMART}" "${fixture}/pp.sv" --workdir "${WORK}/missing"
                RESULT_VARIABLE rc OUTPUT_QUIET ERROR_QUIET)
if(rc EQUAL 0)
    message(FATAL_ERROR "pp.sv was read without --include-dir")
endif()

# Each macro once, the command line's definition over the config file's
# (EBMC would keep the first), and the user's FORMAL over EBMC's default.
file(WRITE "${WORK}/config.json" "{\"define\": [\"PP_FLIP=1'b1\"]}")
execute_process(COMMAND "${SMART}" "${fixture}/pp.sv" --config "${WORK}/config.json"
                        -I "${fixture}/include" -DPP_GUARD "-DPP_FLIP=1'b0"
                        "-DFORMAL=1'b0" --traces 2 --cycles 8
                        --workdir "${WORK}/work" -o "${WORK}/mined.sv"
                RESULT_VARIABLE rc OUTPUT_VARIABLE out ERROR_VARIABLE out)
if(NOT rc EQUAL 0)
    message(FATAL_ERROR "smart failed (${rc}):\n${out}")
endif()
# y |-> a holds only if every tool saw PP_GUARD and both 0 values: the
# traces showed it, and EBMC proved it.
file(READ "${WORK}/mined.sv" mined)
if(NOT mined MATCHES "assert \\(\\(!\\(y\\) \\|\\| \\((a|b)\\)\\)\\)")
    message(FATAL_ERROR "no assertion that needs PP_GUARD was proved:\n${mined}")
endif()
