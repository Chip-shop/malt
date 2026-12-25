# MALT

MALT mines SystemVerilog assertions and conservation laws from labeled traces or RTL. Trace fit produces a hypothesis. Only RTL replay can produce proof evidence.

## Build on Linux

Use Rust 2024 with Cargo resolver 3 and a C++20 compiler matching the prebuilt `libsvlang.a` archive (set `CXX`, and put the matching C/C++ toolchain on `PATH` or set `CARGO_TARGET_X86_64_UNKNOWN_LINUX_GNU_LINKER` if linking against a non-default GCC ABI). Run Cargo from this directory so it reads `.cargo/config.toml`.

```sh
export SLANG_ROOT=/path/to/slang
export SLANG_BUILD_DIR="$SLANG_ROOT/build"
export CADICAL_LIB_DIR=/path/to/cadical/lib
export CXX=g++
cargo build --locked --release -j 4
export PATH="${CARGO_TARGET_DIR:-$PWD/target}/release:$PATH"
```

Slang needs source headers, generated headers under `source/`, fmt headers under `_deps/fmt-src/include/`, and `libsvlang.a` + `libfmt.a` under `lib/` or `lib64/` in the build tree. The CaDiCaL directory must contain `libcadical.a`. For RTL conservation put Verilator, `ebmc-slang`, Crisp and Lean 4 `vmc-check` on PATH. Use trusted, unmodified tools.

## CLI

```sh
malt inspect --top top design.sv
malt inspect wave.vcd
malt sygus train.traces --top top --clock clk --reset rst_n --active-low > invariant.sv
malt automaton train.traces --states 5
malt bench-sygus train.traces --held-out test.traces
malt bench-automaton train.traces --held-out test.traces
malt bench-counter train.traces
malt conservation --top top --clock clk --reset rst_n --active-low \
  --goal top.u.empty --certify -I include -D ASSERT_ON package.sv design.sv
```

The two trace benchmarks are aliases of the corresponding learners. Supply `--top` to `sygus` for a bindable assertion using trace names relative to that top. Otherwise it prints the rule and training result. Each trace starts in the initial state. The header lists each name and width in bits. A label and row count precede hexadecimal samples.

```text
signals 2 x 8 y 8
trace + 2
01 03
02 02
trace - 1
03 03
```

Conservation uses the ordered RTL sources, a single positive-edge clock, a reset and a named child safety assertion. Check inferred control names and polarity. Each run writes its observations, candidate pool and replay artifacts under a fresh directory in `--workdir`. Use `--mine-only` for candidates alone. The default timeout is 480 seconds per external command. Exit codes are 0 for success, 1 for operational failure, 2 for unknown or mining alone, and 3 for a refuted goal. A proof depends on the design assumptions. With `--certify`, the checker must independently return `VERIFIED SAFE`.

## Libraries

| Crate | Entry points |
|---|---|
| `slang-sys` | `Sources::read` copies elaborated instance and connectivity data through a direct C++20 ABI. |
| `cadical-sys` | `Solver` owns a CaDiCaL instance and supports assumptions and failed literals. |
| `malt-ir` | `Value` / `BitVec`, `Expr::assertion`, `Trace::parse` and `formal::Oracle` provide bit semantics, SVA, VCD and typed RTL replay. Enable `simulation` for Verilator sampling. |
| `malt-sygus` | Parse `Examples`, refine with `LazyLearner::learn`, check `Rule::separates` and lower via `Rule::monitor`. Exact e-classes persist while sample signatures can split. |
| `malt-automaton` | `predicates::fit` ranks unsigned observations and returns a replayable machine. `learn` accepts predicate bitsets with optional pinned failures and canonical BFS numbering. |
| `malt-counter` | `laws` computes exact integer relations. `facts_at_ends`, `ArraySum`, `count` and `mine::Table::mine` produce additional candidates. |
| `malt-cli` | The `malt` binary wires together these libraries. |

Run `cargo doc --workspace --no-deps` for API details. The external parity test accepts `MALT_TRACES` pointing to the 177-case suite. RTL tests need the tools above.
