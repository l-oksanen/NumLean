#!/usr/bin/env bash
# Benchmark of `diagonal` and `submatrix` of a `CsrMatrix Float64` against a C loop (rule 3 of
# ai/notes/sparse_fem_support_plan.md), on the 5-point Laplacian of a 1000 x 1000 grid (n = 10^6 rows, 4 996 000
# entries), pointers and indices at 32 and 64 bits: the diagonal, `A.submatrix free free` and
# `A.submatrix free fixed`, `free` the interior nodes of the grid and `fixed` the boundary nodes.
#
# usage: scripts/bench_select.sh [c_baseline.sh options, e.g. --rounds 8 --cpu 11 --bench NAME]
#        scripts/bench_select.sh --help       (the help of c_baseline.sh, which this script calls)
#
# It builds `sparseBenchmark` (`lake build sparseBenchmark`, never `lake clean` or `lake update`),
# then calls the load-gated harness scripts/c_baseline.sh with
#   --bench select --lean 'env LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/sparseBenchmark --lines --select'
#   --c-src Benchmarks/CBaseline/sparse/select.c --budget Benchmarks/CBaseline/sparse/select.budget
#   --out perf/kernels/select.jsonl
# and the options given here, which come last and so override those. The C source is compiled by the
# harness with `leanc -O3 -DNDEBUG -mfma -ffp-contract=off` into a temporary directory.
#
# RUN ONLY ON AN IDLE MACHINE, never from checks, workflow steps, `lake build` or tests: parallel work
# skews timings. The harness waits for the gate (the pinned core idle, load average below 6) and records
# `gated: false` when it never opens: a line with `gated: false` is ungated and must be flagged as such
# wherever its numbers are quoted; it does not settle a budget. The record is appended to
# perf/kernels/select.jsonl with the load of the machine.
#
# Exit code: that of c_baseline.sh (0 within budget, 1 a budget failed, 2 bad usage or output).
set -eu
cd "$(dirname "$0")/.."

case "${1:-}" in
  -h|--help)
    sed -n '2,/^set -eu/{/^set -eu/d;s/^# \{0,1\}//;p}' "$0"
    exit 0 ;;
esac

harness=scripts/c_baseline.sh
[ -x "$harness" ] || [ -f "$harness" ] || { echo "bench_select: $harness not found" >&2; exit 2; }

lake build sparseBenchmark >&2

exec bash "$harness" --bench select \
  --lean 'env LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/sparseBenchmark --lines --select' \
  --c-src Benchmarks/CBaseline/sparse/select.c \
  --budget Benchmarks/CBaseline/sparse/select.budget \
  --out perf/kernels/select.jsonl \
  "$@"
