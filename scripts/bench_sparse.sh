#!/usr/bin/env bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Benchmarks of the sparse kernels against C loops, one per argument:
#   spmv    the products of a CSR matrix with a dense vector against a C CSR loop: `A *ᵥ x` (row kernel)
#           and `x *ᵥ A` (scatter kernel) of a `CsrMatrix Float64`, on the 5-point Laplacian of a
#           1000 x 1000 grid and a random matrix with 10 entries per row (n = 10^6), pointers and indices
#           at 32 and 64 bits.
#   bsrmv   the products of a block matrix with 3 x 3 blocks with a dense vector against a C BSR loop:
#           `A *ᵥ x` (fused row kernel) and `x *ᵥ A` (scatter kernel) of a
#           `CsrMatrix (SmallTensor Float64 h(3, 3))`, on the pattern of the 5-point Laplacian of a
#           1000 x 1000 grid (n = 10^6 block rows, 4 996 000 blocks), pointers and indices at 32 and 64 bits.
#   select  `diagonal` and `submatrix` of a `CsrMatrix Float64` against a C loop, on the 5-point Laplacian
#           of a 1000 x 1000 grid (n = 10^6 rows, 4 996 000 entries), pointers and indices at 32 and 64
#           bits: the diagonal, `A.submatrix free free` and `A.submatrix free fixed`, `free` the interior
#           nodes of the grid and `fixed` the boundary nodes.
#   access  the element access `A[i, j]` of a `CsrMatrix Float64` and `v[i]` of a `SparseVector Float64` against C loops
#           with the same binary search, pointers and indices at 32 and 64 bits: `10^6` random `A[i, j]` reads on the
#           5-point Laplacian of a 1000 x 1000 grid, `10^6` random `v[i]` reads on a vector of length `10^7` with
#           `10^6` stored entries, a `for_all` loop summing `A[i, j] * x[j]` by element access against the `A *ᵥ x`
#           kernel (`csr_elem_matvec`, `csr_matvec`) on the Laplacian of a 64 x 64 grid. It builds and runs
#           `sparseIndexBench` (`Benchmarks/SparseIndexBench.lean`) instead of `sparseBenchmark`.
#
# usage: scripts/bench_sparse.sh <spmv|bsrmv|select|access> [c_baseline.sh options, e.g. --rounds 8 --cpu 11 --bench NAME]
#        scripts/bench_sparse.sh --help       (this text; `scripts/c_baseline.sh --help` has the options)
#
# It builds `sparseBenchmark` (`sparseIndexBench` for `access`; `lake build <exe>`, never `lake clean` or `lake update`),
# then calls the load-gated harness scripts/c_baseline.sh with
#   --bench <benchmark> --lean 'env LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/<exe> FLAGS'
#   --c-src Benchmarks/CBaseline/sparse/<benchmark>.c --budget Benchmarks/CBaseline/sparse/<benchmark>.budget
#   --out .lake/benchmarks/<benchmark>.jsonl
# where FLAGS is `--lines` for spmv and access, `--lines --blocks` for bsrmv and `--lines --select` for select, and
# the options given here, which come last and so override those. The C source is compiled by the
# harness with `leanc -O3 -DNDEBUG -mfma -ffp-contract=off` into a temporary directory.
#
# RUN ONLY ON AN IDLE MACHINE, never from checks, workflow steps, `lake build` or tests: parallel work
# skews timings. The harness waits for the gate (the pinned core idle, load average below 6) and records
# `gated: false` when it never opens: a line with `gated: false` is ungated and must be flagged as such
# wherever its numbers are quoted; it does not settle a budget. The record is appended to
# .lake/benchmarks/<benchmark>.jsonl with the load of the machine.
#
# Exit code: that of c_baseline.sh (0 within budget, 1 a budget failed, 2 bad usage or output); 2 also
# for a missing or unknown benchmark.
set -eu
cd "$(dirname "$0")/.."

case "${1:-}" in
  -h|--help)
    sed -n '4,/^set -eu/{/^set -eu/d;s/^# \{0,1\}//;p}' "$0"
    exit 0 ;;
  spmv)   flags='--lines' ;;
  bsrmv)  flags='--lines --blocks' ;;
  select) flags='--lines --select' ;;
  access) flags='--lines'; exe=sparseIndexBench ;;
  "")     echo "bench_sparse: missing benchmark (spmv, bsrmv, select or access); see --help" >&2; exit 2 ;;
  *)      echo "bench_sparse: unknown benchmark '$1' (spmv, bsrmv, select or access); see --help" >&2; exit 2 ;;
esac
exe=${exe:-sparseBenchmark}
bench=$1
shift

harness=scripts/c_baseline.sh
[ -x "$harness" ] || [ -f "$harness" ] || { echo "bench_sparse: $harness not found" >&2; exit 2; }

lake build "$exe" >&2

exec bash "$harness" --bench "$bench" \
  --lean "env LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/$exe $flags" \
  --c-src "Benchmarks/CBaseline/sparse/$bench.c" \
  --budget "Benchmarks/CBaseline/sparse/$bench.budget" \
  --out ".lake/benchmarks/$bench.jsonl" \
  "$@"
