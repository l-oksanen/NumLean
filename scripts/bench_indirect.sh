#!/usr/bin/env bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Benchmark of the kernels that read or write through a table of indices against plain C loops, with the table or
# the keys in 32-bit and in 64-bit words (`indirectBenchmark`, Benchmarks/IndirectBenchmark.lean), `n = 2^20`:
#   gather_u32, gather_u64            `Tensor.gather` through a `LookupMap` of 32-bit words and of 64-bit
#                                     words, against `out[k] = x[idx[k]]`.
#   scatterAdd_u32, scatterAdd_u64    `Tensor.scatterAdd (Tensor.replicate 0)` of 2^20 values through a `LookupMap` of 32-bit
#                                     and of 64-bit words (the scatter-add into zeros, which is also what
#                                     `CooTensor.toDense` runs), against `out[idx[k]] += v[k]` in order.
#   bucket_u32, bucket_u64            `Tensor.bucket?` of 32-bit and of 64-bit keys below 4096 against a counting sort that
#                                     produces the permutation, its inverse and the offsets.
#   radixSort_u32, radixSort_u64      the stable radix sort of keys below 2^32 (two passes of 16 bits) in 32-bit and in
#                                     64-bit words (`Tensor.radixSort?`), against an LSD
#                                     radix sort with the same digits.
#
# usage: scripts/bench_indirect.sh [c_baseline.sh options, e.g. --rounds 8 --cpu 11]
#        scripts/bench_indirect.sh --help       (this text; `scripts/c_baseline.sh --help` has the options)
#
# It builds `indirectBenchmark` (`lake build indirectBenchmark`, never `lake clean` or `lake update`), then calls the
# load-gated harness scripts/c_baseline.sh with
#   --bench indirect --lean 'env LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/indirectBenchmark --lines'
#   --c-src Benchmarks/CBaseline/indirect.c --budget Benchmarks/CBaseline/indirect.budget
#   --out .lake/benchmarks/indirect.jsonl
# and the options given here, which come last and so override those. The C source is compiled by the harness with
# `leanc -O3 -DNDEBUG -mfma -ffp-contract=off` into a temporary directory.
#
# RUN ONLY ON AN IDLE MACHINE, never from checks, workflow steps, `lake build` or tests: parallel work skews timings.
# The harness waits for the gate (the pinned core idle, load average below 6) and records `gated: false` when it never
# opens: a line with `gated: false` is ungated and must be flagged as such wherever its numbers are quoted; it does
# not settle a budget. The record is appended to .lake/benchmarks/indirect.jsonl with the load of the machine.
#
# Exit code: that of c_baseline.sh (0 within budget, 1 a budget failed, 2 bad usage or output).
set -eu
cd "$(dirname "$0")/.."

case "${1:-}" in
  -h|--help)
    sed -n '4,/^set -eu/{/^set -eu/d;s/^# \{0,1\}//;p}' "$0"
    exit 0 ;;
esac

harness=scripts/c_baseline.sh
[ -x "$harness" ] || [ -f "$harness" ] || { echo "bench_indirect: $harness not found" >&2; exit 2; }

lake build indirectBenchmark >&2

exec bash "$harness" --bench indirect \
  --lean "env LD_LIBRARY_PATH=.lake/build/lib .lake/build/bin/indirectBenchmark --lines" \
  --c-src Benchmarks/CBaseline/indirect.c \
  --budget Benchmarks/CBaseline/indirect.budget \
  --out .lake/benchmarks/indirect.jsonl \
  "$@"
