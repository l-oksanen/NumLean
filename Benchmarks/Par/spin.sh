#!/usr/bin/env bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The spin time of the pool's idle workers: `Benchmarks/Par/spin.c` built once per setting, fixed spins
# (`NUMLEAN_PAR_SPIN_FIXED`) and the adaptive rule of the pool with three caps (200 us is the default).
# Usage: Benchmarks/Par/spin.sh [out-file]   (run from the root of the repository, on an idle machine)
set -euo pipefail
out=${1:-/dev/stdout}
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
: > "$tmp/all"
for s in 0 5000 20000 50000 200000 1000000; do
  cc -std=gnu11 -O2 -DNUMLEAN_PAR_STANDALONE -DNUMLEAN_PAR_SPIN_NS=$s -DNUMLEAN_PAR_SPIN_FIXED -Ic \
    Benchmarks/Par/spin.c c/numlean_par.c -lpthread -lm -o "$tmp/spin$s"
  NUMLEAN_THREADS=16 "$tmp/spin$s" $s >> "$tmp/all"
done
for s in 50000 200000 1000000; do
  cc -std=gnu11 -O2 -DNUMLEAN_PAR_STANDALONE -DNUMLEAN_PAR_SPIN_NS=$s -Ic \
    Benchmarks/Par/spin.c c/numlean_par.c -lpthread -lm -o "$tmp/ad$s"
  NUMLEAN_THREADS=16 "$tmp/ad$s" adaptive$s >> "$tmp/all"
done
cat "$tmp/all" > "$out"
