#!/bin/sh
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The checks of the pool of threads of the compiled host kernels (`c/numlean_par.c`) that need a C compiler, so they
# are not part of `lake test` (as `Tests/Kernel/Codegen/host-check.sh`):
#
# 1. `Par/topology.c`: the topology detection against fake sysfs trees (this machine, a hybrid Intel, a 6-core
#    laptop, a container with a cpuset and a quota, no sysfs);
# 2. `Par/stress.c`: 8 caller threads launching concurrently with teams 2, 7, 32, 4 and the symbolic words, nested
#    launches, fork(): every result the serial bits; natively, with NUMLEAN_THREADS unset, 1, 3 and 32, and under a
#    4-CPU affinity mask (`taskset`, when it exists);
# 3. the same under ThreadSanitizer (clang), which must report no race, and with the control kernel whose groups
#    overlap, for which it must report one (TSan sees through the pool);
# 4. invalid NUMLEAN_THREADS values stop the program with NumLean's message.
#
# Usage: Tests/Kernel/Host/par-check.sh            (from anywhere in the repository; exit status 0 when all pass)
set -e
cd "$(dirname "$0")/../../.."
T="$(mktemp -d)"
trap 'rm -rf "$T"' EXIT
CF="-std=gnu11 -O2 -g -Wall -Wextra -Werror -DNUMLEAN_PAR_STANDALONE -Ic"
fail=0

echo "== topology"
cc $CF Tests/Kernel/Host/Par/topology.c c/numlean_par.c -o "$T/topology" -pthread -lm
PAR_TMP="$T" "$T/topology" || fail=1

echo "== stress (native)"
cc $CF Tests/Kernel/Host/Par/stress.c c/numlean_par.c -o "$T/stress" -pthread -lm
for n in "" 1 3 32; do
  if [ -z "$n" ]; then "$T/stress" || fail=1; else NUMLEAN_THREADS=$n "$T/stress" || fail=1; fi
done
if command -v taskset >/dev/null 2>&1; then
  echo "-- under taskset -c 0-3 (a 4-CPU machine), NUMLEAN_THREADS=32"
  NUMLEAN_THREADS=32 taskset -c 0-3 "$T/stress" || fail=1
fi

echo "== invalid NUMLEAN_THREADS"
for v in 0 -1 abc 4097 "2 " 1e3; do
  if NUMLEAN_THREADS="$v" "$T/stress" > "$T/out" 2> "$T/err"; then
    echo "FAIL: NUMLEAN_THREADS='$v' did not stop the program"; fail=1
  elif ! grep -q "is not a number of threads from 1 to 4096" "$T/err"; then
    echo "FAIL: NUMLEAN_THREADS='$v': no message"; cat "$T/err"; fail=1
  else
    echo "NUMLEAN_THREADS='$v': stopped with the message"
  fi
done

if command -v clang >/dev/null 2>&1; then
  echo "== ThreadSanitizer"
  clang -std=gnu11 -O1 -g -fsanitize=thread -DNUMLEAN_PAR_STANDALONE -Ic Tests/Kernel/Host/Par/stress.c \
    c/numlean_par.c -o "$T/stress-tsan" -lm
  for n in "" 2 32; do
    NUMLEAN_THREADS=$n "$T/stress-tsan" nofork > "$T/tsan.txt" 2>&1 || true
    r=$(grep -c "WARNING: ThreadSanitizer" "$T/tsan.txt" || true)
    tail -1 "$T/tsan.txt"
    if [ "$r" != 0 ] || ! grep -q "0 mismatches" "$T/tsan.txt"; then
      echo "FAIL: ThreadSanitizer (NUMLEAN_THREADS='$n'): $r reports"; head -40 "$T/tsan.txt"; fail=1
    fi
  done
  "$T/stress-tsan" nofork control > "$T/tsan.txt" 2>&1 || true
  r=$(grep -c "WARNING: ThreadSanitizer: data race" "$T/tsan.txt" || true)
  echo "control (overlapping groups): $r races reported"
  [ "$r" -gt 0 ] || { echo "FAIL: ThreadSanitizer did not see the race of the control"; fail=1; }
else
  echo "== ThreadSanitizer: no clang, skipped"
fi

[ "$fail" = 0 ] && echo "par-check: all passed" || echo "par-check: FAILED"
exit "$fail"
