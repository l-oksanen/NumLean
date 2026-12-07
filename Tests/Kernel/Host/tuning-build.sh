#!/bin/sh
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The tuning table of the host is fixed when NumLean is built (`NumLean/Kernel/Host/Tuning/Built.lean`): a new
# setting must make the table, and every module that imports it, out of date, so that two modules elaborated under
# two settings can never be imported together without rebuilding one of them. That is what kept the construction of
# NumLeanNativeFalse (`Certified/TuningFalse.lean`: one module per setting, each proving its value of one dot product
# by `native_decide`, a third importing both) from building: whichever module was built under the other setting is
# rebuilt under the setting of the build that imports it, and its proof then fails.
#
# The checks run `lake build --no-build` (exit code 3: a target is out of date; nothing is built):
#   1. the library is up to date under the setting of this build;
#   2. under another setting (a file that changes one entry) the built table and a module that imports it
#      (`NumLean.Kernel.Host.Auto`, the instances; `Tests.Kernel.Host.Tuning`) are out of date;
#   3. the same under the setting `native` with a cache that has a file of this CPU (`tuning-v1.txt` of the format 1,
#      then `tuning-v2.txt` of the format 2, which is preferred);
#   4. a setting that names no file is an error of the build that names it;
#   5. back under the setting of this build, everything is up to date again (the trace is the content of the
#      built file, so going back costs no rebuild).
# Run it after `lake build NumLeanAll Tests`, from any directory: `Tests/Kernel/Host/tuning-build.sh`.
set -u
cd "$(dirname "$0")/../../.."
T="$(mktemp -d)"
# the built file is rewritten by every `lake build`: put back the one of the setting of this build
trap 'lake build --no-build NumLean.Kernel.Host.Tuning.Built >/dev/null 2>&1; rm -rf "$T"' EXIT
fail=0
check() { # check NAME EXPECTED-EXIT ACTUAL-EXIT
  if [ "$2" = "$3" ]; then echo "tuning-build: $1: ok"; else echo "tuning-build: $1: exit $3, expected $2"; fail=1; fi
}
nobuild() { lake build --no-build NumLean.Kernel.Host.Tuning.Built NumLean.Kernel.Host.Auto Tests.Kernel.Host.Tuning \
  > "$T/out" 2>&1; echo $?; }

check "up to date under this setting" 0 "$(nobuild)"

printf 'numlean-tuning 1\nf64 dot fast 7:1\n' > "$T/other.txt"
r="$(NUMLEAN_TUNING_HOST="$T/other.txt" nobuild)"
check "another file: out of date" 3 "$r"
grep -q 'NumLean.Kernel.Host.Tuning.Built' "$T/out" || { echo "tuning-build: the built table is not named"; fail=1; }

CPU="$(sed -n 's/^model name[^:]*: *//p' /proc/cpuinfo | head -1)"
[ -n "$CPU" ] || CPU=cpu
SAFE="$(printf '%s' "$CPU" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//; s/[^A-Za-z0-9._-]/_/g')"
mkdir -p "$T/cache/numlean/host/$SAFE"
cp "$T/other.txt" "$T/cache/numlean/host/$SAFE/tuning-v1.txt"
r="$(unset NUMLEAN_TUNING_HOST; NUMLEAN_TUNING=native XDG_CACHE_HOME="$T/cache" nobuild)"
check "native with a file of this CPU (format 1, tuning-v1.txt): out of date" 3 "$r"
# the format 2 (tuning-v2.txt, read before tuning-v1.txt), with a schedule
printf 'numlean-tuning 2\nmachine model=test\nf64 gemm fast par compute=8:2\n' > "$T/cache/numlean/host/$SAFE/tuning-v2.txt"
r="$(unset NUMLEAN_TUNING_HOST; NUMLEAN_TUNING=native XDG_CACHE_HOME="$T/cache" nobuild)"
check "native with a file of this CPU (format 2, tuning-v2.txt): out of date" 3 "$r"
grep -q 'tuning-v2.txt' "$(pwd)/.lake/numlean-tuning/host.txt" || { echo "tuning-build: tuning-v2.txt not selected"; fail=1; }

r="$(NUMLEAN_TUNING_HOST="$T/missing.txt" nobuild)"
check "a missing file: an error" 1 "$r"
grep -q 'does not exist' "$T/out" || { echo "tuning-build: the missing file is not reported"; cat "$T/out"; fail=1; }

check "back to this setting: up to date" 0 "$(nobuild)"
[ "$fail" = 0 ] && echo "tuning-build: ok"
exit "$fail"
