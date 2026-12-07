#!/bin/sh
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The tuning data of one machine: runs the host tuner and the performance table of the host tensor algebra with
# the default tables, with the tuned tables and against OpenBLAS, and writes everything into
# `Benchmarks/Tuning/machines/<cpu>/` (`Benchmarks/Tuning/README.md` says what the files are and how to send them).
#
# Usage: Benchmarks/Tuning/collect.sh [--no-tune] [--no-blas] [--budget=SECONDS] [REPS]
#   REPS        the measurements per row of the table, the best is kept (default 5)
#   --no-tune   keep the `tuning-v2.txt` (or the older `tuning-v1.txt`) that the machine directory already has (do not
#               run the tuner again)
#   --no-blas   skip OpenBLAS (no `libopenblas` on the machine)
#   --budget=S  the time of the whole collection, builds included (default 900 s, or NUMLEAN_COLLECT_BUDGET)
# Environment: CORE (the core the measurements of one thread are pinned to, default 3); NUMLEAN_COLLECT_BUDGET the
# budget in seconds; NUMLEAN_COLLECT_MAX_CALL_MS the cap on one call (default: budget / 150, 6 s for 900 s).
#
# **One thread and several.** The tuner runs unpinned: it measures the tables of one thread in a child process that it
# pins to CORE itself, and the schedules of the matrix product on several threads in its own process
# (`Tools/Tune/Host.lean`). The performance tables (`table-*.txt`) are of one thread, pinned to CORE; the matrix
# product on several threads (`par-default.txt`, `par-tuned.txt`, `hostParBench`) runs unpinned, after the load
# average is checked.
#
# **The time budget.** A series (operation, precision, layout, implementation) stops growing at the first size whose
# call the last measured size predicts longer than the cap (`hostTableBench maxcall=`; the tuner the same with a
# quarter of it, `NUMLEAN_TUNE_MAX_CALL_MS`); a call longer than 1 s is measured once or twice; and every operation
# gets an equal share of what is left of the budget after the builds and the tuner, three quarters for the pass with
# the default tables (three implementations) and the rest for the tuned one (`hostTableBench deadline=`). A row cut
# either way is a `-` line followed by `# skipped … reason`, `cut` in `summary.md`, so the tables of all machines
# have the same rows.
#
# Nothing is written into the cache of the user (`~/.cache/numlean`): the tuner writes into the machine directory.
# The tables are fixed when NumLean is built (`NumLean/Kernel/TuningFiles.lean`), so the benchmark is built twice, with
# `NUMLEAN_TUNING_HOST=default` and with `NUMLEAN_TUNING_HOST=<that file>` (each build rebuilds the modules of NumLean
# that import the table); the checkout is left built with the tuned table, and the next `lake build` without the
# variable goes back to the default one. Run it on an idle machine on mains power; it takes at most its budget (15
# minutes by default; the rows that do not fit are marked as cut, see below).
set -e
cd "$(dirname "$0")/../.."
CORE="${CORE:-3}"
REPS=5
TUNE=1
BLAS=1
BUDGET="${NUMLEAN_COLLECT_BUDGET:-900}"
for a in "$@"; do
  case "$a" in
    --no-tune) TUNE=0 ;;
    --no-blas) BLAS=0 ;;
    --budget=*) BUDGET="${a#--budget=}" ;;
    *) REPS="$a" ;;
  esac
done
START=$(date +%s)
elapsed() { echo $(( $(date +%s) - START )); }
MAXCALL_MS="${NUMLEAN_COLLECT_MAX_CALL_MS:-$(( BUDGET * 1000 / 150 ))}"

# the device name as `Host.Tuning.device` finds it, made safe as `Tuning.sanitize` does
CPU="$(sed -n 's/^model name[^:]*: *//p' /proc/cpuinfo | head -1)"
[ -n "$CPU" ] || CPU=cpu
SAFE="$(printf '%s' "$CPU" | sed 's/^[[:space:]]*//; s/[[:space:]]*$//; s/[^A-Za-z0-9._-]/_/g')"
DIR="Benchmarks/Tuning/machines/$SAFE"
mkdir -p "$DIR"
echo "collect.sh: $CPU -> $DIR" >&2

lake build numleanTune >&2
BIN=.lake/build/bin
TMP="$(mktemp -d)"
trap 'rm -rf "$TMP"' EXIT

LOAD0="$(cut -d' ' -f1-3 /proc/loadavg)"
if [ "$TUNE" = 1 ]; then
  T0=$(date +%s)
  NUMLEAN_TUNE_CORE="$CORE" NUMLEAN_TUNE_MAX_CALL_MS=$(( MAXCALL_MS / 4 )) \
    NUMLEAN_TUNE_RAW="$(pwd)/$DIR/tune-raw.txt" "$BIN/numleanTune" --out "$TMP" host >&2
  echo "$(( $(date +%s) - T0 ))" > "$TMP/tune-seconds"
  cp "$TMP"/host/*/tuning-v2.txt "$DIR/tuning-v2.txt"
fi
# the table of the format 2; the `tuning-v1.txt` of an older collection is read as well (it has no schedules)
TFILE="$DIR/tuning-v2.txt"
[ -e "$TFILE" ] || TFILE="$DIR/tuning-v1.txt"
[ -e "$TFILE" ] || { echo "collect.sh: no $DIR/tuning-v2.txt (run without --no-tune)" >&2; exit 1; }
TUNED="$(pwd)/$TFILE"

# the benchmarks under the two tables: two builds
NUMLEAN_TUNING_HOST=default lake build hostTableBench hostParBench >&2
cp "$BIN/hostTableBench" "$TMP/bench-default"
cp "$BIN/hostParBench" "$TMP/par-default"
NUMLEAN_TUNING_HOST="$TUNED" lake build hostTableBench hostParBench >&2
cp "$BIN/hostTableBench" "$TMP/bench-tuned"
cp "$BIN/hostParBench" "$TMP/par-tuned"

# The two tables operation by operation, one right after the other, so that both see the same state of the machine
# (two whole passes are ten minutes apart, and on a laptop the clock and the load change in between). Each operation
# gets an equal share of what is left of the budget (a reserve kept for OpenBLAS), three quarters of it for the
# default pass; at least 5 s per operation.
: > "$DIR/table-default.txt"
: > "$DIR/table-tuned.txt"
RESERVE=$(( BUDGET / 10 ))
[ "$BLAS" = 1 ] && RESERVE=$(( RESERVE + BUDGET / 15 ))
TMEAS=$(elapsed)
LEFT=11
for op in sum dot axpy axpySelf scal mul gemv gemvNew ger gemm gemmNew; do
  SHARE=$(( (BUDGET - $(elapsed) - RESERVE) / LEFT ))
  [ "$SHARE" -ge 5 ] || SHARE=5
  DDL=$(( SHARE * 3 / 4 ))
  echo "collect.sh: $op: the default tables (generic, compiled, auto; ${DDL} s), then the tuned tables (auto)" >&2
  T1=$(date +%s)
  taskset -c "$CORE" "$TMP/bench-default" "$REPS" "op=$op" impl=generic,compiled,auto "maxcall=$MAXCALL_MS" \
    "deadline=$DDL" >> "$DIR/table-default.txt" 2>> "$TMP/default.log"
  TDL=$(( SHARE - ($(date +%s) - T1) ))
  [ "$TDL" -ge $(( SHARE / 4 )) ] || TDL=$(( SHARE / 4 ))
  taskset -c "$CORE" "$TMP/bench-tuned" "$REPS" "op=$op" impl=auto "maxcall=$MAXCALL_MS" "deadline=$TDL" \
    >> "$DIR/table-tuned.txt" 2>> "$TMP/tuned.log"
  LEFT=$(( LEFT - 1 ))
done
TMEAS=$(( $(elapsed) - TMEAS ))
# The matrix product on several threads, unpinned: with the default tables the unpacked tiles on the teams 1 to 16,
# the packed tiles on 16 and the dispatch (`auto`), then the dispatch with the tuned tables, per precision (a tenth
# of the budget, at least 60 s)
PB=$(( BUDGET / 10 ))
[ "$PB" -ge 60 ] || PB=60
SIZES=64,100,128,160,200,288,512,1000,2000
LOADP="$(cut -d' ' -f1-3 /proc/loadavg)"
: > "$DIR/par-default.txt"
: > "$DIR/par-tuned.txt"
PARCUT=""
for prec in f32 f64; do
  echo "collect.sh: the matrix product on several threads, $prec (load $LOADP)" >&2
  { timeout $(( PB / 4 )) "$TMP/par-default" 3 "prec=$prec" variant=c team=1,2,4,8,16 "n=$SIZES" &&
    timeout $(( PB / 16 )) "$TMP/par-default" 3 "prec=$prec" variant=p team=16 "n=$SIZES" &&
    timeout $(( PB / 16 )) "$TMP/par-default" 3 "prec=$prec" variant=auto "n=$SIZES,3000"; } \
    >> "$DIR/par-default.txt" 2>> "$TMP/par.log" || PARCUT=" (cut by the budget)"
  timeout $(( PB / 16 )) "$TMP/par-tuned" 3 "prec=$prec" variant=auto "n=$SIZES,3000" \
    >> "$DIR/par-tuned.txt" 2>> "$TMP/par.log" || PARCUT=" (cut by the budget)"
done
BLASINFO="not measured"
if [ "$BLAS" = 1 ]; then
  BB=$(( BUDGET - $(elapsed) ))
  [ "$BB" -ge 30 ] || BB=30
  echo "collect.sh: OpenBLAS (at most ${BB} s)" >&2
  FLAGS="$(pkg-config --cflags --libs openblas 2>/dev/null || echo -lopenblas)"
  # shellcheck disable=SC2086
  cc -O2 Benchmarks/Kernel/Host/TableOpenBLAS.c $FLAGS -o "$TMP/tableOpenBLAS"
  BLASCUT=""
  OPENBLAS_NUM_THREADS=1 timeout "$BB" stdbuf -oL taskset -c "$CORE" "$TMP/tableOpenBLAS" "$REPS" \
    > "$DIR/table-openblas.txt" 2> "$TMP/blas.log" || BLASCUT=" (cut by the budget after ${BB} s; the rows it printed are kept)"
  BLASINFO="$(sed -n 's/^# \(OpenBLAS.*\)$/\1/p' "$TMP/blas.log" | head -1)$BLASCUT"
fi
CUT="$(cat "$DIR/table-default.txt" "$DIR/table-tuned.txt" | grep -c '^# skipped' || true)"
LOAD1="$(cut -d' ' -f1-3 /proc/loadavg)"

flags() { grep -o -w -E "$1" /proc/cpuinfo | sort -u | tr '\n' ' '; }
# whether a logical CPU is in a list such as `0-11,16` (the format of /sys/devices/cpu_core/cpus)
inlist() { echo "$2" | tr ',' '\n' | awk -F- -v c="$1" '{ hi = ($2 == "") ? $1 : $2; if (c >= $1 && c <= hi) f = 1 } END { exit !f }'; }
# the type of a core on a hybrid CPU (Intel: performance or efficiency; Linux names them cpu_core and cpu_atom)
coretype() {
  if [ -r /sys/devices/cpu_core/cpus ] && inlist "$1" "$(cat /sys/devices/cpu_core/cpus)"; then echo "performance core (hybrid CPU: P-cores $(cat /sys/devices/cpu_core/cpus), E-cores $(cat /sys/devices/cpu_atom/cpus 2>/dev/null))"
  elif [ -r /sys/devices/cpu_atom/cpus ] && inlist "$1" "$(cat /sys/devices/cpu_atom/cpus)"; then echo "**efficiency core** (hybrid CPU: P-cores $(cat /sys/devices/cpu_core/cpus 2>/dev/null), E-cores $(cat /sys/devices/cpu_atom/cpus)): pin to a P-core with CORE=…"
  else echo "not a hybrid CPU"; fi
}
{
  echo "# $CPU"
  echo
  echo "* Collected $(date -u '+%Y-%m-%d %H:%M UTC') by \`Benchmarks/Tuning/collect.sh $*\`, NumLean commit \`$(git rev-parse --short HEAD)\`$(git diff --quiet HEAD -- lakefile.lean NumLean Tools Benchmarks/Kernel || echo ' (with local changes)')."
  echo "* CPU: $CPU; $(nproc) hardware threads; vector flags: $(flags 'sse4_2|avx|avx2|fma|avx512f|avx512vl|avx512bw|avx512dq|neon|asimd|sve')"
  echo "* The machine (\`numleanTune --describe\`, the line \`machine\` of the table): \`$("$BIN/numleanTune" --describe 2>/dev/null | head -1 || echo unknown)\`; the pool of threads of a process pinned to core $CORE: \`$(taskset -c "$CORE" "$BIN/numleanTune" --describe 2>/dev/null | sed -n 's/^# this process: //p')\`."
  echo "* Caches: L1d $(lscpu 2>/dev/null | sed -n 's/^L1d cache:[[:space:]]*//p'), L2 $(lscpu 2>/dev/null | sed -n 's/^L2 cache:[[:space:]]*//p'), L3 $(lscpu 2>/dev/null | sed -n 's/^L3 cache:[[:space:]]*//p')."
  echo "* OS: $(uname -sr); $( [ -r /sys/devices/system/cpu/cpu$CORE/cpufreq/scaling_governor ] && echo "governor of core $CORE: $(cat /sys/devices/system/cpu/cpu$CORE/cpufreq/scaling_governor)" || echo 'governor unknown'); power: $(cat /sys/class/power_supply/A*/online 2>/dev/null | head -1 | sed 's/1/mains/; s/0/battery/' || echo unknown)."
  echo "* The tables of one thread: pinned to core $CORE (\`taskset -c $CORE\`; the serial phase of the tuner pins itself there), best of $REPS measurements per row; the default and the tuned tables measured one operation after the other."
  echo "* The matrix product on several threads (\`par-default.txt\`: the variants and teams of \`hostParBench\` with the default tables; \`par-tuned.txt\`: the dispatch with the tuned tables): unpinned, best of 3, load average before $LOADP$PARCUT."
  echo "* The pinned core: $(coretype "$CORE"); max clock $(awk '{printf "%.2f GHz", $1 / 1e6}' "/sys/devices/system/cpu/cpu$CORE/cpufreq/cpuinfo_max_freq" 2>/dev/null || echo unknown); sibling threads $(cat "/sys/devices/system/cpu/cpu$CORE/topology/thread_siblings_list" 2>/dev/null || echo unknown)."
  echo "* Kernel builds: $(grep -q -w avx512f /proc/cpuinfo && echo 'the CPU has `avx512f`: the kernels with a second build for it (`@[kernel_extern (wide := "avx512f")]`, the AVX-512 GEMM tiles) run that build' || echo 'no `avx512f`: every kernel runs its baseline build (256-bit vectors at most)')."
  echo "* Lean: $(lake env lean --version | sed 's/^Lean (version \([^,]*\),.*/\1/'); leanc: $(lake env leanc --version 2>/dev/null | head -1 | sed 's/ (.*//'); \`moreLeancArgs\`: \`$(sed -n 's/.*moreLeancArgs := #\[\(.*\)\].*/\1/p' lakefile.lean | head -1)\`."
  echo "* OpenBLAS: $BLASINFO."
  echo "* Time budget: ${BUDGET} s (\`--budget\`, \`NUMLEAN_COLLECT_BUDGET\`), the cap on one call ${MAXCALL_MS} ms (the tuner $(( MAXCALL_MS / 4 )) ms); the collection took $(elapsed) s, the tables ${TMEAS} s; ${CUT} rows cut (\`summary.md\`, the last section)."
  [ -e "$TMP/tune-seconds" ] && echo "* The tuner took $(cat "$TMP/tune-seconds") s."
  echo "* Load average (1, 5, 15 min) at the start: $LOAD0; at the end: $LOAD1."
} > "$DIR/info.md"

python3 -I Benchmarks/Tuning/compare.py summary "$DIR" > "$DIR/summary.md"
echo "collect.sh: wrote $DIR (info.md, summary.md, $(basename "$TFILE"), tune-raw.txt, table-*.txt)" >&2
