#!/bin/sh
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# The performance table of the host tensor algebra: builds the Lean program (`TableBench.lean`) and the OpenBLAS
# program (`TableOpenBLAS.c`), runs both pinned to one core, and writes the markdown tables into the generated
# section of `docs/performance/host.md` (`table.py`).
#
# Usage: Benchmarks/Kernel/Host/table.sh [--fresh] [--no-run] [REPS] [op=...] [prec=...] [layout=...] [impl=...] [maxn=N] [minn=N] [sizes=N,...]
#   REPS      the measurements per row, the best is kept (default 5)
#   op=...    comma-separated operations: sum dot axpy axpySelf scal mul gemv gemvNew ger gemm gemmNew
#   prec=...  f32, f64
#   layout=.. contig, strided, colmajor, batch, batchcol, batchj1, batchj4, batchi4 (the batch layouts: a batch of 8, gemm and gemmNew)
#   impl=...  generic, compiled, auto, openblas
#   maxn=N, minn=N   bounds on n
#   sizes=N,...      the sizes n of the matrices, in the place of the list of the layout
#   --fresh   forget the lines of earlier runs (without it a run adds to them, and the last line of a measurement
#             wins: the table can be made or redone in pieces)
#   --no-run  only write the tables again from the lines
# Environment: CORE (the core the programs are pinned to, default 3), NOTE (the note, default
# docs/performance/host.md; it must have the two marker lines of table.py).
#
# The lines are kept in .lake/build/host-tests/table-raw.txt, what the programs print on stderr (checksums, the
# configuration of OpenBLAS) in table-log.txt. A full run takes about 7 minutes.
set -e
cd "$(dirname "$0")/../../.."
OUT=".lake/build/host-tests"
RAW="$OUT/table-raw.txt"
LOG="$OUT/table-log.txt"
INFO="$OUT/table-info.md"
NOTE="${NOTE:-docs/performance/host.md}"
CORE="${CORE:-3}"
FRESH=0
RUN=1
REPS=5
ARGS=""
for a in "$@"; do
  case "$a" in
    --fresh) FRESH=1 ;;
    --no-run) RUN=0 ;;
    *=*) ARGS="$ARGS $a" ;;
    *) REPS="$a"; ARGS="$ARGS $a" ;;
  esac
done
mkdir -p "$OUT"
if [ "$RUN" = 1 ]; then
  lake build hostTableBench >&2
  BLAS="$(pkg-config --cflags --libs openblas 2>/dev/null || echo -lopenblas)"
  # shellcheck disable=SC2086
  cc -O2 Benchmarks/Kernel/Host/TableOpenBLAS.c $BLAS -o "$OUT/tableOpenBLAS"
  if [ "$FRESH" = 1 ]; then : > "$RAW"; fi
  : > "$LOG"
  LOAD0="$(cut -d' ' -f1-3 /proc/loadavg)"
  # shellcheck disable=SC2086
  taskset -c "$CORE" .lake/build/bin/hostTableBench $ARGS >> "$RAW" 2>> "$LOG"
  # shellcheck disable=SC2086
  OPENBLAS_NUM_THREADS=1 taskset -c "$CORE" "$OUT/tableOpenBLAS" $ARGS >> "$RAW" 2>> "$LOG"
  LOAD1="$(cut -d' ' -f1-3 /proc/loadavg)"
  {
    echo "The last run: \`Benchmarks/Kernel/Host/table.sh$( [ "$FRESH" = 1 ] && echo ' --fresh' )$ARGS\`, $(date -u '+%Y-%m-%d %H:%M UTC'), commit \`$(git rev-parse --short HEAD)\`."
    echo
    echo "* CPU: $(sed -n 's/^model name[^:]*: //p' /proc/cpuinfo | head -1), pinned to the core $CORE (\`taskset -c $CORE\`), one thread; $(uname -sr)."
    echo "* Best of $REPS measurements per row."
    echo "* Lean: $(lake env lean --version | sed 's/^Lean (version \([^,]*\),.*/Lean \1/'); the C that Lean generates is compiled by \`leanc\` ($(lake env leanc --version 2>/dev/null | head -1 | sed 's/ (.*//')) with Lake's release flags (\`-O3 -DNDEBUG\`) and the \`moreLeancArgs\` of the lakefile: \`$(sed -n 's/.*moreLeancArgs := #\[\(.*\)\].*/\1/p' lakefile.lean | head -1)\`. No \`-march=native\`, no \`-ffast-math\`."
    echo "* OpenBLAS: $(sed -n 's/^# \(OpenBLAS.*\)$/\1/p' "$LOG" | head -1); the C program by \`$(cc --version | head -1)\` with \`-O2\`."
    echo "* Load average (1, 5, 15 min) of the machine at the start: $LOAD0; at the end: $LOAD1. The machine has $(nproc) hardware threads; a load well above 1 means that other work (builds of other agents) ran at the same time."
  } > "$INFO"
fi
[ -e "$INFO" ] || : > "$INFO"
python3 -I Benchmarks/Kernel/Host/table.py "$RAW" "$INFO" "$NOTE"
echo "table.sh: wrote the tables of $NOTE from $RAW" >&2
