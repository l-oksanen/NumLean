#!/usr/bin/env bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Pinned, load-gated comparison of a Lean executable with a C baseline, kernel by kernel.
# Generalized from Benchmarks/fmaBenchmark.sh.
#
# usage: scripts/c_baseline.sh --bench NAME --lean 'CMD' (--c 'CMD' | --c-src FILE.c) --budget FILE
#                              [--rounds 8] [--cpu 11] [--out .lake/benchmarks/NAME.jsonl]
#
#   --bench NAME    label of the run, `[A-Za-z0-9_.-]+`
#   --lean 'CMD'    shell command of the Lean side; run with `bash -c`, pinned with `taskset -c CPU`
#   --c 'CMD'       shell command of the C side, run the same way (an already built baseline), or
#   --c-src FILE.c  a C source: compiled with `leanc -O3 -DNDEBUG -mfma -ffp-contract=off -o OUT
#                   FILE.c -lm` (plus `-I` of Benchmarks/CBaseline, for `c_baseline.h`) into a
#                   temporary directory outside the repository, removed on exit. `leanc` is Lean's
#                   own compiler and flags (it is not the system clang); it has no libc headers,
#                   hence c_baseline.h. Nothing is written into `.lake`.
#   --budget FILE   lines `kernel max_ratio reason...`; blank lines and `#` comments are allowed
#   --rounds R      number of rounds, even and at least 2 (default 8)
#   --cpu CPU       the pinned CPU; the gate looks at both threads of its core (default 11)
#   --out FILE      the JSON-lines record to append to (default .lake/benchmarks/NAME.jsonl); the
#                   directory is created
#
# Line format. Each side prints on stdout only lines of three whitespace-separated fields
# `kernel n ns_per_op` (`kernel` in `[A-Za-z0-9_.-]+`, `n` a positive integer, `ns_per_op` a decimal
# number); everything else must go to stderr. Any other stdout line, a non-zero exit status, or a
# different set of (kernel, n) between the sides or between the rounds is an error.
#
# Rounds. Round r first waits for the gate: both threads of the core of CPU at most GATE_BUSY percent
# busy (default 3) over 3 s of /proc/stat, and the 1-minute load average below GATE_LOAD (default 6),
# within GATE_TRIES tries (default 40, 10 s apart). GATE_TRIES=0 skips the gate: the round is
# ungated. A round whose gate never opens runs anyway and is ungated. Then both sides run pinned, the
# Lean side first on even rounds and the C side first on odd rounds.
#
# Result. Per (kernel, n): the median over the rounds of the per-round ratio lean/c, and the median ns
# of each side; the ratio is compared with `max_ratio` of the budget. A measured kernel without a
# budget, or a budget without a measurement, is an error. One JSON line is appended to `--out`:
#   time, bench, commit, dirty, gated, rounds, rounds_gated, cpu, load_max, c_flags, lean_cmd, c_cmd,
#   ok, kernels: [{kernel, n, lean_ns, c_ns, ratio, max_ratio, ok}]
# `gated` is true exactly when every round passed the gate. `c_flags` is empty for `--c`. `dirty` is
# true when the working tree differs from HEAD outside `.lake/` (the records themselves do not count).
#
# Exit code: 0 all kernels within budget; 1 a budget failed (the line is still appended, `ok` false);
# 2 bad usage or bad output (no line appended).
#
# NEVER run this from workflow checks, `lake build` or tests of a phase: parallel builds skew timings.
# Run it on an idle machine. A line with `gated: false` must be flagged as ungated wherever its numbers are quoted
# that quotes it, and the owner re-runs on an idle machine when the numbers must be relied on.
set -u

C_FLAGS="-O3 -DNDEBUG -mfma -ffp-contract=off"
here=$(cd "$(dirname "$0")" && pwd)
bench="" lean="" cmd_c="" csrc="" budget="" rounds=8 cpu=11 out=""
tmp=""
trap '[ -n "$tmp" ] && rm -rf "$tmp"' EXIT

die() { echo "c_baseline: $*" >&2; exit 2; }
usage() { sed -n '4,/^set -u/{/^set -u/d;s/^# \{0,1\}//;p}' "$0" >&2; exit 2; }

while [ $# -gt 0 ]; do
  case $1 in
    -h|--help) usage ;;
    --bench|--lean|--c|--c-src|--budget|--rounds|--cpu|--out)
      [ $# -ge 2 ] || die "$1 needs a value"
      case $1 in
        --bench) bench=$2 ;; --lean) lean=$2 ;; --c) cmd_c=$2 ;; --c-src) csrc=$2 ;;
        --budget) budget=$2 ;; --rounds) rounds=$2 ;; --cpu) cpu=$2 ;; --out) out=$2 ;;
      esac
      shift 2 ;;
    *) die "unknown argument $1 (see --help)" ;;
  esac
done

[[ $bench =~ ^[A-Za-z0-9_.-]+$ ]] || die "--bench NAME is required, [A-Za-z0-9_.-]+"
[ -n "$lean" ] || die "--lean is required"
{ [ -n "$cmd_c" ] || [ -n "$csrc" ]; } || die "one of --c and --c-src is required"
{ [ -z "$cmd_c" ] || [ -z "$csrc" ]; } || die "--c and --c-src are exclusive"
[ -n "$budget" ] || die "--budget is required"
[ -f "$budget" ] || die "budget file $budget not found"
[[ $rounds =~ ^[0-9]+$ ]] || die "--rounds must be a number"
[[ $cpu =~ ^[0-9]+$ ]] || die "--cpu must be a number"
[ "$rounds" -ge 2 ] && [ $((rounds % 2)) -eq 0 ] || die "--rounds must be even and at least 2 (the sides alternate)"
[ -n "$out" ] || out=.lake/benchmarks/$bench.jsonl
gate_busy=${GATE_BUSY:-3}; gate_load=${GATE_LOAD:-6}; gate_tries=${GATE_TRIES:-40}
[[ $gate_busy =~ ^[0-9]+$ && $gate_tries =~ ^[0-9]+$ ]] || die "GATE_BUSY and GATE_TRIES must be integers"
[[ $gate_load =~ ^[0-9]+(\.[0-9]+)?$ ]] || die "GATE_LOAD must be a number"
siblings=/sys/devices/system/cpu/cpu$cpu/topology/thread_siblings_list
[ -r "$siblings" ] || die "cpu $cpu not found ($siblings)"
command -v taskset >/dev/null || die "taskset not found"
core=$(cat "$siblings")   # e.g. 10-11 or 10,11
cpus=$(echo "$core" | tr ',' '\n' | awk -F- 'NF==2{for(i=$1;i<=$2;i++)print i;next}{print}')

tmp=$(mktemp -d)

# Budget: `kernel<TAB>max_ratio<TAB>reason`.
awk '
  /^[ \t]*(#|$)/ { next }
  { if ($1 !~ /^[A-Za-z0-9_.-]+$/) bad("bad kernel name `" $1 "`")
    else if (seen[$1]++) bad("kernel " $1 " twice")
    else if ($2 !~ /^[0-9]+(\.[0-9]+)?$/ || $2 + 0 <= 0) bad("kernel " $1 ": max_ratio must be a positive number")
    else if (NF < 3) bad("kernel " $1 ": the reason is missing")
    else { r = $3; for (i = 4; i <= NF; i++) r = r " " $i; print $1 "\t" $2 "\t" r } }
  function bad(m) { print FILENAME ":" NR ": " m > "/dev/stderr"; failed = 1 }
  END { exit failed }' "$budget" > "$tmp/budget.tsv" || die "invalid budget file $budget"
[ -s "$tmp/budget.tsv" ] || die "budget file $budget has no entries"

if [ -n "$csrc" ]; then
  [ -f "$csrc" ] || die "C source $csrc not found"
  command -v leanc >/dev/null || die "leanc not found (it comes with the Lean toolchain)"
  # shellcheck disable=SC2086
  leanc $C_FLAGS -I "$here/../Benchmarks/CBaseline" -o "$tmp/c_exe" "$csrc" -lm \
    || die "compiling $csrc failed"
  run_c="$tmp/c_exe"
  c_flags=$C_FLAGS
  c_cmd_text="leanc $C_FLAGS -o OUT $csrc -lm"
else
  run_c=$cmd_c
  c_flags=""
  c_cmd_text=$cmd_c
fi

# Percent busy of every cpu of the core over 3 s, as `cpuN=P%` words; fails if one exceeds the limit.
busy_state() {
  local c ok=0 line
  declare -A before
  for c in $cpus; do before[$c]=$(grep "^cpu$c " /proc/stat); done
  sleep 3
  for c in $cpus; do
    local a=(${before[$c]}) b=($(grep "^cpu$c " /proc/stat)) ta=0 tb=0 i
    for i in "${a[@]:1}"; do ta=$((ta+i)); done
    for i in "${b[@]:1}"; do tb=$((tb+i)); done
    local d=$((tb-ta)) idle=$(( (b[4]+b[5]) - (a[4]+a[5]) ))
    local pct=$(( 100 * (d - idle) / (d > 0 ? d : 1) ))
    state="$state cpu$c=${pct}%"
    [ "$pct" -gt "$gate_busy" ] && ok=1
  done
  return $ok
}

load_max=0
note_load() {  # keep the maximum 1-minute load seen at a gate
  awk -v a="$load" -v b="$load_max" 'BEGIN{exit !(a > b)}' && load_max=$load
}

# Run one side of round $r; stdout validated into $tmp/all.tsv rows `side round kernel n ns`.
run_side() {
  local side=$1 command=$2 file="$tmp/$1.$r"
  taskset -c "$cpu" bash -c "$command" > "$file" || die "$side side failed (exit status $?)"
  awk -v side="$side" -v r="$r" '
    NF != 3 || $1 !~ /^[A-Za-z0-9_.-]+$/ || $2 !~ /^[1-9][0-9]*$/ ||
        $3 !~ /^([0-9]+(\.[0-9]*)?|\.[0-9]+)([eE][-+]?[0-9]+)?$/ {
      print side " side, round " r ", stdout line " NR ": not `kernel n ns_per_op`: " $0 > "/dev/stderr"
      failed = 1; next }
    { k = $1 " " $2
      if (k in seen) { print side " side, round " r ": (kernel, n) = (" $1 ", " $2 ") twice" > "/dev/stderr"; failed = 1 }
      seen[k] = 1; n++
      print side "\t" r "\t" $1 "\t" $2 "\t" $3 >> all }
    END { if (n == 0) { print side " side, round " r ": no measurement line on stdout" > "/dev/stderr"; failed = 1 }
          exit failed }' all="$tmp/all.tsv" "$file" || die "bad output of the $side side (round $r)"
  awk '{print $1, $2}' "$file" | sort > "$tmp/keys.$side.$r"
  if [ -e "$tmp/keys.ref" ]; then
    cmp -s "$tmp/keys.ref" "$tmp/keys.$side.$r" \
      || die "the set of (kernel, n) of the $side side in round $r differs from the first run"
  else
    cp "$tmp/keys.$side.$r" "$tmp/keys.ref"
  fi
}

rounds_gated=0
for ((r=0; r<rounds; r++)); do
  load=$(cut -d' ' -f1 /proc/loadavg); note_load
  state=""; gated=0
  if [ "$gate_tries" -gt 0 ]; then
    tries=0
    while :; do
      state=""
      load=$(cut -d' ' -f1 /proc/loadavg); note_load
      ok=1
      busy_state || ok=0
      awk -v l="$load" -v m="$gate_load" 'BEGIN{exit !(l < m)}' || ok=0
      if [ $ok = 1 ]; then gated=1; break; fi
      tries=$((tries+1))
      [ "$tries" -ge "$gate_tries" ] && break
      sleep 10
    done
  fi
  [ $gated = 1 ] && rounds_gated=$((rounds_gated+1))
  echo "round $r order $((r%2)) gate: load=$load$state $([ $gated = 1 ] && echo gated || echo UNGATED)" >&2
  if [ $((r%2)) -eq 0 ]; then
    run_side lean "$lean"; run_side c "$run_c"
  else
    run_side c "$run_c"; run_side lean "$lean"
  fi
done

# Medians per (kernel, n) and the comparison with the budget: rows `kernel n lean c ratio max ok reason`.
awk -F'\t' -v rounds="$rounds" '
  function median(v, m,   i, j, t) {
    for (i = 2; i <= m; i++) { t = v[i]; for (j = i - 1; j >= 1 && v[j] > t; j--) v[j+1] = v[j]; v[j+1] = t }
    return (m % 2) ? v[(m+1)/2] : (v[m/2] + v[m/2+1]) / 2 }
  FILENAME == bfile { max[$1] = $2; why[$1] = $3; next }
  { key = $3 SUBSEP $4
    if (!(key in known)) { known[key] = 1; order[++nk] = key; kern[key] = $3; nn[key] = $4 }
    val[$1, $2, key] = $5 }
  END {
    for (k in max) used[k] = 0
    for (i = 1; i <= nk; i++) {
      key = order[i]; k = kern[key]
      if (!(k in max)) { print "kernel " k " is measured but has no budget" > "/dev/stderr"; failed = 1; continue }
      used[k] = 1
      for (r = 0; r < rounds; r++) {
        l = val["lean", r, key]; c = val["c", r, key]
        if (c + 0 <= 0) { print "kernel " k ": the C side measured " c " ns in round " r > "/dev/stderr"; failed = 1; continue }
        L[r+1] = l + 0; C[r+1] = c + 0; R[r+1] = l / c }
      ml = median(L, rounds); mc = median(C, rounds); mr = median(R, rounds)
      printf "%s\t%s\t%.8g\t%.8g\t%.8g\t%s\t%d\t%s\n", k, nn[key], ml, mc, mr, max[k], (mr <= max[k] + 0), why[k]
    }
    for (k in used) if (!used[k]) { print "budget kernel " k " has no measurement" > "/dev/stderr"; failed = 1 }
    exit failed }' bfile="$tmp/budget.tsv" "$tmp/budget.tsv" "$tmp/all.tsv" > "$tmp/result.tsv" \
  || die "the budget and the measurements do not match"

esc() {  # JSON string body
  printf '%s' "$1" | awk 'BEGIN{ORS=""} {gsub(/\\/,"\\\\"); gsub(/"/,"\\\""); gsub(/\t/,"\\t");
    if (NR > 1) printf "\\n"; print}'
}
kernels=$(awk -F'\t' '{ printf "%s{\"kernel\":\"%s\",\"n\":%s,\"lean_ns\":%s,\"c_ns\":%s,\"ratio\":%s,\"max_ratio\":%s,\"ok\":%s}",
  (NR > 1 ? "," : ""), $1, $2, $3, $4, $5, $6, ($7 ? "true" : "false") }' "$tmp/result.tsv")
all_ok=true; awk -F'\t' '$7 == 0 { exit 1 }' "$tmp/result.tsv" || all_ok=false
commit=$(git rev-parse HEAD 2>/dev/null || echo unknown)
# dirty: the tree differs from HEAD outside .lake/ (records appended by earlier runs do not count).
dirty=false; [ -n "$(git status --porcelain -- ':(top)' ':(top,exclude).lake' 2>/dev/null)" ] && dirty=true
gated_json=false; [ "$rounds_gated" -eq "$rounds" ] && gated_json=true
line=$(printf '{"time":"%s","bench":"%s","commit":"%s","dirty":%s,"gated":%s,"rounds":%d,"rounds_gated":%d,"cpu":%d,"load_max":%s,"c_flags":"%s","lean_cmd":"%s","c_cmd":"%s","ok":%s,"kernels":[%s]}' \
  "$(date -u +%Y-%m-%dT%H:%M:%SZ)" "$bench" "$commit" "$dirty" "$gated_json" "$rounds" "$rounds_gated" "$cpu" \
  "$load_max" "$(esc "$c_flags")" "$(esc "$lean")" "$(esc "$c_cmd_text")" "$all_ok" "$kernels")

# Report.
echo "bench $bench: $rounds rounds ($rounds_gated gated), cpu $cpu, median ratio lean/c per kernel"
awk -F'\t' '{ printf "  %-28s n=%-10s lean %12s ns  c %12s ns  ratio %8.3f  max %s  %s%s\n", $1, $2, $3, $4, $5, $6,
  ($7 ? "ok" : "OVER BUDGET"), ($7 ? "" : " (" $8 ")") }' "$tmp/result.tsv"
[ "$gated_json" = true ] || echo "c_baseline: UNGATED line (gated: false): flag it as ungated wherever its numbers are quoted" >&2

mkdir -p "$(dirname "$out")" || die "cannot create the directory of $out"
printf '%s\n' "$line" >> "$out" || die "cannot append to $out"
echo "appended to $out"
[ "$all_ok" = true ] && exit 0
exit 1
