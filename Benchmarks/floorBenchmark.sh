#!/bin/bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Pinned, gated runs of `floorBenchmark`.
# usage: Benchmarks/floorBenchmark.sh OUTDIR [ROUNDS=8] [N=10000000] [RUNS=16] [CPU=11] [ROWS=all]
# (ROWS=cand runs only the candidate bit-manipulation rows.)
# Each round waits (up to GATE_TRIES tries of about 16 s; default 40, about 10 min) until both
# threads of the core of CPU are idle (/proc/stat over 3 s) and the 1-minute load average is
# below 6, then runs the executable pinned to CPU. The two sides
# of every pair alternate run by run; the side that starts the first run alternates with the round
# (`order` = round mod 2), so use an even number of rounds.
set -u
out=${1:?output directory}; rounds=${2:-8}; n=${3:-10000000}; runs=${4:-16}; cpu=${5:-11}; rows=${6:-all}
exe=.lake/build/bin/floorBenchmark
core=$(cat /sys/devices/system/cpu/cpu$cpu/topology/thread_siblings_list)   # e.g. 10-11 or 10,11
cpus=$(echo "$core" | tr ',' '\n' | awk -F- 'NF==2{for(i=$1;i<=$2;i++)print i;next}{print}')
mkdir -p "$out"
busy() {  # percent busy of the given cpu over 3 s
  local c=$1
  local a=($(grep "^cpu$c " /proc/stat)); sleep 3; local b=($(grep "^cpu$c " /proc/stat))
  local ta=0 tb=0
  for i in "${a[@]:1}"; do ta=$((ta+i)); done; for i in "${b[@]:1}"; do tb=$((tb+i)); done
  local ia=$((a[4]+a[5])) ib=$((b[4]+b[5]))
  echo $(( 100 * ( (tb-ta) - (ib-ia) ) / ( (tb-ta) > 0 ? (tb-ta) : 1 ) ))
}
for ((r=0; r<rounds; r++)); do
  tries=0
  while :; do
    load=$(cut -d' ' -f1 /proc/loadavg); ok=1
    state=""
    for c in $cpus; do b=$(busy $c); state="$state cpu$c=${b}%"; [ "$b" -gt 3 ] && ok=0; done
    awk "BEGIN{exit !($load < 6)}" || ok=0
    [ $ok = 1 ] && break
    tries=$((tries+1)); [ $tries -ge ${GATE_TRIES:-40} ] && { state="$state UNGATED"; break; }
    sleep 10
  done
  echo "round $r order $((r%2)) gate: load=$load$state" | tee "$out/round$r.state"
  /usr/bin/time -f "wall %e user %U sys %S" -o "$out/round$r.time" \
    env LD_LIBRARY_PATH=.lake/build/lib taskset -c $cpu $exe $n $runs $((r%2)) $rows > "$out/round$r.txt"
  echo "load after: $(cut -d' ' -f1-3 /proc/loadavg)  $(cat $out/round$r.time)" | tee -a "$out/round$r.state"
done
