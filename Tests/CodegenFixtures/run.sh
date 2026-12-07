#!/usr/bin/env bash
# Copyright (c) 2026 NumLean contributors. All rights reserved.
# Released under Apache 2.0 license as described in the file LICENSE.
# Self-test of scripts/codegen_check.py on the hand-written fixture loops.c (not compiled, not part of
# `lake build`). Exits 0 only if: the good spec passes; the bad spec exits 1 and names `bad_loop` with
# the line of its `lean_alloc_ctor`, `bad_call` and `cold_alloc2`; a group matching nothing exits 1;
# a missing file and an invalid spec exit 2. Machine-code checks: `fused.c` is compiled with `leanc -c`
# into a temporary directory; `-mfma -ffp-contract=off` passes, `-mfma -ffp-contract=fast` fails
# check (c) naming `plain_mul_add`, no `-mfma` fails check (a) naming `uses_fma`; a missing object and
# a missing `objdump` exit 2. Harness (`scripts/c_baseline.sh`) with the fake sides fake_lean.sh and
# fake_c.c (ratios 2.0 and 1.5), `--rounds 2 --cpu 0`, `--out` in the temporary directory: within
# budget exits 0 and appends a valid JSON line; `GATE_TRIES=0` gives `gated: false`; an always-open gate
# (`GATE_BUSY=101 GATE_LOAD=100000 GATE_TRIES=1`) gives `gated: true`; over budget exits 1 and still
# appends; a malformed line, a changed set of kernels, a missing or incomplete budget and odd rounds
# exit 2 and append nothing. Nothing under `.lake/benchmarks` is written. `dirty` flag: in a throwaway git repo
# under the temporary directory (default `--out`, so the record lands in its untracked .lake/benchmarks/), two
# runs both report `dirty: false` (a record appended by an earlier run does not count), and after another
# untracked file is created the third run reports `dirty: true`.
set -u
cd "$(dirname "$0")/../.." || exit 2
check=(python3 -I scripts/codegen_check.py)
fix=Tests/CodegenFixtures
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
fail=0
expect() { # description, expected exit code, actual
  if [ "$3" -ne "$2" ]; then echo "FAIL: $1: exit $3, expected $2"; fail=1; else echo "ok: $1"; fi
}
contains() { # description, text, pattern
  if grep -Eq -- "$3" <<<"$2"; then echo "ok: $1"; else echo "FAIL: $1: no match for $3 in:"; echo "$2"; fail=1; fi
}

out=$("${check[@]}" --spec $fix/good.spec.json 2>&1); expect "good spec passes" 0 $?
contains "wrapper is reported, not failed" "$out" 'lp_Fixture_wrapper \[clean loop\]: wrapper, no loop'
contains "cold allocation is counted" "$out" 'lp_Fixture_cold_alloc \[one cold allocation\].*cold lean_alloc_ctor x1'

out=$("${check[@]}" --spec $fix/bad.spec.json 2>&1); expect "bad spec fails" 1 $?
line=$(awk '/^LEAN_EXPORT .*lp_Fixture_bad_loop\(/{f=1} f&&/lean_alloc_ctor/{print NR; exit}' $fix/loops.c)
contains "bad_loop and its line are named" "$out" "$fix/loops.c:$line: lp_Fixture_bad_loop \[allocating loop\]: .*lean_alloc_ctor"
contains "bad_call is named" "$out" 'lp_Fixture_bad_call \[forbidden call\]: forbidden call `lean_apply_1`'
contains "second cold allocation is named" "$out" 'lp_Fixture_cold_alloc2 \[two cold allocations\]: .*more than 1'
n=$(grep -c "cold_alloc2 \[two cold allocations\]: forbidden" <<<"$out")
[ "$n" -eq 1 ] && echo "ok: exactly one over-limit allocation" || { echo "FAIL: $n over-limit reports"; fail=1; }

cat > "$tmp/stale.spec.json" <<EOF2
{"c": "$fix/loops.c", "machine": false, "groups": [{"name": "stale", "functions": ["^no_such_function$"]}]}
EOF2
out=$("${check[@]}" --spec "$tmp/stale.spec.json" 2>&1); expect "group matching nothing fails" 1 $?
contains "stale group is named" "$out" '\[stale\]: no function matches'

"${check[@]}" --spec "$tmp/absent.spec.json" >/dev/null 2>&1; expect "missing spec" 2 $?
"${check[@]}" --spec $fix/good.spec.json --c "$tmp/absent.c" >/dev/null 2>&1; expect "missing C file" 2 $?
echo '{"groups": [{"name": "x", "functions": ["("]}], "c": "x.c", "machine": false}' >"$tmp/badregex.json"
"${check[@]}" --spec "$tmp/badregex.json" >/dev/null 2>&1; expect "invalid regex" 2 $?
echo '{"groups": [], "c": "x.c", "typo": 1}' >"$tmp/typo.json"
"${check[@]}" --spec "$tmp/typo.json" >/dev/null 2>&1; expect "invalid spec" 2 $?
"${check[@]}" >/dev/null 2>&1; expect "no arguments" 2 $?

# Machine-code checks on a compiled object (the object is written outside the repository).
leanc=$(command -v leanc || true)
[ -n "$leanc" ] || leanc="$(lean --print-prefix 2>/dev/null)/bin/leanc"
if [ ! -x "$leanc" ]; then
  echo "FAIL: leanc not found"; fail=1
else
  compile() { "$leanc" -c -O3 -DNDEBUG "${@:2}" -o "$1" $fix/fused.c; }
  compile "$tmp/ok.o" -mfma -ffp-contract=off || { echo "FAIL: leanc"; fail=1; }
  out=$("${check[@]}" --spec $fix/fused.spec.json --object "$tmp/ok.o" 2>&1); expect "fused: -mfma -ffp-contract=off passes" 0 $?
  contains "fused: summary line of uses_fma" "$out" 'uses_fma \[fused\]: .*C fma 1 \| fused 1'

  compile "$tmp/fast.o" -mfma -ffp-contract=fast || { echo "FAIL: leanc"; fail=1; }
  out=$("${check[@]}" --spec $fix/fused.spec.json --object "$tmp/fast.o" 2>&1); expect "fused: -ffp-contract=fast fails" 1 $?
  contains "fused: (c) names plain_mul_add" "$out" 'plain_mul_add \[fused\]: \(c\) fused instruction.*vf'

  compile "$tmp/nofma.o" -ffp-contract=off || { echo "FAIL: leanc"; fail=1; }
  out=$("${check[@]}" --spec $fix/fused.spec.json --object "$tmp/nofma.o" 2>&1); expect "fused: no -mfma fails" 1 $?
  contains "fused: (a) names uses_fma" "$out" 'uses_fma \[nofma.o\]: \(a\) calls `fma`/`fmaf`.*fma'

  "${check[@]}" --spec $fix/fused.spec.json --object "$tmp/absent.o" >/dev/null 2>&1; expect "missing object" 2 $?
  PATH=/nonexistent "$(command -v python3)" -I scripts/codegen_check.py --spec $fix/fused.spec.json \
    --object "$tmp/ok.o" >/dev/null 2>&1; expect "missing objdump" 2 $?
fi

# The harness, with fake sides.
touch "$tmp/stamp"
base=(scripts/c_baseline.sh --bench fake --lean "bash $fix/fake_lean.sh" --c-src $fix/fake_c.c
      --budget $fix/fake.budget --rounds 2 --cpu 0)
jfield() { python3 -I -c 'import json,sys; print(json.loads(open(sys.argv[1]).read().splitlines()[-1])[sys.argv[2]])' "$1" "$2"; }

out="$tmp/h1.jsonl"
GATE_TRIES=0 "${base[@]}" --out "$out" >"$tmp/h1.log" 2>&1; expect "harness: within budget" 0 $?
python3 -I -m json.tool "$out" >/dev/null 2>&1; expect "harness: the line is valid JSON" 0 $?
[ "$(jfield "$out" gated)" = False ] && echo "ok: GATE_TRIES=0 is gated: false" || { echo "FAIL: GATE_TRIES=0 gated"; fail=1; }
[ "$(jfield "$out" ok)" = True ] && echo "ok: ok: true" || { echo "FAIL: ok"; fail=1; }
contains "harness: ratio of axpy" "$(cat "$tmp/h1.log")" 'axpy .*ratio +2\.000'
contains "harness: ratio of dot" "$(cat "$tmp/h1.log")" 'dot .*ratio +1\.500'
GATE_TRIES=0 "${base[@]}" --out "$out" >/dev/null 2>&1
[ "$(wc -l <"$out")" -eq 2 ] && echo "ok: second run appends a second line" || { echo "FAIL: append"; fail=1; }

out="$tmp/h2/sub/gated.jsonl"
GATE_BUSY=101 GATE_LOAD=100000 GATE_TRIES=1 "${base[@]}" --out "$out" >/dev/null 2>&1; expect "harness: open gate" 0 $?
[ "$(jfield "$out" gated)" = True ] && [ "$(jfield "$out" rounds_gated)" = 2 ] \
  && echo "ok: open gate gives gated: true" || { echo "FAIL: gated true"; fail=1; }

out="$tmp/h3.jsonl"
printf 'axpy 1.5 too tight\ndot 2.0 fine\n' >"$tmp/tight.budget"
GATE_TRIES=0 "${base[@]}" --budget "$tmp/tight.budget" --out "$out" >"$tmp/h3.log" 2>&1; expect "harness: over budget" 1 $?
[ "$(wc -l <"$out")" -eq 1 ] && [ "$(jfield "$out" ok)" = False ] \
  && echo "ok: over budget still appends, ok: false" || { echo "FAIL: over budget line"; fail=1; }
contains "harness: names the kernel over budget" "$(cat "$tmp/h3.log")" 'axpy .*OVER BUDGET \(too tight\)'

bad() { # description, then the arguments after the common ones (the output file must stay absent)
  local d=$1; shift; rm -f "$tmp/bad.jsonl"
  GATE_TRIES=0 "$@" --out "$tmp/bad.jsonl" >/dev/null 2>&1; expect "harness: $d" 2 $?
  [ ! -e "$tmp/bad.jsonl" ] && echo "ok: harness: $d appends nothing" || { echo "FAIL: $d appended"; fail=1; }
}
bad "malformed stdout line" env FAKE_MODE=bad "${base[@]}"
bad "different set of kernels" env FAKE_MODE=keys "${base[@]}"
bad "missing budget file" "${base[@]}" --budget "$tmp/absent.budget"
printf 'axpy 3.0 only one\n' >"$tmp/short.budget"
bad "kernel without budget" "${base[@]}" --budget "$tmp/short.budget"
printf 'axpy 3.0 a\ndot 3.0 b\nextra 3.0 c\n' >"$tmp/extra.budget"
bad "budget without measurement" "${base[@]}" --budget "$tmp/extra.budget"
bad "odd rounds" "${base[@]}" --rounds 3

# `dirty` ignores .lake/ (the records of earlier runs) but not other changes. A throwaway repo,
# default --out; --c (not --c-src) because the temporary repo has no lean-toolchain for leanc.
abs=$(pwd)
repo="$tmp/dirtyrepo"; mkdir -p "$repo"
git -C "$repo" init -q
git -C "$repo" -c user.name=t -c user.email=t@example.invalid -c commit.gpgsign=false commit -q --allow-empty -m init
dirty_run() { (cd "$repo" && GATE_TRIES=0 "$abs/scripts/c_baseline.sh" --bench fake --lean "bash $abs/$fix/fake_lean.sh" \
  --c "bash $abs/$fix/fake_lean.sh" --budget "$abs/$fix/fake.budget" --rounds 2 --cpu 0 >/dev/null 2>&1); }
dirty_run; expect "dirty repo: first run" 0 $?
dirty_run; expect "dirty repo: second run" 0 $?
rec="$repo/.lake/benchmarks/fake.jsonl"
[ "$(wc -l <"$rec")" -eq 2 ] && echo "ok: dirty repo: two records" || { echo "FAIL: dirty repo: records"; fail=1; }
[ "$(python3 -I -c 'import json,sys; print([json.loads(l)["dirty"] for l in open(sys.argv[1])])' "$rec")" = "[False, False]" ] \
  && echo "ok: untracked records do not make the tree dirty" || { echo "FAIL: dirty flag with only .lake/benchmarks untracked"; fail=1; }
touch "$repo/other.txt"
dirty_run; expect "dirty repo: third run" 0 $?
[ "$(jfield "$rec" dirty)" = True ] && echo "ok: another untracked file makes the tree dirty" || { echo "FAIL: dirty flag with another file"; fail=1; }

[ -z "$(find .lake/benchmarks -newer "$tmp/stamp" 2>/dev/null)" ] && echo "ok: nothing written under .lake/benchmarks" \
  || { echo "FAIL: .lake/benchmarks was written"; fail=1; }

exit $fail
