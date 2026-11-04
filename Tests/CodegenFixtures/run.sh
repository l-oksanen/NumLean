#!/usr/bin/env bash
# Self-test of scripts/codegen_check.py on the hand-written fixture loops.c (not compiled, not part of
# `lake build`). Exits 0 only if: the good spec passes; the bad spec exits 1 and names `bad_loop` with
# the line of its `lean_alloc_ctor`, `bad_call` and `cold_alloc2`; a group matching nothing exits 1;
# a missing file and an invalid spec exit 2. Machine-code checks: `fused.c` is compiled with `leanc -c`
# into a temporary directory; `-mfma -ffp-contract=off` passes, `-mfma -ffp-contract=fast` fails
# check (c) naming `plain_mul_add`, no `-mfma` fails check (a) naming `uses_fma`; a missing object and
# a missing `objdump` exit 2.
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

exit $fail
