#!/usr/bin/env bash
# Self-test of scripts/codegen_check.py on the hand-written fixture loops.c (not compiled, not part of
# `lake build`). Exits 0 only if: the good spec passes; the bad spec exits 1 and names `bad_loop` with
# the line of its `lean_alloc_ctor`, `bad_call` and `cold_alloc2`; a group matching nothing exits 1;
# a missing file and an invalid spec exit 2.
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
{"c": "$fix/loops.c", "groups": [{"name": "stale", "functions": ["^no_such_function$"]}]}
EOF2
out=$("${check[@]}" --spec "$tmp/stale.spec.json" 2>&1); expect "group matching nothing fails" 1 $?
contains "stale group is named" "$out" '\[stale\]: no function matches'

"${check[@]}" --spec "$tmp/absent.spec.json" >/dev/null 2>&1; expect "missing spec" 2 $?
"${check[@]}" --spec $fix/good.spec.json --c "$tmp/absent.c" >/dev/null 2>&1; expect "missing C file" 2 $?
echo '{"groups": [{"name": "x", "functions": ["("]}], "c": "x.c"}' >"$tmp/badregex.json"
"${check[@]}" --spec "$tmp/badregex.json" >/dev/null 2>&1; expect "invalid regex" 2 $?
echo '{"groups": [], "c": "x.c", "typo": 1}' >"$tmp/typo.json"
"${check[@]}" --spec "$tmp/typo.json" >/dev/null 2>&1; expect "invalid spec" 2 $?
"${check[@]}" >/dev/null 2>&1; expect "no arguments" 2 $?

exit $fail
