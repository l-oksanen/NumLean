#!/usr/bin/env python3
"""Check the machine code of the specialised loops of `fmaBenchmark` and `doubleDoubleBenchmark`
(review of PR #9, round 1; plan note ai/notes/exactness_toolkit_plan.md).

usage: python3 -I Benchmarks/fmaCodeCheck.py [BENCH ...]      (default: FmaBenchmark DoubleDoubleBenchmark)

Build the benchmarks first (`lake build fmaBenchmark doubleDoubleBenchmark`). For each benchmark `B`
the script reads `.lake/build/ir/Benchmarks/B.c` and the object Lake built from it (`B.c.o.export` or
`B.c.o.noexport`), and disassembles the object with `objdump -d -r --no-show-raw-insn`.

For every specialised loop function (name contains `Benchmarks_B_` and `runAll_spec__`, not `_boxed`;
this includes the private `forIn` loops that `map*`/`chain*` specialise to, which carry the loop body)
it prints the number of `fma(` / `fmaf(` calls in its C body, the number of fused instructions (`vfmadd`, `vfmsub`, `vfnmadd`) and the
number of `call`s (or tail `jmp`s) to `fma`/`fmaf` in its machine code. It fails (exit code 1) if

  (a) any function of the object calls `fma` or `fmaf` (`-mfma` is missing: libm is called);
  (b) a loop whose C calls `fma` has no `vfmadd*`;
  (c) a loop whose C has no `fma` call contains a fused instruction (`-ffp-contract=off` is missing:
      clang fused an `a * b + c` of Lean code, which changes the rounding the proofs assume).

A function without a symbol in the object (inlined by clang) is reported as `(inlined)`: not a failure.
The check of the C bodies for allocations and boxing is `scripts/codegen_check.py` with
`Benchmarks/CBaseline/double_double.spec.json`.
"""
import os
import re
import subprocess
import sys

FMA_CALL_C = re.compile(r"\bfmaf?\(")
FUSED = re.compile(r"\bvf(?:n?madd|n?msub)\w*")
SYMBOL = re.compile(r"^[0-9a-f]+ <(.+)>:$")


def c_functions(src):
    """Name -> body of every function defined in the generated C."""
    out = {}
    for part in re.split(r"\n(?=LEAN_EXPORT |static )", src):
        first = part.split("\n")[0]
        m = re.match(r"(?:LEAN_EXPORT|static) [^\n]*?(\w+)\(", first)
        if m and "{" in first:
            out[m.group(1)] = part
    return out


def disassemble(obj):
    """Symbol -> instruction lines (relocation lines included) of the object."""
    text = subprocess.run(["objdump", "-d", "-r", "--no-show-raw-insn", obj], check=True,
                          capture_output=True, text=True).stdout
    out, cur = {}, None
    for line in text.splitlines():
        m = SYMBOL.match(line)
        if m:
            cur = out.setdefault(m.group(1), [])
        elif cur is not None and line.strip():
            cur.append(line)
    return out


def fma_calls(lines):
    """Calls (and tail calls, `jmp`) to `fma`/`fmaf`: a branch line whose target names the symbol, or
    the relocation line after a branch (`objdump -r` of a relocatable object)."""
    branch = re.compile(r"\b(call|jmp)\w*\b")
    n = 0
    for i, line in enumerate(lines):
        if branch.search(line) and re.search(r"<fmaf?(@plt)?([-+]0x[0-9a-f]+)?>", line):
            n += 1
        elif re.search(r"R_X86_64_(PLT32|PC32|GOTPCREL\w*|PLTOFF64)\s+fmaf?([-+]0x[0-9a-f]+)?$", line):
            if i > 0 and branch.search(lines[i - 1]):
                n += 1
    return n


def check(bench):
    base = os.path.join(".lake", "build", "ir", "Benchmarks")
    cpath = os.path.join(base, bench + ".c")
    objs = [p for p in (cpath + ".o.export", cpath + ".o.noexport") if os.path.exists(p)]
    if not os.path.exists(cpath) or not objs:
        print(f"{bench}: missing {cpath} or its object; run `lake build` for the benchmark first")
        return True
    funcs = c_functions(open(cpath).read())
    asm = disassemble(objs[0])
    marker = f"Benchmarks_{bench}_"
    failed = False
    bad = {s: fma_calls(l) for s, l in asm.items() if fma_calls(l)}
    for sym, n in bad.items():
        print(f"{bench}: FAIL (a) {sym} calls fma/fmaf {n} time(s)")
        failed = True
    loops = sorted(f for f in funcs if marker in f and "runAll_spec__" in f and not f.endswith("_boxed"))
    print(f"{bench}: {len(loops)} specialised loop functions, object {os.path.basename(objs[0])}")
    for f in loops:
        short = f.split(marker, 1)[1]
        short = short.replace("___at___00Benchmarks_" + bench + "_", "@").replace("Std_Legacy_Range_forIn_x27_loop", "forIn")
        cn = len(FMA_CALL_C.findall(funcs[f]))
        if f not in asm:
            print(f"  {short}: C fma {cn} | (inlined)")
            continue
        fused = sum(len(FUSED.findall(l)) for l in asm[f])
        calls = fma_calls(asm[f])
        problems = []
        if calls:
            problems.append("(a) calls fma")
        if cn > 0 and fused == 0:
            problems.append("(b) no vfmadd for the C fma calls")
        if cn == 0 and fused > 0:
            problems.append("(c) fused instruction without an fma call in C")
        failed |= bool(problems)
        verdict = "FAIL " + "; ".join(problems) if problems else "ok"
        print(f"  {short}: C fma {cn} | vfmadd-like {fused} | call fma {calls} | {verdict}")
    return failed


benches = sys.argv[1:] or ["FmaBenchmark", "DoubleDoubleBenchmark"]
failed = False
for b in benches:
    failed |= check(b)
sys.exit(1 if failed else 0)
