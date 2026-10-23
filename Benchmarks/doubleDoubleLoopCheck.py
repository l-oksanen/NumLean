#!/usr/bin/env python3
"""Check the compiled C of the element loops of `doubleDoubleBenchmark` (Phase 2 record in
ai/notes/exactness_toolkit_plan.md).

usage: python3 -I Benchmarks/doubleDoubleLoopCheck.py [.lake/build/ir/Benchmarks/DoubleDoubleBenchmark.c]

For every specialised loop (`map*to*`, `chain*` `..._spec__N`) it prints the allocation, boxing and
closure calls found in the loop body (the `else` branch of the tail-recursive function, ending in
`goto _start`) and in the exit branch. The loop body must be clean: only array reads and writes,
float operations, `fma` calls (C `fma`, bound with `@[extern "fma"]`) and the `Nat` increment of the
index. The final pair of the exit branch is allocated once per call, not per element.

That the `fma` calls are compiled to inline `vfmadd` instructions (and no `a * b + c` is fused) is
checked on the machine code by `Benchmarks/fmaCodeCheck.py`.
"""
import re
import sys

path = sys.argv[1] if len(sys.argv) > 1 else ".lake/build/ir/Benchmarks/DoubleDoubleBenchmark.c"
src = open(path).read()
bad = ["lean_alloc_ctor", "lean_box_float", "lean_unbox_float", "lean_apply", "lean_alloc_small",
       "lean_ctor_get", "lean_inc", "lean_alloc_closure", "lean_mk_"]
prefix = "lp_NumLean_Benchmarks_DoubleDoubleBenchmark_"
failed = False
for part in re.split(r"\n(?=LEAN_EXPORT |static )", src):
    m = re.match(r"LEAN_EXPORT [^\n]*?(" + prefix + r"\w+)\(", part)
    if not m or "{" not in part.split("\n")[0] or "spec__" not in m.group(1) or "boxed" in m.group(1):
        continue
    name = m.group(1).replace(prefix, "").replace("___at___00Benchmarks_DoubleDoubleBenchmark_runAll_", "@")
    i = part.find("\nelse\n{\n")
    if i < 0:
        print(name, "(wrapper, no loop)")
        continue
    loop, exit_ = part[i:], part[:i]
    count = lambda t: {k: t.count(k) for k in bad if t.count(k)} or "clean"
    print(name, "| loop body:", count(loop), "| exit:", count(exit_),
          "| fma calls", len(re.findall(r"\bfmaf?\(", loop)), "| loops", loop.count("goto _start"))
    failed |= count(loop) != "clean"
sys.exit(1 if failed else 0)
