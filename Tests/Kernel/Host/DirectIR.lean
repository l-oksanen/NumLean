/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public import NumLean.Kernel.Host.Lib.Update
public meta import NumLean.Kernel.Host.Lib.Update

/-!
# The code of a launch on the operands themselves

Checks on the Lean IR (`NumLean/Meta/CodegenCheck.lean`) of the launches `X.launch<p>`, `X.launchIn<p>` that
`@[kernel_extern]` writes (`NumLean/Kernel/Host/Extern/Attr.lean`), at `Float64`: `directScal` and `directAxpy` (a launch
in place on scalars, integers and tensors) **build no object (no tuple, no list), no closure, call no allocating
function and box no float**. What the preset `assertHotPath` forbids and they do, allowed by name: the arithmetic
on natural numbers and integers of the straight-line test of the launch (exact). They do not interpret the plan
and do not read the tuples of a launch (no call of `Host.Plan.test`, `Host.bufReal`, `Host.paramReal`,
`Env.intAt`); the launch that runs the semantics and the test that interprets the plan are calls of functions of
their own (`X.slowP64`, `X.testCold64`).

`Benchmarks/Kernel/Host/LaunchBench.lean` times the launches on the operands (`direct`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.CodegenCheck

/-- `y := a * y` on every entry, by the launch of `scalS` in place on its operands. -/
@[noinline] def directScal {n : Nat} (a : Float64) (y : Float64^[n]) : Float64^[n] :=
  scalS.launchIn64 a 0 1 y n

/-- `y := a x + y` through two layouts of one axis, by the launch of `updN .axpy 1` in place on its operands. -/
@[noinline] def directAxpy {n m : Nat} (a : Float64) (ox sx oy sy : Int) (x : @& Float64^[n]) (y : Float64^[m])
    (e : Nat) : Float64^[m] :=
  updN.axpy.m1.launchIn64 a ox sx oy sy y x e

run_meta do
  assertHotPath ``directScal (allow := ["Nat.", "Int."])
  assertHotPath ``directAxpy (allow := ["Nat.", "Int."])
  assertIRLacks ``directAxpy ["Plan.test", "polyVal", "condsOK", "bufReal", "paramReal", "intAt", "Prod.mk", "List.cons"]
  assertIRHas ``directAxpy ["updN.axpy.m1.slowP64", "updN.axpy.m1.testCold64"]

end NumLean.Tests.KernelLang.Host
