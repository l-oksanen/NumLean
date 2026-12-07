/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Complex.Ring
public meta import NumLean.Kernel.Host.Complex.Ring
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck

/-!
# The code of a compiled launch of a complex kernel: what it does not allocate, and what it does not build

Checks on the Lean IR (`NumLean/Meta/CodegenCheck.lean`) of the launches of the compiled complex kernels,
specialised at `Float64`, as `Tests/Kernel/Host/IR.lean` has them for the real kernels:

* `launchCdot` (`Host.Code.runAt` of `cdotK`: the test of the launch, the choice of the code, the call) and the
  functions that read the arguments of the C from the launch (`cdotK.call64i32`, and `cgemmK.kNN.call64i32`,
  which reads the two parts of the complex parameter `alpha`) **build no object, call no allocating function and
  box no float**. What the preset `assertHotPath` forbids and they do, each allowed by name: the arithmetic on
  natural numbers of the test of the launch, the application of the two functions that a compiled kernel holds,
  and the closure of the launch that runs the semantics instead (`Host.Compiled.slowAt`);
* `cdotK.test64`, `cgemmK.kNN.test64`, `cupdN.axpy.m1.test64`: **the test of a launch as straight-line code**
  builds no object and no closure, and does not interpret the plan;
* `launchCupd` (`Host.Family.runInPlace` of the family `cupdN .axpy` for a number `r` of the launch) **does not
  build the kernel of the member**: the kernel `(cupdN .axpy r).toKernel` is in the types of the launch only. It
  is built where the semantics runs (`Host.Family.slow`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.CodegenCheck

/-- A launch of the compiled kernel `cdotK` at `Float64`, on arguments that exist. -/
@[noinline] def launchCdot (params : Env Float64 cdotK.toKernel.sig.params) (ins : Ins Float64 cdotK.toKernel.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Float64^[m]) : Float64^[m] :=
  cdotK.host64.runAt params ins gdims 0 init

/-- An update in place of the member `r` of the family `cupdN .axpy` at `Float64`, on arguments that exist. -/
@[noinline] def launchCupd (r : Nat) (params : Env Float64 (cupdN .axpy r).toKernel.sig.params)
    (ins : Ins Float64 (cupdN .axpy r).toKernel.sig.bufs) (gdims : List Nat)
    (j : Var (cupdN .axpy r).toKernel.sig.bufs .real)
    (h : (cupdN .axpy r).toKernel.Independent params (Ins.views (cupdN .axpy r).toKernel.sig.bufs ins) gdims (ins.get j).size)
    (hs : (cupdN .axpy r).toKernel.InPlace params (Ins.views (cupdN .axpy r).toKernel.sig.bufs ins) gdims j.idx (ins.get j).size) :
    Float64^[(ins.get j).size] :=
  (cupdN.host64 .axpy).runInPlace r params ins gdims j h hs

run_meta do
  assertHotPath ``launchCdot (allow := ["Nat.", "app ", "pap NumLean.KernelLang.Host.Compiled.slowAt"])
  assertHotPath ``cdotK.call64i32 (allow := ["Nat.beq"])
  assertHotPath ``cgemmK.kNN.call64i32 (allow := ["Nat.beq"])
  assertHotPath ``cdotK.test64 (allow := ["Nat.", "Int."])
  assertIRLacks ``cdotK.test64 ["polyVal", "condsOK", "Plan.test", "toKernel"]
  assertHotPath ``cgemmK.kNN.test64 (allow := ["Nat.", "Int."])
  assertIRLacks ``cgemmK.kNN.test64 ["polyVal", "condsOK", "Plan.test", "toKernel"]
  assertHotPath ``cupdN.axpy.m1.test64 (allow := ["Nat.", "Int."])
  assertIRLacks ``cupdN.axpy.m1.test64 ["polyVal", "condsOK", "Plan.test", "toKernel"]
  assertHotPath ``launchCupd
    (allow := ["Nat.", "app ", "pap NumLean.KernelLang.Host.Compiled.slowAt", "pap NumLean.KernelLang.Host.Family.slow"])
  assertIRLacks (``launchCupd ++ `_redArg) ["toKernel", "KernelLang.cupdN "]
  assertIRHas (``launchCupd ++ `_redArg) ["Host.Family.slow"]

end NumLean.Tests.KernelLang.Host
