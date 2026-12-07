/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public import Tests.Kernel.Host.Kernels
public meta import Tests.Kernel.Host.Kernels
public import Tests.Kernel.Lib.Examples.Update
public meta import Tests.Kernel.Lib.Examples.Update

/-!
# The code of a compiled launch: what it does not allocate, and what it does not build

Checks on the Lean IR (`NumLean/Meta/CodegenCheck.lean`) of a launch of a compiled kernel, specialised at
`Float64`:

* `launchAxpyS` (`Host.Code.runAt`: the test of the launch, the choice of the code, the call) and the function
  that reads the arguments of the C from the launch (`axpyS.call64i32`) **build no object, call no allocating
  function and box no float**. What the preset `assertHotPath` forbids and they do, each allowed by name: the
  arithmetic on natural numbers of the test of the launch (the polynomial bound and the conditions, exact), the
  application of the two functions that a compiled kernel holds (its plan, the call of its C), and the closure of
  the launch that runs the semantics instead, which is built in a function of its own
  (`Host.Compiled.slowAt`);
* `axpyS.test64`, **the test of a launch as straight-line code** (`Host/Extern/TestText.lean`), builds no object and
  no closure, and does not interpret the plan (no call of `Host.polyVal`, `Host.condsOK`, `Host.Plan.test`);
* `launchFam` (`Host.Family.run` for a number `r` of the launch) **does not build the kernel of the member**: the
  kernel `(axpyFam r).toKernel` is in the types of the launch only. It is built where the semantics runs
  (`Host.Family.slow`, by applying the family).

The parameters and the inputs of a launch are tuples that the caller builds (with a boxed scalar for a `real`
parameter); they are not part of these functions.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.CodegenCheck
open NumLean.Tests.KernelLang.Examples

/-- A launch of the compiled store kernel `axpyS` at `Float64`, on arguments that exist. -/
@[noinline] def launchAxpyS (params : Env Float64 axpyS.toKernel.sig.params) (ins : Ins Float64 axpyS.toKernel.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Float64^[m]) : Float64^[m] :=
  axpyS.host64.runAt params ins gdims 0 init

/-- A launch of the member `r` of the family `axpyFam` at `Float64`, on arguments that exist. -/
@[noinline] def launchFam (r : Nat) (params : Env Float64 (axpyFam r).toKernel.sig.params)
    (ins : Ins Float64 (axpyFam r).toKernel.sig.bufs) (gdims : List Nat) {m : Nat} (init : Float64^[m])
    (h : (axpyFam r).toKernel.Independent params (Ins.views (axpyFam r).toKernel.sig.bufs ins) gdims m) :
    Float64^[m] :=
  axpyFam.host64.run r params ins gdims init h

run_meta do
  assertHotPath ``launchAxpyS (allow := ["Nat.", "app ", "pap NumLean.KernelLang.Host.Compiled.slowAt"])
  -- the `real` parameter is read by a projection of the tuple of the parameters, which holds it boxed
  assertHotPath ``axpyS.call64i32 (allow := ["Nat.beq", "unbox"])
  -- the straight-line test of a launch: arithmetic on natural numbers (exact), no object, no closure
  assertHotPath ``axpyS.test64 (allow := ["Nat.", "Int."])
  assertIRLacks ``axpyS.test64 ["polyVal", "condsOK", "Plan.test", "toKernel"]
  assertHotPath ``launchFam
    (allow := ["Nat.", "app ", "pap NumLean.KernelLang.Host.Compiled.slowAt", "pap NumLean.KernelLang.Host.Family.slow"])
  -- the function itself (its copy without the erased arguments): the family is applied in a closure of its own,
  -- which only `Host.Family.slow` calls
  assertIRLacks (``launchFam ++ `_redArg) ["toKernel", "KernelLang.updN "]
  assertIRHas (``launchFam ++ `_redArg) ["axpyFam.host64", "Host.Family.slow"]

end NumLean.Tests.KernelLang.Host
