/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# IR of the host `Tensor.cmapMax` and `Tensor.cmapSum` at `Complex64`

The maximum modulus `x.cmapMax fun z => RCOps.cabs z` and the squared
Frobenius norm `x.cmapSum fun z => re z * re z + im z * im z` of a `Complex64^[1024]` through the
generic host `ComplexTensorKernelOps` instance, checked on the final IR of the module that defines
them (`NumLean.CodegenCheck`, as `Tests/IR/TensorKernelIR.lean` does for the real maps):

* no `MapExpr`, `ComplexMapExpr` or `RealMapExpr` value is built anywhere in the family
  (the function and its `_spec` copies): the host runs `f` and ignores the tree;
* there is no closure application (`app`) and no partial application (`pap`): `f` is specialized
  into the loop (`mapMaxStrided`, `mapSumStrided`), which has no closure call per element;
* `cmapMax` is the specialized `mapMaxStrided` loop, with the scalar `Float.isNaN`/`Float.decLt` of
  `ROps.max` and a direct call of `Complex64.abs` per element; `cmapSum` is the specialized
  `mapSumStrided` loop with `Float.mul` and `Float.add` only, and nothing in it is cold: it passes
  the whole hot-path preset;
* the one leftover of the generic path, in `cmapMax`: `Complex64.abs` is not inlined, so the
  element read from the storage (two `ureadFloat`) is passed to it as a `Complex64` constructor
  (`ctor_0[NumLean.Complex64.mk]`, a heap object, freed by the `dec` after the call) once per
  element. `@[unbox]` has no effect in Lean 4.36, so the hot-path preset reports exactly this
  constructor and nothing else; it is pinned below by name. It disappears when `Complex64.abs`
  is inlined or specialized to its two float arguments, a change of the scalar definition that is not
  made here.

The two lambdas are different on purpose: the family of a declaration is found by name, and the
compiler shares specializations of equal terms.
-/

namespace NumLean.Tests.ComplexTensorKernelIR

open NumLean NumLean.Tensor NumLean.CodegenCheck

/-- The maximum modulus; borrowed argument, so that nothing is written. -/
@[noinline] def maxAbsC64 (x : @& Complex64^[1024]) : Float64 :=
  x.cmapMax fun z => RCOps.cabs z

/-- The squared Frobenius norm. -/
@[noinline] def frobSqC64 (x : @& Complex64^[1024]) : Float64 :=
  x.cmapSum fun z => RCOps.re z * RCOps.re z + RCOps.im z * RCOps.im z

run_meta do
  -- No tree and no closure call, in the function and its `_spec` copies.
  assertIRLacks ``maxAbsC64
    ["MapExpr", "ComplexMapExpr", "RealMapExpr", "app ", "pap "] (family := true)
  -- The specialized max loop, which calls `Complex64.abs` directly and combines with `ROps.max`.
  assertIRHas ``maxAbsC64 ["mapMaxStrided", "Complex64.abs", "Float.isNaN", "Float.decLt"]
    (family := true)
  -- The loop is one specialization, a recursive function that calls itself: the entry plus the
  -- per-element tail calls, and nothing else is called per element but `Complex64.abs`.
  unless (← countIn ``maxAbsC64 "Complex64.abs") == 2 do
    throwError "maxAbsC64: expected `Complex64.abs` once before the loop and once in it"
  -- The only hot-path exception: the `Complex64` constructor of the decoded element, passed to the
  -- non-inlined `Complex64.abs` (once in the function, for the first element, and once per
  -- element in the loop).
  assertHotPath ``maxAbsC64 (allow := ["ctor_0.0.16[NumLean.Complex64.mk]"])
  let vs ← hotPathViolations ``maxAbsC64
  unless vs.size == 2 && vs.all (fun v => containsStr v "NumLean.Complex64.mk") do
    throwError "maxAbsC64: expected exactly the two Complex64 constructors, got\n{vs}"

run_meta do
  assertIRLacks ``frobSqC64
    ["MapExpr", "ComplexMapExpr", "RealMapExpr", "app ", "pap "] (family := true)
  assertIRHas ``frobSqC64 ["mapSumStrided", "Float.mul", "Float.add"] (family := true)
  -- The reduction has nothing cold in the loop: the whole preset holds.
  assertHotPath ``frobSqC64

end NumLean.Tests.ComplexTensorKernelIR
