/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Indirect
public import NumLean.Scalar.Float64.Storage
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR check of the scatter-add through a lookup map

`Tensor.Internal.scatterAdd` is the template of `Storage/Internal/IndexArray/WithStorage.lean` on one array: the size
rule and one `withStorage` on the storage of the table, whose function is one call of `scatterAddArray`. At
`Float64` the three branches run the kernel `scatterAddKernel` in a copy for the width of the table (`UInt32`,
`UInt64` and the `Array Nat`), with no closure and no instance object. `checkDispatch` asserts the shape: one size
test (the literal size of the table folds it into a closed constant), the formula once in the cold branch, three
specialised kernels, the loops of the 32-bit and 64-bit tables reading the packed words with no `box`, and passing
the hot-path preset with nothing exempted but `coldSize`: in particular no `Nat.mul` in the loops, since
`blocksLoop` forms the offsets `k * nX` and `map[k] * nX` on `USize`, and the add of an entry is one `Float.add`
(the element operation `ArrayType.Internal.addElem`).

The first probe calls `Tensor.Internal.scatterAdd`; the second the tier-1 `Tensor.scatterAdd`, which is `@[inline]`,
so the dispatch is in the caller, at `Float64`.
-/

namespace NumLean.Tests.ScatterAddIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def internalProbe (dst : Tensor Float64 (Fin 100)) (map : Tensor.LookupMap 50 100)
    (src : Tensor Float64 (Fin 50)) : Tensor Float64 (Fin 100) :=
  Tensor.Internal.scatterAdd dst map src

run_meta do
  assertIRLacks ``internalProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``internalProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Bytes.ureadFloat", "Float.add"] (family := true)
  checkDispatch ``internalProbe ``Tensor.Internal.scatterAddFormula

/-- The tier-1 `Tensor.scatterAdd` at `Float64`. -/
@[noinline] def scatterAddProbe (dst : Tensor Float64 (Fin 100)) (map : Tensor.LookupMap 50 100)
    (src : Tensor Float64 (Fin 50)) : Tensor Float64 (Fin 100) :=
  dst.scatterAdd map src

run_meta do
  assertIRLacks ``scatterAddProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  checkDispatch ``scatterAddProbe ``Tensor.Internal.scatterAddFormula
  -- the kernels that the caller calls are the specialised copies at `Float64`, which the specialisation cache
  -- shares with `internalProbe` (so they are not in the family of this probe by name): the declarations that they
  -- reach read the packed table words of both widths and the `Float64` entries, and add with `Float.add`
  let kernels := (calleesOf (← bodyOf (← bodyDecl ``scatterAddProbe))).filter fun c =>
    containsStr c.toString ".spec_" && !containsStr c.toString "scatterAddFormula" &&
      !containsStr c.toString "_closed_"
  unless kernels.size == 3 do
    throwError "scatterAddProbe: expected three kernels, found {kernels}"
  let mut reached := #[]
  for k in kernels do reached ← reachableSpecs k reached
  let mut text := ""
  for d in reached do text := text ++ (← irOf d)
  for needle in ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", "NumLean.Bytes.ureadFloat",
      "Float.add"] do
    unless containsStr text needle do
      throwError "the kernels of scatterAddProbe do not read `{needle}`:\n{text}"

end NumLean.Tests.ScatterAddIR
