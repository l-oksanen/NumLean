/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.TensorType
public import NumLean.Scalar.Float64.Storage
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.Indirect
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR check of the gather of blocks through a lookup map

`ArrayType.copyGather` (the `copyGather` of the generic `TensorType`) is the gather dispatch
`Tensor.Internal.gatherBlocks`, the template of `Storage/Internal/IndexArray/WithStorage.lean` on one array: the
size rule and one `withStorage` on the storage of the table, whose function is one call of `gatherArray`. At
`Buffer Float64` the three branches run the gather kernel `gatherKernel` in a copy for the width of the table
(`UInt32`, `UInt64` and the `Array Nat`), with no closure and no instance object. `checkDispatch` asserts the
shape: one size test (the literal size of the table folds it into a closed constant), the formula once in the
cold branch, three specialised kernels, the loops of the 32-bit and 64-bit tables reading the packed words with
no `box`, and passing the hot-path preset with nothing exempted but `coldSize`.

What runs once per call beyond the loops is the set-up of the kernel's `hfit` test (the comparisons of
`width`, `n * width` and `n` with `USize.size`) and the one allocation of the result.

`ArrayType.copyGather` is `@[inline]`, so the dispatch is in the caller. The first probe calls it at
`Buffer Float64`; the second calls `TensorType.copyGather` through the generic instance, which is what an importer
of the class gets: the instance projection reduces to `ArrayType.copyGather`, and the probe is the same dispatch,
whose kernels the specialisation cache shares with the first probe (they are read through the calls).
The third probe calls the tier-1 `Tensor.gather` at `Float64`: `Tensor.gather` is not inlined, so the caller calls its
specialised copy, whose body is the dispatch, with the same three kernels reading the packed words and the `Float64`
entries.
-/

namespace NumLean.Tests.GatherIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

@[noinline] def copyGatherProbe (src : Tensor Float64 (Fin (100 * 3))) (map : Tensor.LookupMap 50 100) :
    Tensor Float64 (Fin (50 * 3)) :=
  ArrayType.copyGather src map

run_meta do
  assertIRLacks ``copyGatherProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``copyGatherProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "NumLean.Bytes.ureadFloat"] (family := true)
  checkDispatch ``copyGatherProbe ``Tensor.Internal.gatherFormula

/-- `TensorType.copyGather` through the generic instance at `Buffer Float64`. -/
@[noinline] def tensorTypeCopyGatherProbe (src : Tensor Float64 (Fin (100 * 3)))
    (map : Tensor.LookupMap 50 100) : Tensor Float64 (Fin (50 * 3)) :=
  TensorType.copyGather (Ks := Buffer Float64) src map

run_meta do
  assertIRLacks ``tensorTypeCopyGatherProbe ["app ", "pap ", "IndexInteger.mk"] (family := true)
    (boxed := false)
  checkDispatch ``tensorTypeCopyGatherProbe ``Tensor.Internal.gatherFormula
  -- the kernels that the caller calls are the specialised copies at `Buffer Float64`, which the specialisation
  -- cache shares with `copyGatherProbe` (so they are not in the family of this probe by name): the declarations
  -- that they reach read the packed table words of both widths and the `Float64` entries
  let kernels := (calleesOf (← bodyOf (← bodyDecl ``tensorTypeCopyGatherProbe))).filter fun c =>
    containsStr c.toString ".spec_" && !containsStr c.toString "gatherFormula" &&
      !containsStr c.toString "_closed_"
  unless kernels.size == 3 do
    throwError "tensorTypeCopyGatherProbe: expected three kernels, found {kernels}"
  let mut reached := #[]
  for k in kernels do reached ← reachableSpecs k reached
  let mut text := ""
  for d in reached do text := text ++ (← irOf d)
  for needle in ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", "NumLean.Bytes.ureadFloat"] do
    unless containsStr text needle do
      throwError "the kernels of tensorTypeCopyGatherProbe do not read `{needle}`:\n{text}"

/-- The tier-1 `Tensor.gather` at `Float64`: `TensorType.copyGather` on the flat components, so the caller gets the same
dispatch. -/
@[noinline] def gatherProbe (xs : Tensor Float64 (Fin 100)) (map : Tensor.LookupMap 50 100) :
    Tensor Float64 (Fin 50) :=
  Tensor.gather xs map

run_meta do
  assertIRLacks ``gatherProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  -- the caller calls the specialised copy of `Tensor.gather` at `Float64`, whose body is the dispatch
  let copies := (calleesOf (← bodyOf (← bodyDecl ``gatherProbe))).filter fun c =>
    containsStr c.toString "Tensor.gather._at_" && containsStr c.toString ".spec_"
  unless copies.size == 1 do
    throwError "gatherProbe: expected one specialised copy of `Tensor.gather`, found {copies}"
  let gather := copies[0]!
  checkDispatch gather ``Tensor.Internal.gatherFormula
  let kernels := (calleesOf (← bodyOf (← bodyDecl gather))).filter fun c =>
    containsStr c.toString ".spec_" && !containsStr c.toString "gatherFormula" &&
      !containsStr c.toString "_closed_"
  unless kernels.size == 3 do
    throwError "gatherProbe: expected three kernels, found {kernels}"
  let mut reached := #[]
  for k in kernels do reached ← reachableSpecs k reached
  let mut text := ""
  for d in reached do text := text ++ (← irOf d)
  for needle in ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64", "NumLean.Bytes.ureadFloat"] do
    unless containsStr text needle do
      throwError "the kernels of gatherProbe do not read `{needle}`:\n{text}"

end NumLean.Tests.GatherIR
