/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.IR.DispatchCheck

/-!
# IR checks of `CooTensor.toDense` and of the sorting kernel

`CooTensor.toDense` at `Float64` (its formula compiled as `toDenseImpl`, a call of `Tensor.scatterAdd` into
`Tensor.replicate 0`, by `@[csimp]`) is the template of `Storage/Internal/IndexArray/WithStorage.lean`: the size rule,
then one `withStorage` (`Tensor.Internal.scatterAdd`). It dispatches once on the storage of the indices and runs the scatter-add
kernel in a copy specialised to that width: the family of the dispatch has no closure and no instance
object, the loops of the 32-bit and 64-bit branches read the packed words of the indices directly and
do not box, and the add of an entry into the output is one `Float.add`. `checkDispatch` asserts the shape (one
size test, the formula once in the cold branch, one specialised kernel per storage) and holds the 32-bit and
64-bit loops to the hot-path preset, with no exemption beyond the cold size test: the cold formula is
`Tensor.Internal.scatterAddFormula`, and the scatter-add is the kernel of `Tensor.scatterAdd`
(`Tensor.Internal.scatterAddKernel` at `dst := replicate 0`),
`ArrayType.Internal.blocksLoop` with the element operation `ArrayType.Internal.addElem`, which reads and writes a
whole `X` with `HasFlatRepr.uget` and `uset` at the `USize` offsets `k * nX` and `indices[k] * nX` that
`blocksLoop` forms, so the loop has no `Nat` multiply. The test of the loop is on `USize`.
-/

namespace NumLean.Tests.CooTensorIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

/-- The tier-1 `toDense`, compiled as `toDenseImpl` (`@[csimp]`). -/
@[noinline] def toDenseProbe (x : CooTensor Float64 (Fin 100)) : Tensor Float64 (Fin 100) :=
  CooTensor.toDense x

run_meta do
  assertIRLacks ``toDenseProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``toDenseProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "Float.add"] (family := true)
  checkDispatch ``toDenseProbe ``Tensor.Internal.scatterAddFormula coldSize

end NumLean.Tests.CooTensorIR

/-! The sorting kernel of `compress`, dispatched once on the storage: the family has no closure and no
instance object, the digit loops read the packed words of the 32-bit and 64-bit stores and take the
digit with one word shift and mask, and every pass calls `bucket?` through `bucketPass`. -/

namespace NumLean.Tests.CooTensorIR

open NumLean NumLean.CodegenCheck

@[noinline] def sortProbe (keys : IndexArray 100) (bound : Nat) (h : keys.Bounded bound) :
    Tensor.LookupMap 100 100 :=
  Tensor.Internal.radixSort bound keys h

run_meta do
  assertIRLacks ``sortProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``sortProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "USize.shiftRight", "USize.land", "NumLean.Tensor.Internal.bucketPass"] (family := true)

end NumLean.Tests.CooTensorIR

/-! The dispatch of `compress` (`CooTensor.Internal.compress`, the run-time body `toSparseVectorImpl` of
`CooTensor.toSparseVector` by `@[csimp]`; the probe calls `toSparseVector`): the output entry type is chosen from `nI`
(a literal here, below `2 ^ 31`: the 32-bit output, one dispatch), then the size rule and one `withStorage` on
the input storage, whose function is one call of `compressArray`. The family has no closure and no instance
object; `checkDispatch` asserts the shape (one size test, the formula once in the cold branch, one specialised
kernel per storage) and holds the 32-bit and 64-bit loops to the hot-path preset. The exemptions are the
recorded costs and the work that the kernels do once per call or per pass, not per entry of a hot loop:
`Nat.mul` (in `Tensor.Internal.runNumbers`, once per call, outside its loop: the byte size of the slot buffer; the scatter-add
loop has none), `Nat.shiftRight` (`Buffer.size`, and the pushes of the run store outside `Tensor.Internal.runLoop`:
`runLoop` itself pushes with `Buffer.pushAt`, and the
assertion keeps the exemption), `ctor_0[Prod.mk]` (the state that a loop
returns once, at its exit), `Nat.decLt` (`0 < n` of the run numbering, once), `ByteArray.emptyWithCapacity` (the
one allocation of the run store), and the two `Nat` operations of the copies at the `Nat` storage and digit
path: `Nat.beq` (the run loop compares the keys of a `Nat` input store) and `Nat.land` (the digits of the pass
that the kernel takes on `Nat`s only where `nI > USize.size`). The sort is the copy that `sortProbe` checks, and the
scatter-add at `Float64` is the copy of `toDenseProbe` (the kernel of `Tensor.scatterAdd`,
`Tensor.Internal.scatterAddKernel`, whose loop is `blocksLoop`): the specialiser reuses them, so this family only
calls them. The gather of the digits in each pass of the sort (`Tensor.gather`, specialised into `radixLoop`) has its
cold branch `Tensor.Internal.gatherFormula` in the family as well, with `Nat` arithmetic in its loops: it is the fallback
where a size does not fit a `USize`, as `compressFormula` is, and is not walked as a loop of the kernel
(`coldFormulas`); the three gather kernels of the passes are walked and pass the preset. -/

namespace NumLean.Tests.CooTensorIR

open NumLean NumLean.CodegenCheck NumLean.Tests.DispatchCheck

/-- The tier-1 `toSparseVector`, compiled as `toSparseVectorImpl` (`@[csimp]`). -/
@[noinline] def compressProbe (n : Nat) (indices : IndexArray n) (hb : indices.Bounded 1000)
    (values : Tensor Float64 (Fin n)) : SparseVector Float64 (Fin 1000) :=
  CooTensor.toSparseVector (⟨n, ⟨indices, hb⟩, values⟩ : CooTensor Float64 (Fin 1000))

run_meta do
  -- the family without its closed constants: those hold the instance objects that the cold call of
  -- `compressFormula` (`nospecialize`) is passed, which are partial applications built once
  let ds ← irDeclsOfFamily ``compressProbe (boxed := false) (closed := false)
  for d in ds do
    let text := toString (Lean.format d)
    for needle in ["app ", "pap ", "IndexInteger.mk"] do
      if containsStr text needle then
        Lean.throwError "{d.name} mentions `{needle}`:\n{text}"
  assertIRHas ``compressProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "UInt32.decEq", "UInt64.decEq", "NumLean.Tensor.Internal.radixSortAt?",
    "NumLean.Tensor.Internal.scatterAddKernel"]
    (family := true)
  checkDispatch ``compressProbe ``CooTensor.Internal.compressFormula
    (coldSize ++ ["Nat.mul", "ctor_0[Prod.mk]", "Nat.decLt", "ByteArray.emptyWithCapacity", "Nat.land", "Nat.beq"]) (coldInstances := true)
    (coldFormulas := [``Tensor.Internal.gatherFormula])

end NumLean.Tests.CooTensorIR
