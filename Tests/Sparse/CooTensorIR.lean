module

public import NumLean.Sparse
public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public meta import Tests.Sparse.DispatchCheck

/-!
# IR checks of `CooTensor.toDense` and of the sorting kernel

`CooTensor.Internal.toDense` at `Float64` is the template of `Storage/Internal/IndexArray/Dispatch.lean`: the size rule, then one
`withStorage`. It dispatches once on the storage of the indices and runs the scatter-add
kernel in a copy specialised to that width: the family of the dispatch has no closure and no instance
object, the loops of the 32-bit and 64-bit branches read the packed words of the indices directly and
do not box, and the add of an entry into the output is one `Float.add`. `checkDispatch` asserts the shape (one
size test, the formula once in the cold branch, one specialised kernel per storage) and holds the 32-bit and
64-bit loops to the hot-path preset with one exemption, `Nat.mul`: the loop reads and writes a whole `X` with
`HasFlatRepr.get` and `set`, which take the offsets `k * nX` and `indices[k] * nX` as `Nat`s, a multiply of small
tagged `Nat`s before the packed read and write. The entry "Reads and writes of a small tensor at a `USize` offset"
of `ai/notes/sparse_merge_gaps.md` is done for `SmallTensor.ureadFlat` and `uwriteFlat` (the block products), but a
`USize`-offset `HasFlatRepr.get` and `set` was not added, and the scatter-add loop here keeps the `Nat` offsets, so
the exemption stays. The test of the loop is on `USize`.
-/

namespace NumLean.CooTensorIRTests

open NumLean NumLean.CodegenCheck NumLean.DispatchCheck

@[noinline] def toDenseProbe (x : CooTensor Float64 (Fin 100)) : Tensor Float64 (Fin 100) :=
  CooTensor.Internal.toDense x.indices x.bounded x.values

run_meta do
  assertIRLacks ``toDenseProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``toDenseProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "Float.add"] (family := true)
  checkDispatch ``toDenseProbe ``CooTensor.Internal.toDenseFormula (coldSize ++ ["Nat.mul"])

end NumLean.CooTensorIRTests

/-! The sorting kernel of `compress`, dispatched once on the storage: the family has no closure and no
instance object, the digit loops read the packed words of the 32-bit and 64-bit stores and take the
digit with one word shift and mask, and every pass calls `bucket?` through `bucketPass`. -/

namespace NumLean.CooTensorIRTests

open NumLean NumLean.CodegenCheck

@[noinline] def sortProbe (a : IndexArray.Storage 100) (bound : Nat) :
    Option (Tensor.LookupMap 100 100) :=
  Tensor.Internal.radixSortStorage a bound

run_meta do
  assertIRLacks ``sortProbe ["app ", "pap ", "IndexInteger.mk"] (family := true) (boxed := false)
  assertIRHas ``sortProbe ["NumLean.Bytes.ureadUInt32", "NumLean.Bytes.ureadUInt64",
    "USize.shiftRight", "USize.land", "NumLean.Tensor.Internal.bucketPass"] (family := true)

end NumLean.CooTensorIRTests

/-! The dispatch of `compress` (`CooTensor.Internal.compress`): the output entry type is chosen from `nI`
(a literal here, below `2 ^ 31`: the 32-bit output, one dispatch), then the size rule and one `withStorage` on
the input storage, whose function is one call of `compressArray`. The family has no closure and no instance
object; `checkDispatch` asserts the shape (one size test, the formula once in the cold branch, one specialised
kernel per storage) and holds the 32-bit and 64-bit loops to the hot-path preset. The exemptions are the
recorded costs and the work that the kernels do once per call or per pass, not per entry of a hot loop:
`Nat.mul` (the scatter-add reads and writes a whole `X` with `HasFlatRepr.get` and `set`, at the offsets
`k * nX` and `indices[k] * nX`; "Reads and writes of a small tensor at a `USize` offset" of
`ai/notes/sparse_merge_gaps.md`: only `SmallTensor.ureadFlat` and `uwriteFlat` were added, not a `USize`-offset
`HasFlatRepr.get` and `set`), `Nat.shiftRight` (`Buffer.size`, and the pushes of the run store outside `runLoop`:
`runLoop` itself pushes with `Buffer.pushAt` since Phase 2, section 2.11 of `ai/notes/sparse_merge_plan.md`, and the
assertion keeps the exemption), `ctor_0[Prod.mk]` (the state that a loop
returns once, at its exit), `Nat.decLt` (`0 < n` of the run numbering, once), `ByteArray.emptyWithCapacity` (the
one allocation of the run store), and the two `Nat` operations of the copies at the `Nat` storage and digit
path: `Nat.beq` (the run loop compares the keys of a `Nat` input store) and `Nat.land` (the digits of the pass
that the kernel takes on `Nat`s only where `nI > USize.size`). The sort is the copy that `sortProbe` checks, and the
scatter-add loop at `Float64` is the copy of `toDenseProbe`: the specialiser reuses them, so this family only
calls them. -/

namespace NumLean.CooTensorIRTests

open NumLean NumLean.CodegenCheck NumLean.DispatchCheck

@[noinline] def compressProbe (n : Nat) (indices : IndexArray n) (hb : indices.Bounded 1000)
    (values : Tensor Float64 (Fin n)) : (p : SparseVector.Pattern 1000) × Tensor Float64 (Fin p.nnz) :=
  CooTensor.Internal.compress indices hb values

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
    "NumLean.CooTensor.Internal.scatterAddLoop"]
    (family := true)
  checkDispatch ``compressProbe ``CooTensor.Internal.compressFormula
    (coldSize ++ ["Nat.mul", "ctor_0[Prod.mk]", "Nat.decLt", "ByteArray.emptyWithCapacity", "Nat.land", "Nat.beq"]) (coldInstances := true)

end NumLean.CooTensorIRTests
