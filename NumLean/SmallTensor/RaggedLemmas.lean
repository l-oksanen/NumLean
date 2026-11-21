module

public import NumLean.SmallTensor.Ragged
public import NumLean.SmallTensor.Module
public import NumLean.Tensor.IndirectLemmas

/-!
# Block products of ragged tensors of small matrices: lemmas

The theorems about `SmallTensor/Ragged.lean`, in the namespace `Tensor.Lemmas.Ragged`, with the laws of the other
segmented reductions (`Tensor/IndirectLemmas.lean`):

* `getElem_segmentGatherBlockMatVec`: block `s` of `xs.segmentGatherBlockMatVec map x` is the sum of
  `xs.values[k].matVecMul x[map.get k]` over the positions of segment `s` (at a commutative ring, as
  `CsrMatrix.Lemmas.getElem_blockMatVecMul`), then `getElem_segmentGatherBlockMatVec_eq_foldSegment`: it is the fold of
  the segment in increasing position from `0`, for every `R` with `Zero`, `Add` and `Mul`, floats included.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace Tensor.Lemmas.Ragged

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type}
  [ArrayType Ks R] [HasDefaultFlatRepr R Ks] {m n nSegments nValues nx : Nat}

/-- **The segment sum of the block products.** Block `s` of `xs.segmentGatherBlockMatVec map x` is the sum, over the
positions `k` of segment `s`, of the small product of the block `xs.values[k]` with the block `x[map.get k]` of the
operand gathered through `map`. -/
theorem getElem_segmentGatherBlockMatVec [CommRing R] (xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues)
    (map : LookupMap nValues nx) (x : R^⟦n⟧^[nx]) (s : Fin nSegments) :
    (xs.segmentGatherBlockMatVec map x)[s] =
      ∑ k : Fin nValues with xs.offsets.segmentOf k = s, xs.values[k].matVecMul x[map.get k] := by
  rw [Tensor.Ragged.segmentGatherBlockMatVec, Ragged.Internal.getElem_segmentGatherBlockMatVec]
  exact Offsets.foldSegment_add_eq_sum xs.offsets s fun k => xs.values[k].matVecMul x[map.get k]

/-- Block `s` of `segmentGatherBlockMatVec` is the fold over the positions of segment `s`, in increasing position from
`0`, the accumulator on the left: the order of its additions, for every `R` (floats included). -/
theorem getElem_segmentGatherBlockMatVec_eq_foldSegment [Zero R] [Add R] [Mul R]
    (xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues) (map : LookupMap nValues nx) (x : R^⟦n⟧^[nx])
    (s : Fin nSegments) :
    (xs.segmentGatherBlockMatVec map x)[s] =
      xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k] :=
  Ragged.Internal.getElem_segmentGatherBlockMatVec xs map x s

end Tensor.Lemmas.Ragged

end NumLean
