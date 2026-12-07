/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
  `SparseMatrix.Lemmas.getElem_blockMatVecMul`), then `getElem_segmentGatherBlockMatVec_eq_foldSegment`: it is the fold of
  the segment in increasing position from `0`, for every `R` with `Zero`, `Add` and `Mul`, floats included;
* `getElem_scatterAddBlockMatVec`: block `i` of `xs.scatterAddBlockMatVec map scale dst` is `dst[i]` plus the sum of
  `(transpose xs.values[k]).matVecMul scale[s]` over the positions `k` with `map.get k = i`, `s` the segment of `k` (at a
  commutative ring), then `getElem_scatterAddBlockMatVec_eq_foldl`: it is the fold over the segments, in increasing
  position from `dst[i]`, for every `R` with `Zero`, `Add` and `Mul`, floats included.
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

/-- **The scatter-add of the scaled blocks.** Block `i` of `xs.scatterAddBlockMatVec map scale dst` is `dst[i]` plus the
sum, over the positions `k` that `map` sends to `i`, of the small product of the transposed block `xs.values[k]` with the
block `scale[s]` of its segment `s = xs.offsets.segmentOf k`. -/
theorem getElem_scatterAddBlockMatVec [CommRing R] (xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues)
    (map : LookupMap nValues nd) (scale : R^⟦m⟧^[nSegments]) (dst : R^⟦n⟧^[nd]) (i : Fin nd) :
    (xs.scatterAddBlockMatVec map scale dst)[i] =
      dst[i] + ∑ k : Fin nValues with map.get k = i,
        (SmallTensor.transpose xs.values[k]).matVecMul scale[xs.offsets.segmentOf k] := by
  rw [Tensor.Ragged.scatterAddBlockMatVec, Ragged.Internal.getElem_scatterAddBlockMatVec]
  -- every segment adds the sum of its terms: `h s k` is the term of the position `k` in the segment `s`
  let h : Fin nSegments → Fin nValues → SmallTensor R h(n) := fun s k =>
    if map.get k = i then (SmallTensor.transpose xs.values[k]).matVecMul scale[s] else 0
  have hseg : ∀ (s : Fin nSegments) (acc : SmallTensor R h(n)),
      xs.offsets.foldSegment s acc (fun acc' k =>
          if map.get k = i then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale[s] else acc') =
        acc + ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k := fun s acc => by
    rw [← Offsets.foldSegment_add_eq_add_sum xs.offsets s acc (h s)]
    congr 1
    funext acc' k
    simp only [h]
    split_ifs <;> simp
  simp_rw [hseg]
  rw [Fin.foldl_add_eq_add_sum nSegments (dst[i])
    fun s => ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k]
  congr 1
  -- regroup the sum over the segments and their positions into the sum over the positions
  rw [Finset.sum_filter]
  calc ∑ s : Fin nSegments, ∑ k : Fin nValues with xs.offsets.segmentOf k = s, h s k
      = ∑ s : Fin nSegments, ∑ k : Fin nValues with xs.offsets.segmentOf k = s,
          h (xs.offsets.segmentOf k) k :=
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun k hk => by
          rw [(Finset.mem_filter.1 hk).2]
    _ = ∑ k : Fin nValues, h (xs.offsets.segmentOf k) k :=
        Finset.sum_fiberwise Finset.univ xs.offsets.segmentOf fun k => h (xs.offsets.segmentOf k) k
    _ = _ := Finset.sum_congr rfl fun k _ => rfl

/-- Block `i` of `scatterAddBlockMatVec` is the fold over the segments `s`, each of `foldSegment s`, of the additions of
`(transpose xs.values[k]).matVecMul scale[s]` at the positions `k` with `map.get k = i`, in increasing position, from
`dst[i]`, the accumulator on the left: the order of its additions, for every `R` (floats included). -/
theorem getElem_scatterAddBlockMatVec_eq_foldl [Zero R] [Add R] [Mul R]
    (xs : Tensor.Ragged R^⟦m, n⟧ nSegments nValues) (map : LookupMap nValues nd) (scale : R^⟦m⟧^[nSegments])
    (dst : R^⟦n⟧^[nd]) (i : Fin nd) :
    (xs.scatterAddBlockMatVec map scale dst)[i] =
      Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale[s] else acc') dst[i] :=
  Ragged.Internal.getElem_scatterAddBlockMatVec xs map scale dst i

end Tensor.Lemmas.Ragged

end NumLean
