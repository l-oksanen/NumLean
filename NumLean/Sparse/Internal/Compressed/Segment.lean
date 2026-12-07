/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.ViewLemmas

/-!
# The segment of a compressed layout as a sparse vector: the proofs

The segment `o` of a `CompressedLayout` (a row of CSR, a column of CSC), `CompressedLayout.segment`
(`Sparse/Compressed.lean`), is a sparse vector over the inner index: its indices are the stored indices
`pointers.start o ≤ k < pointers.finish o`, copied out (`Tensor.Offsets.segment` of the pointers, in the storage of
the layout), sorted and bounded because the layout is; its values are the slice of `L.values` at the same positions, copied by
`Tensor.View.extract` of the contiguous view `Layout.contiguous1D`, as `Ragged.segment` builds the view of a
segment. `segmentView` and `segmentValues` are those arrays and the view, for the proofs: the
entry law is `entry_segment`, the entry of the copy at `n` is `L.get o n`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

universe u

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The view of the values of the segment `o`: the contiguous window of `L.values` at
`pointers.start o ≤ k < pointers.finish o`. -/
def segmentView (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) :
    Tensor.View X (Fin (L.pattern.pointers.segmentLength o)) (Fin L.pattern.nnz) where
  data := L.values
  layout := Tensor.Layout.contiguous1D (L.pattern.pointers.start o)
    (Tensor.Lemmas.Offsets.start_add_segmentLength_le L.pattern.pointers o)

variable [HasDefaultFlatRepr K Ks]

/-- The values of the segment `o`, copied: `values[start o + k]` for `k < segmentLength o` (one contiguous
copy). -/
def segmentValues (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) :
    Tensor X (Fin (L.pattern.pointers.segmentLength o)) :=
  (segmentView L o).extract

theorem getElem_segmentValues (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (k : Fin (L.pattern.pointers.segmentLength o)) :
    (segmentValues L o)[k] = L.values[(⟨L.pattern.pointers.start o + k.1, by
      have := Tensor.Lemmas.Offsets.start_add_segmentLength_le L.pattern.pointers o; omega⟩ : Fin L.pattern.nnz)] := by
  rw [segmentValues, Tensor.Lemmas.View.getElem_extract]
  congr 1
  apply Fin.ext
  have h1 : ∀ (t : Fin (L.pattern.pointers.segmentLength o)),
      (TensorIndexType.toFinHTuple t).val = HTuple.leaf t.1 := fun t => rfl
  simp [Tensor.View.index, segmentView, Tensor.Layout.contiguous1D, FinHTupleMap.evalFin,
    FinHTupleMap.Lemmas.eval_contiguous1D, TensorIndexType.fromFinHTuple, TensorIndexType.toFinHTuple]
  simp [TensorIndexTypeOfRank.tensorEquiv, FinHTuple.equivFin, IndexType.equivFin,
    HTuple.toScalar]
  rfl

variable [Zero X]

/-- The entry found in the segment by searching its copy is the entry found in the layout by searching
the segment `o`. -/
theorem entry_segment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Nat) :
    Tensor.Internal.entry (segmentValues L o)
        ((L.pattern.pointers.segment L.pattern.indices.table o).findSorted
          0 (L.pattern.pointers.segmentLength o) n) =
      Tensor.Internal.entry L.values (L.pattern.find o n) := by
  have hs : (L.pattern.pointers.segment L.pattern.indices.table o).Sorted 0 (L.pattern.pointers.segmentLength o) :=
    Tensor.Lemmas.Offsets.sorted_segment L.pattern.pointers L.pattern.indices.table o (L.pattern.sorted o)
  have hlen := Tensor.Lemmas.Offsets.start_add_segmentLength L.pattern.pointers o
  have hle := Tensor.Lemmas.Offsets.start_add_segmentLength_le L.pattern.pointers o
  cases hr : (L.pattern.pointers.segment L.pattern.indices.table o).findSorted 0 (L.pattern.pointers.segmentLength o) n with
  | some k =>
    obtain ⟨-, hk2, hk3⟩ := (IndexArray.Lemmas.findSorted_eq_some_iff hs n k).1 hr
    have hk2' : k.1 < L.pattern.pointers.segmentLength o := k.2
    have hf : L.pattern.find o n = some ⟨L.pattern.pointers.start o + k.1, by omega⟩ :=
      (CompressedPattern.Lemmas.find_eq_some_iff L.pattern o n _).2 ⟨Nat.le_add_right _ _, by show L.pattern.pointers.start o + k.1 < _; omega, by
        rw [← hk3]; exact (Tensor.Lemmas.Offsets.getElem_segment L.pattern.pointers L.pattern.indices.table o k).symm⟩
    rw [hf]
    exact getElem_segmentValues L o k
  | none =>
    have hn := (IndexArray.Lemmas.findSorted_eq_none_iff hs n).1 hr
    have hf : L.pattern.find o n = none :=
      (CompressedPattern.Lemmas.find_eq_none_iff L.pattern o n).2 fun k hk1 hk2 => by
        have := hn ⟨k.1 - L.pattern.pointers.start o, by omega⟩ (Nat.zero_le _)
          (by show k.1 - L.pattern.pointers.start o < _; omega)
        rw [Tensor.Lemmas.Offsets.getElem_segment] at this
        have e : (⟨L.pattern.pointers.start o + (k.1 - L.pattern.pointers.start o), by omega⟩ : Fin L.pattern.nnz) = k :=
          Fin.ext (by show L.pattern.pointers.start o + (k.1 - L.pattern.pointers.start o) = k.1; omega)
        rwa [e] at this
    rw [hf]
    rfl

end CompressedLayout.Internal

end NumLean
