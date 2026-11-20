module

public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.ViewLemmas

/-!
# The segment of a compressed layout as a sparse vector: the proofs

The segment `o` of a `CompressedLayout` (a row of CSR, a column of CSC), `CompressedLayout.segment`
(`Sparse/Compressed.lean`), is a sparse vector over the inner index: its indices are the stored indices
`pointers[o] ≤ k < pointers[o + 1]`, copied out (`IndexArray.extract`, in the storage of the layout), sorted and
bounded because the layout is; its values are the slice of `L.values` at the same positions, copied by
`Tensor.View.extract` of the contiguous view `Layout.contiguous1D`, as `Ragged.segment` builds the view of a
segment. `segmentIndices`, `segmentView` and `segmentValues` are those arrays and the view, for the proofs: the
entry law is `entry_segment`, the entry of the copy at `n` is `L.get o n`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- The stored indices of the segment `o`, copied: `indices[start o + k]` for `k < segmentLength o`, in the
storage of `indices`. -/
def segmentIndices (o : Fin nOuter) : IndexArray (p.segmentLength o) :=
  p.indices.extract (p.start o) (p.segmentLength o) (CompressedPattern.Lemmas.start_add_segmentLength_le p o)

/-- The stored indices of the segment `o` are sorted. -/
theorem sorted_segmentIndices (o : Fin nOuter) : (segmentIndices p o).Sorted 0 (p.segmentLength o) :=
  IndexArray.Lemmas.Sorted.extract (p.sorted o) _ _ _ (Nat.le_refl _)
    (CompressedPattern.Lemmas.start_add_segmentLength p o).le

@[simp] theorem getElem_segmentIndices (o : Fin nOuter) (k : Fin (p.segmentLength o)) :
    (segmentIndices p o)[k] = p.indices[(⟨p.start o + k.1, by
      have := CompressedPattern.Lemmas.start_add_segmentLength_le p o; omega⟩ : Fin p.nnz)] :=
  IndexArray.Lemmas.getElem_extract _ _ _ _ k

end CompressedPattern.Internal

namespace CompressedLayout.Internal

universe u

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The view of the values of the segment `o`: the contiguous window of `L.values` at
`start o ≤ k < stop o`. -/
def segmentView (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) :
    Tensor.View X (Fin (L.pattern.segmentLength o)) (Fin L.pattern.nnz) where
  data := L.values
  layout := Tensor.Layout.contiguous1D (L.pattern.start o) (CompressedPattern.Lemmas.start_add_segmentLength_le L.pattern o)

variable [HasDefaultFlatRepr K Ks]

/-- The values of the segment `o`, copied: `values[start o + k]` for `k < segmentLength o` (one contiguous
copy). -/
def segmentValues (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) :
    Tensor X (Fin (L.pattern.segmentLength o)) :=
  (segmentView L o).extract

theorem getElem_segmentValues (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (k : Fin (L.pattern.segmentLength o)) :
    (segmentValues L o)[k] = L.values[(⟨L.pattern.start o + k.1, by
      have := CompressedPattern.Lemmas.start_add_segmentLength_le L.pattern o; omega⟩ : Fin L.pattern.nnz)] := by
  rw [segmentValues, Tensor.Lemmas.View.getElem_extract]
  congr 1
  apply Fin.ext
  have h1 : ∀ (t : Fin (L.pattern.segmentLength o)),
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
        ((CompressedPattern.Internal.segmentIndices L.pattern o).findSorted 0 (L.pattern.segmentLength o) n) =
      Tensor.Internal.entry L.values (L.pattern.find o n) := by
  have hs : (CompressedPattern.Internal.segmentIndices L.pattern o).Sorted 0 (L.pattern.segmentLength o) :=
    CompressedPattern.Internal.sorted_segmentIndices L.pattern o
  have hlen := CompressedPattern.Lemmas.start_add_segmentLength L.pattern o
  have hle := CompressedPattern.Lemmas.start_add_segmentLength_le L.pattern o
  cases hr : (CompressedPattern.Internal.segmentIndices L.pattern o).findSorted 0 (L.pattern.segmentLength o) n with
  | some k =>
    obtain ⟨-, hk2, hk3⟩ := (IndexArray.Lemmas.findSorted_eq_some_iff hs n k).1 hr
    have hk2' : k.1 < L.pattern.segmentLength o := k.2
    have hf : L.pattern.find o n = some ⟨L.pattern.start o + k.1, by omega⟩ :=
      (CompressedPattern.Lemmas.find_eq_some_iff L.pattern o n _).2 ⟨by simp, by simp; omega, by
        rw [← hk3, CompressedPattern.Internal.getElem_segmentIndices]⟩
    rw [hf]
    exact getElem_segmentValues L o k
  | none =>
    have hn := (IndexArray.Lemmas.findSorted_eq_none_iff hs n).1 hr
    have hf : L.pattern.find o n = none := (CompressedPattern.Lemmas.find_eq_none_iff L.pattern o n).2 fun k hk1 hk2 => by
      have := hn ⟨k.1 - L.pattern.start o, by omega⟩ (Nat.zero_le _) (by simp; omega)
      rw [CompressedPattern.Internal.getElem_segmentIndices] at this
      have e : (⟨L.pattern.start o + (k.1 - L.pattern.start o), by omega⟩ : Fin L.pattern.nnz) = k :=
        Fin.ext (by simp; omega)
      rwa [e] at this
    rw [hf]
    rfl

end CompressedLayout.Internal

end NumLean
