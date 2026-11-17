module

public import NumLean.Algebra
public import NumLean.Algorithms
public import NumLean.Index
public import NumLean.Interface
public import NumLean.Kernel
public import NumLean.Loop
public import NumLean.Mathlib
public import NumLean.Meta
public import NumLean.Rounding
public import NumLean.Scalar
public import NumLean.SmallTensor
public import NumLean.Storage
public import NumLean.Tactic
public import NumLean.Tensor
public import NumLean.Sparse.Internal.Compressed.Pattern
public import NumLean.Sparse.SparseVector

/-!
# The segment of a compressed layout as a sparse vector

The segment `o` of a `CompressedLayout` (a row of CSR, a column of CSC) is a sparse vector over the
inner index: its indices are the stored indices `pointers[o] ≤ k < pointers[o + 1]`, copied out
(`IndexArray.extract`, in the storage of the layout), sorted and bounded because the layout is; its values are
the slice of `L.values` at the same positions, copied by NumLean's `Tensor.View.extract` of the
contiguous view `Layout.contiguous1D`, as `Ragged.segment` builds the view of a segment. The entry law:
the vector's entry at `n` is `L.get o n` (`entry_segment`).
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- The number of stored entries of the segment `o`. -/
def segmentLength (o : Fin nOuter) : Nat := p.stop o - p.start o

theorem start_add_segmentLength (o : Fin nOuter) : p.start o + p.segmentLength o = p.stop o := by
  have := p.start_le_stop o
  unfold segmentLength; omega

theorem start_add_segmentLength_le (o : Fin nOuter) : p.start o + p.segmentLength o ≤ p.nnz :=
  (p.start_add_segmentLength o).symm ▸ p.stop_le_nnz o

/-- The stored indices of the segment `o`, copied: `indices[start o + k]` for `k < segmentLength o`, in the
storage of `indices`. -/
def segmentIndices (o : Fin nOuter) : IndexArray (p.segmentLength o) :=
  p.indices.extract (p.start o) (p.segmentLength o) (p.start_add_segmentLength_le o)

/-- The pattern of the segment `o`: its stored indices, sorted and below `nInner`. -/
def segmentPattern (o : Fin nOuter) : SparseVector.Pattern nInner :=
  ⟨p.segmentLength o, p.segmentIndices o,
    (p.sorted o).extract _ _ _ (Nat.le_refl _) (p.start_add_segmentLength o).le,
    p.bounded.extract _ _ _⟩

@[simp] theorem getElem_segmentIndices (o : Fin nOuter) (k : Fin (p.segmentLength o)) :
    (p.segmentIndices o)[k] = p.indices[(⟨p.start o + k.1, by
      have := p.start_add_segmentLength_le o; omega⟩ : Fin p.nnz)] :=
  IndexArray.getElem_extract _ _ _ _ k

end CompressedPattern

namespace CompressedLayout

universe u v

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The view of the values of the segment `o`: the contiguous window of `L.values` at
`start o ≤ k < stop o`. -/
def segmentView (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) :
    Tensor.View X (Fin (L.pattern.segmentLength o)) (Fin L.pattern.nnz) where
  data := L.values
  layout := Tensor.Layout.contiguous1D (L.pattern.start o) (L.pattern.start_add_segmentLength_le o)

variable [HasDefaultFlatRepr K Ks]

/-- The values of the segment `o`, copied: `values[start o + k]` for `k < segmentLength o` (one contiguous
copy). -/
def segmentValues (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) :
    Tensor X (Fin (L.pattern.segmentLength o)) :=
  (L.segmentView o).extract

theorem getElem_segmentValues (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (k : Fin (L.pattern.segmentLength o)) :
    (L.segmentValues o)[k] = L.values[(⟨L.pattern.start o + k.1, by
      have := L.pattern.start_add_segmentLength_le o; omega⟩ : Fin L.pattern.nnz)] := by
  rw [segmentValues, Tensor.View.getElem_extract]
  congr 1
  apply Fin.ext
  have h1 : ∀ (t : Fin (L.pattern.segmentLength o)),
      (TensorIndexType.toFinHTuple t).val = HTuple.leaf t.1 := fun t => rfl
  simp [Tensor.View.index, segmentView, Tensor.Layout.contiguous1D, FinHTupleMap.evalFin,
    FinHTupleMap.eval_contiguous1D, TensorIndexType.fromFinHTuple, TensorIndexType.toFinHTuple]
  simp [TensorIndexTypeOfRank.tensorEquiv, FinHTuple.equivFin, IndexType.equivFin,
    HTuple.toScalar]
  rfl

variable [Zero X]

/-- The entry found in the segment by searching its copy is the entry found in the layout by searching
the segment `o`. -/
theorem entry_segment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (n : Nat) :
    SparseVector.Internal.entry (L.segmentValues o)
        ((L.pattern.segmentIndices o).findSorted 0 (L.pattern.segmentLength o) n) =
      SparseVector.Internal.entry L.values (L.pattern.find o n) := by
  have hs : (L.pattern.segmentIndices o).Sorted 0 (L.pattern.segmentLength o) :=
    (L.pattern.segmentPattern o).sorted
  have hlen := L.pattern.start_add_segmentLength o
  have hle := L.pattern.start_add_segmentLength_le o
  cases hr : (L.pattern.segmentIndices o).findSorted 0 (L.pattern.segmentLength o) n with
  | some k =>
    obtain ⟨-, hk2, hk3⟩ := (IndexArray.findSorted_eq_some_iff hs n k).1 hr
    have hk2' : k.1 < L.pattern.segmentLength o := k.2
    have hf : L.pattern.find o n = some ⟨L.pattern.start o + k.1, by omega⟩ :=
      (L.pattern.find_eq_some_iff o n _).2 ⟨by simp, by simp; omega, by
        rw [← hk3, CompressedPattern.getElem_segmentIndices]⟩
    rw [hf]
    exact getElem_segmentValues L o k
  | none =>
    have hn := (IndexArray.findSorted_eq_none_iff hs n).1 hr
    have hf : L.pattern.find o n = none := (L.pattern.find_eq_none_iff o n).2 fun k hk1 hk2 => by
      have := hn ⟨k.1 - L.pattern.start o, by omega⟩ (Nat.zero_le _) (by simp; omega)
      rw [CompressedPattern.getElem_segmentIndices] at this
      have e : (⟨L.pattern.start o + (k.1 - L.pattern.start o), by omega⟩ : Fin L.pattern.nnz) = k :=
        Fin.ext (by simp; omega)
      rwa [e] at this
    rw [hf]
    rfl

variable {J : Type v} [IndexType J nInner]

/-- The segment `o` as a sparse vector over `J`: the stored indices and values of the segment, copied
(`O(entries of the segment)`). -/
def segment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) : SparseVector X J :=
  ⟨L.pattern.segmentPattern o, L.segmentValues o⟩

/-- The entry of the segment `o` at `j` is the entry of the layout at `(o, toFin j)`. -/
theorem getElem_segment (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (j : J) :
    (L.segment o : SparseVector X J)[j] = L.get o (toFin j) := by
  exact entry_segment L o (toFin j).1

end CompressedLayout

end NumLean
