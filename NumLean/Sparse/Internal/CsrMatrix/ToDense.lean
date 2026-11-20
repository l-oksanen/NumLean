module

public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.SparseVector
public import NumLean.Sparse.Internal.SparseVector.GetEntry

/-!
# `CsrMatrix`: the entry at `(i, j)` through the linear pattern

The facts behind `CsrMatrix` (`NumLean/Sparse/CsrMatrix.lean`), on a compressed layout whose outer and
inner indices are the flat indices `toFin i` and `toFin j` of two index types: the entry of the layout
is the entry of the sparse vector over `I × J` of its linear pattern (the row-major position of `(i, j)`
is `toFin j + nJ * toFin i`), and the entry at a stored position is its value.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] [Zero X]

/-- The entry of the layout at `(toFin i, toFin j)` is the entry at `(i, j)` of the sparse vector over
`I × J` with the linear pattern and the same values. -/
theorem get_toFin_eq_getElem_toLinear (L : CompressedLayout X nI nJ) (i : I) (j : J) :
    L.get (toFin i) (toFin j) =
      (⟨L.pattern.toLinear, L.values⟩ : SparseVector X (I × J))[(i, j)] := by
  rw [SparseVector.Lemmas.getElem_eq_get, SparseVector.Internal.get_eq_entry, CompressedLayout.Lemmas.get_eq_entry]
  exact congrArg _ (CompressedPattern.Lemmas.findSorted_toLinear L.pattern (toFin i) (toFin j)).symm

/-- The entry at a stored position of the segment `o` is its value. -/
theorem get_eq_values (L : CompressedLayout X nI nJ) (o : Fin nI) (k : Fin L.pattern.nnz)
    (h1 : L.pattern.start o ≤ k.1) (h2 : k.1 < L.pattern.stop o) (hn : L.pattern.indices[k] < nJ) :
    L.get o ⟨L.pattern.indices[k], hn⟩ = L.values[k] :=
  CompressedLayout.Lemmas.get_of_find_eq_some L o _ k ((CompressedPattern.Lemmas.find_eq_some_iff L.pattern o _ k).2 ⟨h1, h2, rfl⟩)

/-- Nothing stored at the inner index `n` in the segment `o` gives `0`. -/
theorem get_eq_zero (L : CompressedLayout X nI nJ) (o : Fin nI) (n : Fin nJ)
    (h : ∀ k : Fin L.pattern.nnz, L.pattern.start o ≤ k.1 → k.1 < L.pattern.stop o →
      L.pattern.indices[k] ≠ n.1) : L.get o n = 0 :=
  CompressedLayout.Lemmas.get_of_find_eq_none L o n ((CompressedPattern.Lemmas.find_eq_none_iff L.pattern o n.1).2 h)

end CompressedLayout.Internal

end NumLean
