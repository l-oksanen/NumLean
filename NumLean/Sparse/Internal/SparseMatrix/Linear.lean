/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.SparseVector
public import NumLean.Sparse.Internal.SparseVector.GetEntry
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Sparse.CooTensorLemmas

/-!
# `SparseMatrix` by rows through its linear pattern

A `CsrMatrix X I J` (`SparseMatrix .rows X I J`, `NumLean/Sparse/SparseMatrix.lean`) holds a `CompressedLayout` whose
segments are the rows; this file reads such a layout through its linear pattern: the entry at `(i, j)`
(`get_toFin_eq_getElem_toLinear`, `get_eq_values`, `get_eq_zero`) and the constructions (`get_toFin_ofLinear`,
`toDense_ofSparseVector`). A matrix by columns is built from the rows layout of its transpose
(`CompressedLayout.compressByInner` or the rows construction of the swapped entries), so these facts serve both
orientations.
-/

@[expose] public section

namespace NumLean

/-! ## The entry at `(i, j)`

The facts behind `SparseMatrix` by rows (`NumLean/Sparse/SparseMatrix.lean`), on a compressed layout whose outer and
inner indices are the flat indices `toFin i` and `toFin j` of two index types: the entry of the layout
is the entry of the sparse vector over `I × J` of its linear pattern (the row-major position of `(i, j)`
is `toFin j + nJ * toFin i`), and the entry at a stored position is its value.
-/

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
    (h1 : L.pattern.pointers.start o ≤ k.1) (h2 : k.1 < L.pattern.pointers.finish o)
    (hn : L.pattern.indices.table[k] < nJ) :
    L.get o ⟨L.pattern.indices.table[k], hn⟩ = L.values[k] :=
  CompressedLayout.Lemmas.get_of_find_eq_some L o _ k ((CompressedPattern.Lemmas.find_eq_some_iff L.pattern o _ k).2 ⟨h1, h2, rfl⟩)

/-- Nothing stored at the inner index `n` in the segment `o` gives `0`. -/
theorem get_eq_zero (L : CompressedLayout X nI nJ) (o : Fin nI) (n : Fin nJ)
    (h : ∀ k : Fin L.pattern.nnz, L.pattern.pointers.start o ≤ k.1 → k.1 < L.pattern.pointers.finish o →
      L.pattern.indices.table[k] ≠ n.1) : L.get o n = 0 :=
  CompressedLayout.Lemmas.get_of_find_eq_none L o n ((CompressedPattern.Lemmas.find_eq_none_iff L.pattern o n.1).2 h)

end CompressedLayout.Internal

/-! ## The constructions

The facts behind `SparseMatrix.ofSparseVector`, `ofDense`, `ofCoo` and `toCoo`
(`NumLean/Sparse/SparseMatrix.lean`): the entry of the layout of a linear pattern at `(toFin i, toFin j)`
is the entry of the sparse vector over `I × J` (`get_toFin_ofLinear`), and the COO tensor of the stored
entries of a sparse vector has the dense tensor of the vector when the flat laws of `X` hold
(`CooTensor.Internal.toDense_ofSparseVector`): each position is stored once, so the sum there is
`0 + value`.
-/

universe u v w

namespace CompressedLayout.Internal

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ] [Zero X]

/-- The entry at `(toFin i, toFin j)` of the layout of the linear pattern `q` is the entry at `(i, j)`
of the sparse vector over `I × J` with the pattern `q`. -/
theorem get_toFin_ofLinear (q : SparseVector.Pattern (nI * nJ)) (values : Tensor X (Fin q.nnz))
    (i : I) (j : J) :
    (CompressedLayout.ofLinear q values).get (toFin i) (toFin j) =
      (⟨q, values⟩ : SparseVector X (I × J))[(i, j)] := by
  rw [CompressedLayout.Lemmas.get_ofLinear, SparseVector.Lemmas.getElem_eq_get, SparseVector.Lemmas.getElem_eq_get,
    SparseVector.Internal.get_eq_entry, SparseVector.Internal.get_eq_entry]
  rfl

end CompressedLayout.Internal

namespace CooTensor.Internal

variable {X : Type u} {J : Type v} {Ks : Type} {K : Type} {nX nJ : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType J nJ] [Zero X] [Add X] [RingOps K]
  [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks] [HasFlatRepr.LawfulAdd X Ks]

/-- The stored entries of a sparse vector as a COO tensor have the dense tensor of the vector: the
positions are distinct, so the fold at a position is `0 + value`, and `0 + a = a` by the flat laws. -/
theorem toDense_ofSparseVector (x : SparseVector X J) :
    CooTensor.toDense (⟨x.nnz, x.indices, x.values⟩ : CooTensor X J) =
      SparseVector.toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [CooTensor.Lemmas.getElem_toDense, SparseVector.Lemmas.getElem_toDense, SparseVector.Lemmas.getElem_eq_get,
      SparseVector.Internal.get_eq_entry]
    refine (Internal.entry_findSorted x.indices.table x.pattern.sorted x.values (toFin i).1 _
      (fun j hj => ?_) (fun h => ?_)).symm
    · have hu : ∀ k : Fin x.nnz, x.indices.table[k] = (toFin i).1 ↔ k = j := fun k =>
        ⟨fun hk => IndexArray.Lemmas.Sorted.injective x.pattern.sorted (hk.trans hj.symm), fun h => h ▸ hj⟩
      exact ((Internal.condFold_of_unique x.indices.table x.values (toFin i).1 j hu 0).trans
        (HasFlatRepr.zero_add_of_flat _)).symm
    · exact Internal.condFold_of_forall_ne x.indices.table x.values (toFin i).1 h 0

end CooTensor.Internal

end NumLean
