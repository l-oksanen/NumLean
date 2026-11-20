module

public import NumLean.Sparse.Internal.Compressed.Linear
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Sparse.Internal.CooTensor.CompressFormula
public import NumLean.Sparse.CooTensorLemmas

/-!
# `CsrMatrix`: constructions through the linear pattern

The facts behind `CsrMatrix.ofSparseVector`, `ofDense`, `ofCoo` and `toCoo`
(`NumLean/Sparse/CsrMatrix.lean`): the entry of the layout of a linear pattern at `(toFin i, toFin j)`
is the entry of the sparse vector over `I × J` (`get_toFin_ofLinear`), and the COO tensor of the stored
entries of a sparse vector has the dense tensor of the vector when the flat laws of `X` hold
(`CooTensor.Internal.toDense_ofSparseVector`): each position is stored once, so the sum there is
`0 + value`.
-/

@[expose] public section

namespace NumLean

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
    CooTensor.toDense (⟨x.nnz, x.indices, x.pattern.bounded, x.values⟩ : CooTensor X J) =
      SparseVector.toDense x :=
  Tensor.Lemmas.ext fun i => by
    rw [CooTensor.Lemmas.getElem_toDense, SparseVector.Lemmas.getElem_toDense, SparseVector.Lemmas.getElem_eq_get,
      SparseVector.Internal.get_eq_entry]
    refine (Internal.entry_findSorted x.indices x.pattern.sorted x.values (toFin i).1 _
      (fun j hj => ?_) (fun h => ?_)).symm
    · have hu : ∀ k : Fin x.nnz, x.indices[k] = (toFin i).1 ↔ k = j := fun k =>
        ⟨fun hk => IndexArray.Lemmas.Sorted.injective x.pattern.sorted (hk.trans hj.symm), fun h => h ▸ hj⟩
      exact ((Internal.condFold_of_unique x.indices x.values (toFin i).1 j hu 0).trans
        (HasFlatRepr.zero_add_of_flat _)).symm
    · exact Internal.condFold_of_forall_ne x.indices x.values (toFin i).1 h 0

end CooTensor.Internal

end NumLean
