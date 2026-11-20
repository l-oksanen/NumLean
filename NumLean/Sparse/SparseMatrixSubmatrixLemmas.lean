module

public import NumLean.Sparse.SparseMatrixSubmatrix
public import NumLean.Sparse.CsrCscConversionLemmas

/-!
# The submatrix of a sparse matrix: lemmas

The laws of `Sparse/SparseMatrixSubmatrix.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`:

* `getElem_submatrix : (A.submatrix rows cols)[i, j] = A[fromFin rows[i], fromFin cols[j]]`, exact for every entry type
  `X`, and `getElem_toDense_submatrix`, the same for the dense matrices;
* `transpose_submatrix`: the CSC submatrix is the CSR one through `transpose`, which moves no data;
* `submatrix?_eq_some`, `submatrix?_eq_none`: the checked form decides that `rows` and `cols` are patterns.
-/

@[expose] public section

namespace NumLean

universe u v w

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ]
  [Zero X]

namespace CsrMatrix.Lemmas

variable (A : CsrMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The entry `(i, j)` of the submatrix is the entry `(rows[i], cols[j])` of `A`. Exact for every `X`. -/
theorem getElem_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (A.submatrix rows cols)[i, j] = A[(fromFin rows[i] : I), (fromFin cols[j] : J)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  unfold CsrMatrix.submatrix
  dsimp only
  have h := CompressedLayout.Internal.get_submatrixFormula A.layout rows cols i j
  rw [CompressedLayout.Internal.submatrixFormula_eq] at h
  exact h

/-- The dense submatrix has the entries `(rows[i], cols[j])` of the dense matrix. -/
theorem getElem_toDense_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (toDense (A.submatrix rows cols))[i, j] = (toDense A)[(fromFin rows[i] : I), (fromFin cols[j] : J)] := by
  rw [getElem_toDense, getElem_toDense, getElem_submatrix]

/-- The CSC submatrix is the CSR one through `transpose`, which moves no data. -/
theorem transpose_submatrix :
    (A.submatrix rows cols).transpose = A.transpose.submatrix cols rows := rfl

/-- Arrays that are patterns give the submatrix of the patterns. -/
theorem submatrix?_eq_some {k l : Nat} (rows : IndexArray k) (cols : IndexArray l)
    (hr : rows.Sorted 0 k) (hrb : rows.Bounded nI) (hc : cols.Sorted 0 l) (hcb : cols.Bounded nJ) :
    A.submatrix? rows cols = some (A.submatrix ⟨k, rows, hr, hrb⟩ ⟨l, cols, hc, hcb⟩) := by
  simp [CsrMatrix.submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_some _ hr hrb,
    SparseVector.Lemmas.Pattern.mk?_eq_some _ hc hcb]

/-- Arrays that are not both patterns give no submatrix. -/
theorem submatrix?_eq_none {k l : Nat} (rows : IndexArray k) (cols : IndexArray l)
    (h : ¬ ((rows.Sorted 0 k ∧ rows.Bounded nI) ∧ (cols.Sorted 0 l ∧ cols.Bounded nJ))) :
    A.submatrix? rows cols = none := by
  by_cases hr : rows.Sorted 0 k ∧ rows.Bounded nI
  · have hc : ¬ (cols.Sorted 0 l ∧ cols.Bounded nJ) := fun hc => h ⟨hr, hc⟩
    simp [CsrMatrix.submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_some _ hr.1 hr.2,
      SparseVector.Lemmas.Pattern.mk?_eq_none _ hc]
  · simp [CsrMatrix.submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_none _ hr]

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

variable (A : CscMatrix X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The entry `(i, j)` of the submatrix is the entry `(rows[i], cols[j])` of `A`. Exact for every `X`. -/
theorem getElem_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (A.submatrix rows cols)[i, j] = A[(fromFin rows[i] : I), (fromFin cols[j] : J)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  unfold CscMatrix.submatrix
  dsimp only
  have h := CompressedLayout.Internal.get_submatrixFormula A.layout cols rows j i
  rw [CompressedLayout.Internal.submatrixFormula_eq] at h
  exact h

/-- The dense submatrix has the entries `(rows[i], cols[j])` of the dense matrix. -/
theorem getElem_toDense_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (toDense (A.submatrix rows cols))[i, j] = (toDense A)[(fromFin rows[i] : I), (fromFin cols[j] : J)] := by
  rw [getElem_toDense, getElem_toDense, getElem_submatrix]

/-- The CSR submatrix is the CSC one through `transpose`, which moves no data. -/
theorem transpose_submatrix :
    (A.submatrix rows cols).transpose = A.transpose.submatrix cols rows := rfl

/-- Arrays that are patterns give the submatrix of the patterns. -/
theorem submatrix?_eq_some {k l : Nat} (rows : IndexArray k) (cols : IndexArray l)
    (hr : rows.Sorted 0 k) (hrb : rows.Bounded nI) (hc : cols.Sorted 0 l) (hcb : cols.Bounded nJ) :
    A.submatrix? rows cols = some (A.submatrix ⟨k, rows, hr, hrb⟩ ⟨l, cols, hc, hcb⟩) := by
  simp [CscMatrix.submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_some _ hr hrb,
    SparseVector.Lemmas.Pattern.mk?_eq_some _ hc hcb]

/-- Arrays that are not both patterns give no submatrix. -/
theorem submatrix?_eq_none {k l : Nat} (rows : IndexArray k) (cols : IndexArray l)
    (h : ¬ ((rows.Sorted 0 k ∧ rows.Bounded nI) ∧ (cols.Sorted 0 l ∧ cols.Bounded nJ))) :
    A.submatrix? rows cols = none := by
  by_cases hr : rows.Sorted 0 k ∧ rows.Bounded nI
  · have hc : ¬ (cols.Sorted 0 l ∧ cols.Bounded nJ) := fun hc => h ⟨hr, hc⟩
    simp [CscMatrix.submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_some _ hr.1 hr.2,
      SparseVector.Lemmas.Pattern.mk?_eq_none _ hc]
  · simp [CscMatrix.submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_none _ hr]

end CscMatrix.Lemmas

end NumLean
