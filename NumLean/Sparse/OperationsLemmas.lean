/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Operations
public import NumLean.Sparse.SparseMatrixLemmas
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Scalar.ROpsLemmas

/-!
# Operations on sparse matrices: lemmas

The laws of `Sparse/Operations.lean`, in `SparseMatrix.Lemmas`, stated once for both orientations, in the four sections
of that file:

* **Conversions between the orientations.** `transpose` moves no data: `nnz_transpose`, `getElem_transpose`,
  `getElem_transpose_transpose`, `getElem_toDense_transpose` (for every `X`) and `toDense_transpose` (with
  `Tensor.transpose`, for scalar entries); `getElem_toCsc`, `getElem_toCsr`, `toDense_toCsc`, `toDense_toCsr`: the
  conversions keep the entries and the dense matrix. `A.transpose.transpose` has the orientation `o.flip.flip`, which is
  `o` only case by case, so its law is stated on the entries.
* **The diagonal.** `getElem_diagonal : A.diagonal[i] = A[i, i]`, exact for every `X`, and
  `getElem_diagonal_eq_toDense`.
* **Submatrices.** `getElem_submatrix`, `getElem_toDense_submatrix`, `transpose_submatrix`, and for the checked form
  `submatrix?_eq_some`, `submatrix?_eq_none`.
* **Symmetry.** `isSymmetric_eq_true_iff`, `symmetryDefect_eq_norm`, then the folds `isSymmetric_eq_foldStored` and
  `symmetryDefect_eq_foldStored`, then `isSymmetric_iff_toDense` and `isSymmetric_transpose`.
-/

@[expose] public section

namespace NumLean

namespace SparseMatrix.Lemmas

universe u v w

/-! ## Conversions between the orientations

The laws of `transpose`, `toCsc` and `toCsr`.
-/

section Convert

variable {o : Orientation} {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : SparseMatrix o X I J) : A.transpose.nnz = A.nnz := by
  cases o <;> rfl

/-- The entry `(j, i)` of the transpose is the entry `(i, j)`, for every `X`. -/
theorem getElem_transpose [Zero X] (A : SparseMatrix o X I J) (i : I) (j : J) :
    A.transpose[j, i] = A[i, j] := by
  cases o <;> rfl

/-- The transpose of the transpose has the entries of `A`. (The transpose of the transpose has the orientation
`o.flip.flip`, which is `o` only case by case, so the law is stated on the entries.) -/
theorem getElem_transpose_transpose [Zero X] (A : SparseMatrix o X I J) (i : I) (j : J) :
    A.transpose.transpose[i, j] = A[i, j] := by
  cases o <;> rfl

/-- The dense matrix of the transpose: entry `(j, i)` is entry `(i, j)`. For every `X`. -/
theorem getElem_toDense_transpose [Zero X] (A : SparseMatrix o X I J) (i : I) (j : J) :
    (toDense A.transpose)[j, i] = (toDense A)[i, j] := by
  rw [getElem_toDense, getElem_toDense, getElem_transpose]

/-- The conversion to the matrix by rows has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsr [Zero X] (A : SparseMatrix o X I J) (i : I) (j : J) : A.toCsr[i, j] = A[i, j] := by
  cases o
  · rfl
  · exact CompressedLayout.Lemmas.get_compressByInner A.layout (toFin j) (toFin i)

/-- The conversion to the matrix by columns has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsc [Zero X] (A : SparseMatrix o X I J) (i : I) (j : J) : A.toCsc[i, j] = A[i, j] := by
  cases o
  · exact CompressedLayout.Lemmas.get_compressByInner A.layout (toFin i) (toFin j)
  · rfl

/-- The conversion to the matrix by rows keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsr [Zero X] (A : SparseMatrix o X I J) : toDense A.toCsr = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, getElem_toDense, getElem_toCsr]

/-- The conversion to the matrix by columns keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsc [Zero X] (A : SparseMatrix o X I J) : toDense A.toCsc = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [getElem_toDense, getElem_toDense, getElem_toCsc]

/-! ### `toDense` of the transpose is the transpose of `toDense`

`Tensor.transpose` takes scalar entries (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]`), so this statement is for a scalar
entry type `R`; a matrix of blocks has `getElem_toDense_transpose` only. -/

section Scalar

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R]
  {I : Type v} {J : Type w} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- The dense matrix of the transpose is the transpose of the dense matrix, for scalar entries. -/
theorem toDense_transpose (A : SparseMatrix o R I J) : toDense A.transpose = (toDense A).transpose :=
  Tensor.Lemmas.ext fun ji => by
    obtain ⟨j, i⟩ := ji
    rw [Tensor.Lemmas.getElem_transpose, getElem_toDense_transpose]

end Scalar

end Convert

/-! ## The diagonal

The laws of `diagonal`.
-/

section Diagonal

variable {o : Orientation} {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

/-- Entry `i` of the diagonal of `A` is `A[i, i]`. Exact for every `X`. -/
theorem getElem_diagonal (A : SparseMatrix o X I I) (i : I) : A.diagonal[i] = A[i, i] := by
  rw [diagonal]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `i` of the diagonal of `A` is the diagonal entry of the dense matrix. -/
theorem getElem_diagonal_eq_toDense (A : SparseMatrix o X I I) (i : I) : A.diagonal[i] = (toDense A)[i, i] := by
  rw [getElem_diagonal, getElem_toDense]

end Diagonal

/-! ## Submatrices

The laws of `submatrix` and `submatrix?`.
-/

section Submatrix

variable {o : Orientation} {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [IndexType J nJ]
  [Zero X]

variable (A : SparseMatrix o X I J) (rows : SparseVector.Pattern nI) (cols : SparseVector.Pattern nJ)

/-- The entry `(i, j)` of the submatrix is the entry `(rows[i], cols[j])` of `A`. Exact for every `X`. -/
theorem getElem_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (A.submatrix rows cols)[i, j] = A[(fromFin rows[i] : I), (fromFin cols[j] : J)] := by
  rw [getElem_eq_get, getElem_eq_get, get, get, IndexType.toFin_fromFin, IndexType.toFin_fromFin]
  cases o
  · unfold submatrix
    dsimp only
    exact CompressedLayout.Internal.get_submatrixFormula A.layout rows cols i j
  · unfold submatrix
    dsimp only
    exact CompressedLayout.Internal.get_submatrixFormula A.layout cols rows j i

/-- The dense submatrix has the entries `(rows[i], cols[j])` of the dense matrix. -/
theorem getElem_toDense_submatrix (i : Fin rows.nnz) (j : Fin cols.nnz) :
    (toDense (A.submatrix rows cols))[i, j] = (toDense A)[(fromFin rows[i] : I), (fromFin cols[j] : J)] := by
  rw [getElem_toDense, getElem_toDense, getElem_submatrix]

/-- The submatrix of the transpose is the transpose of the submatrix, which moves no data. -/
theorem transpose_submatrix :
    (A.submatrix rows cols).transpose = A.transpose.submatrix cols rows := by
  cases o <;> rfl

/-- Arrays that are patterns give the submatrix of the patterns. -/
theorem submatrix?_eq_some {k l : Nat} (rows : IndexArray k) (cols : IndexArray l)
    (hr : rows.Sorted 0 k) (hrb : rows.Bounded nI) (hc : cols.Sorted 0 l) (hcb : cols.Bounded nJ) :
    A.submatrix? rows cols = some (A.submatrix ⟨k, ⟨rows, hrb⟩, hr⟩ ⟨l, ⟨cols, hcb⟩, hc⟩) := by
  simp [submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_some _ hr hrb,
    SparseVector.Lemmas.Pattern.mk?_eq_some _ hc hcb]

/-- Arrays that are not both patterns give no submatrix. -/
theorem submatrix?_eq_none {k l : Nat} (rows : IndexArray k) (cols : IndexArray l)
    (h : ¬ ((rows.Sorted 0 k ∧ rows.Bounded nI) ∧ (cols.Sorted 0 l ∧ cols.Bounded nJ))) :
    A.submatrix? rows cols = none := by
  by_cases hr : rows.Sorted 0 k ∧ rows.Bounded nI
  · have hc : ¬ (cols.Sorted 0 l ∧ cols.Bounded nJ) := fun hc => h ⟨hr, hc⟩
    simp [submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_some _ hr.1 hr.2,
      SparseVector.Lemmas.Pattern.mk?_eq_none _ hc]
  · simp [submatrix?, SparseVector.Lemmas.Pattern.mk?_eq_none _ hr]

end Submatrix

/-! ## Symmetry

The laws of `IsSymmetric`, `isSymmetric` and `symmetryDefect`.
-/

section Symmetry

variable {o : Orientation} {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat}
  [IndexType I nI]

section Check

variable [Zero R]

/-- The check is `true` iff the matrix is symmetric, for a lawful `==`. -/
theorem isSymmetric_eq_true_iff [BEq R] [LawfulBEq R] (A : SparseMatrix o R I I) :
    A.isSymmetric = true ↔ A.IsSymmetric := by
  unfold isSymmetric
  exact Internal.foldStored_mirror_iff A

/-- The fold of `isSymmetric`, the evaluation at floats: every stored value `v` at the row `i` and the column `j`
compared with the entry `A[j, i]` across the diagonal with `==` (so a `NaN` gives `false`, and `-0.0 == 0.0` is
`true`). -/
theorem isSymmetric_eq_foldStored [BEq R] (A : SparseMatrix o R I I) :
    A.isSymmetric = A.foldStored true fun acc i j v => acc && v == A[j, i] := by
  unfold isSymmetric; rfl

/-! ### The dense matrix and the transpose -/

/-- `A` is symmetric iff the dense matrix of its transpose is the dense matrix of `A`. -/
theorem isSymmetric_iff_toDense (A : SparseMatrix o R I I) : A.IsSymmetric ↔ toDense A.transpose = toDense A := by
  refine ⟨fun h => Tensor.Lemmas.ext fun ij => ?_, fun h i j => ?_⟩
  · obtain ⟨i, j⟩ := ij
    rw [getElem_toDense_transpose A j i, getElem_toDense, getElem_toDense]
    exact (h i j).symm
  · have := congrArg (fun T => T[(j, i)]) h
    rw [getElem_toDense_transpose A i j, getElem_toDense, getElem_toDense] at this
    exact this

/-- The transpose of `A` is symmetric iff `A` is. -/
theorem isSymmetric_transpose (A : SparseMatrix o R I I) : A.transpose.IsSymmetric ↔ A.IsSymmetric :=
  ⟨fun h i j => (getElem_transpose A i j).symm.trans ((h j i).trans (getElem_transpose A j i)),
    fun h i j => (getElem_transpose A j i).trans ((h j i).trans (getElem_transpose A i j).symm)⟩

end Check

section Defect

variable [ROps R]

/-- At exact real scalars the symmetry defect is the sup norm (Mathlib's norm of `I × I → ℝ`) of the differences
`A[i, j] - A[j, i]` over all pairs: a pair with neither entry stored contributes `0`, and a pair with one entry
stored is seen from that one. -/
theorem symmetryDefect_eq_norm [Fintype I] [ToReal R] [LawfulROps R] (A : SparseMatrix o R I I) :
    let D : I × I → ℝ := fun ij => toReal (A[ij.1, ij.2]) - toReal (A[ij.2, ij.1])
    toReal A.symmetryDefect = ‖D‖ := by
  unfold symmetryDefect
  exact Internal.toReal_symmetryDefectFold A

/-- The fold of `symmetryDefect`, the evaluation at floats: every stored value `v` at the row `i` and the column `j`
compared with the entry `A[j, i]` across the diagonal through `ROps.max` and `ROps.abs`, from `0`. -/
theorem symmetryDefect_eq_foldStored (A : SparseMatrix o R I I) :
    A.symmetryDefect = A.foldStored 0 fun acc i j v => ROps.max acc (ROps.abs (v - A[j, i])) := by
  unfold symmetryDefect; rfl

end Defect

end Symmetry

end SparseMatrix.Lemmas

end NumLean
