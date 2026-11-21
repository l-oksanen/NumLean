module

public import NumLean.Sparse.Operations
public import NumLean.Sparse.CsrMatrixLemmas
public import NumLean.Sparse.CscMatrixLemmas
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Scalar.ROpsLemmas

/-!
# Operations on sparse matrices: lemmas

The laws of `Sparse/Operations.lean`, in `CsrMatrix.Lemmas` and `CscMatrix.Lemmas`, in the four sections of that file:

* **Conversions between CSR and CSC.** `transpose` moves no data: `getElem_transpose`, `transpose_transpose`,
  `getElem_toDense_transpose` (for every `X`) and `toDense_transpose` (with `Tensor.transpose`, for scalar entries);
  `getElem_toCsc`, `getElem_toCsr`, `toDense_toCsc`, `toDense_toCsr`: the conversions keep the entries and the dense
  matrix; `ofDense_eq_toCsc`, `toDense_ofDense`; and `CscMatrix.Lemmas.toCoo_eq_transpose`, `ofCoo_eq_transpose`,
  `toDense_toCoo`.
* **The diagonal.** `getElem_diagonal : A.diagonal[i] = A[i, i]`, exact for every `X`, and
  `getElem_diagonal_eq_toDense`.
* **Submatrices.** `getElem_submatrix`, `getElem_toDense_submatrix`, `transpose_submatrix`, and for the checked form
  `submatrix?_eq_some`, `submatrix?_eq_none`.
* **Symmetry.** `isSymmetric_eq_true_iff`, `symmetryDefect_eq_norm`, then the folds `isSymmetric_eq_foldStored` and
  `symmetryDefect_eq_foldStored`, then `isSymmetric_iff_toDense` and `isSymmetric_transpose`.
-/

@[expose] public section

namespace NumLean

universe u v w

/-! ## Conversions between CSR and CSC

The laws of `transpose`, `toCsc` and `toCsr`.
-/

section Convert

variable {X : Type u} {I : Type v} {J : Type w} {Ks : Type} {K : Type} {nX nI nJ : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]
  [IndexType J nJ]

namespace CsrMatrix.Lemmas

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : CsrMatrix X I J) : A.transpose.nnz = A.nnz := rfl

/-- The transpose has the same pattern, with the columns as the segments. -/
theorem pattern_transpose (A : CsrMatrix X I J) : A.transpose.pattern = A.pattern := rfl

/-- The CSC conversion is the layout compressed by the column index. -/
theorem layout_toCsc [Zero X] (A : CsrMatrix X I J) : A.toCsc.layout = A.layout.compressByInner :=
  rfl

/-- The CSC conversion has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsc [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    A.toCsc[i, j] = A[i, j] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin i) (toFin j)

theorem getElem_transpose [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    A.transpose[j, i] = A[i, j] := rfl

@[simp] theorem transpose_layout (A : CsrMatrix X I J) : A.transpose.layout = A.layout := rfl

@[simp] theorem transpose_transpose (A : CsrMatrix X I J) : A.transpose.transpose = A := rfl

/-- The dense matrix of the transpose: entry `(j, i)` is entry `(i, j)`. For every `X`. -/
theorem getElem_toDense_transpose [Zero X] (A : CsrMatrix X I J) (i : I) (j : J) :
    (CscMatrix.toDense A.transpose)[j, i] = (toDense A)[i, j] := by
  rw [CscMatrix.Lemmas.getElem_toDense, getElem_toDense, getElem_transpose]

/-- The conversion keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsc [Zero X] (A : CsrMatrix X I J) : CscMatrix.toDense A.toCsc = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [CscMatrix.Lemmas.getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_compressByInner A.layout (toFin i) (toFin j)

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

/-- The transpose has the same number of stored entries. -/
@[simp] theorem nnz_transpose (A : CscMatrix X I J) : A.transpose.nnz = A.nnz := rfl

/-- The CSR conversion is the layout compressed by the row index. -/
theorem layout_toCsr [Zero X] (A : CscMatrix X I J) : A.toCsr.layout = A.layout.compressByInner :=
  rfl

/-- The CSR conversion has the entries of `A`, for every `X`. -/
@[simp] theorem getElem_toCsr [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    A.toCsr[i, j] = A[i, j] :=
  CompressedLayout.Lemmas.get_compressByInner A.layout (toFin j) (toFin i)

theorem ofDense_eq_toCsc [Zero X] [BEq X] (x : X^[I, J]) :
    ofDense x = (CsrMatrix.ofDense x).toCsc := rfl

@[simp] theorem getElem_transpose [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    A.transpose[j, i] = A[i, j] := rfl

@[simp] theorem transpose_layout (A : CscMatrix X I J) : A.transpose.layout = A.layout := rfl

@[simp] theorem transpose_transpose (A : CscMatrix X I J) : A.transpose.transpose = A := rfl

/-- `ofCoo` is the transpose of the CSR matrix of the entries with swapped positions. -/
theorem ofCoo_eq_transpose [Zero X] [Add X] (x : CooTensor X (I × J)) :
    ofCoo x = (CsrMatrix.ofCoo x.transpose).transpose := rfl

/-- The dense matrix of the transpose: entry `(j, i)` is entry `(i, j)`. For every `X`. -/
theorem getElem_toDense_transpose [Zero X] (A : CscMatrix X I J) (i : I) (j : J) :
    (CsrMatrix.toDense A.transpose)[j, i] = (toDense A)[i, j] := by
  rw [CsrMatrix.Lemmas.getElem_toDense, getElem_toDense, getElem_transpose]

/-- The COO tensor of a CSC matrix is `CooTensor.transpose` of the COO tensor of its transpose. -/
theorem toCoo_eq_transpose (A : CscMatrix X I J) : A.toCoo = A.transpose.toCoo.transpose := rfl

section Lawful

variable [Zero X] [Add X] [RingOps K] [LawfulRingOps K] [HasFlatRepr.LawfulZero X Ks]
  [HasFlatRepr.LawfulAdd X Ks]

/-- The dense tensor of `toCoo A` is the dense matrix of `A`. The `toDense` of a COO tensor adds each entry
to `0`, so this needs `0 + a = a`, given by the flat laws; at `Float64` a stored `-0.0` reads back as
`0.0 + -0.0 = 0.0`, so the round trip is exact up to the laws only. It is `CsrMatrix.Lemmas.toDense_toCoo` of the
transpose, with the positions swapped (`CooTensor.Lemmas.getElem_toDense_transpose`). -/
theorem toDense_toCoo (A : CscMatrix X I J) : CooTensor.toDense A.toCoo = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [toCoo_eq_transpose, CooTensor.Lemmas.getElem_toDense_transpose,
      CsrMatrix.Lemmas.toDense_toCoo A.transpose, getElem_toDense_transpose]

end Lawful

section Convert

variable [Zero X]

/-- The conversion keeps the dense matrix: exact, for every `X`. -/
theorem toDense_toCsr (A : CscMatrix X I J) : CsrMatrix.toDense A.toCsr = toDense A :=
  Tensor.Lemmas.ext fun ij => by
    obtain ⟨i, j⟩ := ij
    rw [CsrMatrix.Lemmas.getElem_toDense, getElem_toDense]
    exact CompressedLayout.Lemmas.get_compressByInner A.layout (toFin j) (toFin i)

/-- Storing the entries of `x` that are not `0` and reading them back gives `x`, when `==` is lawful. -/
theorem toDense_ofDense [BEq X] [LawfulBEq X] (x : X^[I, J]) : toDense (ofDense x) = x :=
  (CsrMatrix.Lemmas.toDense_toCsc _).trans (CsrMatrix.Lemmas.toDense_ofDense x)

end Convert

end CscMatrix.Lemmas

/-! ### `toDense` of the transpose is the transpose of `toDense`

`Tensor.transpose` takes scalar entries (`[ArrayType Rs R] [HasDefaultFlatRepr R Rs]`), so these two
statements are for a scalar entry type `R`; a matrix of blocks has `getElem_toDense_transpose` only. -/

section Scalar

variable {R : Type} {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R]
  {I : Type v} {J : Type w} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- The dense matrix of the transpose is the transpose of the dense matrix, for scalar entries. -/
theorem CsrMatrix.Lemmas.toDense_transpose (A : CsrMatrix R I J) :
    CscMatrix.toDense A.transpose = (CsrMatrix.toDense A).transpose :=
  Tensor.Lemmas.ext fun ji => by
    obtain ⟨j, i⟩ := ji
    rw [Tensor.Lemmas.getElem_transpose, CsrMatrix.Lemmas.getElem_toDense_transpose]

/-- The dense matrix of the transpose is the transpose of the dense matrix, for scalar entries. -/
theorem CscMatrix.Lemmas.toDense_transpose (A : CscMatrix R I J) :
    CsrMatrix.toDense A.transpose = (CscMatrix.toDense A).transpose :=
  Tensor.Lemmas.ext fun ji => by
    obtain ⟨j, i⟩ := ji
    rw [Tensor.Lemmas.getElem_transpose, CscMatrix.Lemmas.getElem_toDense_transpose]

end Scalar

end Convert

/-! ## The diagonal

The laws of `diagonal`.
-/

section Diagonal

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI] [Zero X]

namespace CsrMatrix.Lemmas

/-- Entry `i` of the diagonal of `A` is `A[i, i]`. Exact for every `X`. -/
theorem getElem_diagonal (A : CsrMatrix X I I) (i : I) : A.diagonal[i] = A[i, i] := by
  rw [diagonal]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `i` of the diagonal of `A` is the diagonal entry of the dense matrix. -/
theorem getElem_diagonal_eq_toDense (A : CsrMatrix X I I) (i : I) :
    A.diagonal[i] = (toDense A)[i, i] := by
  rw [getElem_diagonal, getElem_toDense]

end CsrMatrix.Lemmas

namespace CscMatrix.Lemmas

/-- Entry `i` of the diagonal of `A` is `A[i, i]`. Exact for every `X`. -/
theorem getElem_diagonal (A : CscMatrix X I I) (i : I) : A.diagonal[i] = A[i, i] := by
  rw [diagonal]
  exact Tensor.Lemmas.getElem_ofFn _ i

/-- Entry `i` of the diagonal of `A` is the diagonal entry of the dense matrix. -/
theorem getElem_diagonal_eq_toDense (A : CscMatrix X I I) (i : I) :
    A.diagonal[i] = (toDense A)[i, i] := by
  rw [getElem_diagonal, getElem_toDense]

end CscMatrix.Lemmas

end Diagonal

/-! ## Submatrices

The laws of `submatrix` and `submatrix?`.
-/

section Submatrix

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
    A.submatrix? rows cols = some (A.submatrix ⟨k, ⟨rows, hrb⟩, hr⟩ ⟨l, ⟨cols, hcb⟩, hc⟩) := by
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
    A.submatrix? rows cols = some (A.submatrix ⟨k, ⟨rows, hrb⟩, hr⟩ ⟨l, ⟨cols, hcb⟩, hc⟩) := by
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

end Submatrix

/-! ## Symmetry

The laws of `IsSymmetric`, `isSymmetric` and `symmetryDefect`.
-/

section Symmetry

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]

namespace CsrMatrix

section Check

variable [Zero R]

/-- The check is `true` iff the matrix is symmetric, for a lawful `==`. -/
theorem Lemmas.isSymmetric_eq_true_iff [BEq R] [LawfulBEq R] (A : CsrMatrix R I I) :
    A.isSymmetric = true ↔ A.IsSymmetric := by
  unfold isSymmetric
  exact Internal.foldStored_mirror_iff A

end Check

/-- At exact real scalars the symmetry defect is the sup norm (Mathlib's norm of `I × I → ℝ`) of the differences
`A[i, j] - A[j, i]` over all pairs: a pair with neither entry stored contributes `0`, and a pair with one entry
stored is seen from that one. -/
theorem Lemmas.symmetryDefect_eq_norm [Fintype I] [ROps R] [ToReal R] [LawfulROps R] (A : CsrMatrix R I I) :
    let D : I × I → ℝ := fun ij => toReal (A[ij.1, ij.2]) - toReal (A[ij.2, ij.1])
    toReal A.symmetryDefect = ‖D‖ := by
  unfold symmetryDefect
  exact Internal.toReal_symmetryDefectFold A

/-! ### The evaluation at floats -/

/-- The fold of `isSymmetric`, the evaluation at floats: every stored value `v` at the row `i` and the column `j` compared with the entry `A[j, i]` across the diagonal with `==` (so a `NaN` gives `false`, and
`-0.0 == 0.0` is `true`). -/
theorem Lemmas.isSymmetric_eq_foldStored [Zero R] [BEq R] (A : CsrMatrix R I I) :
    A.isSymmetric = A.layout.foldStored true fun acc i j v => acc && v == A[(fromFin j : I), (fromFin i : I)] := by
  unfold isSymmetric; rfl

/-- The fold of `symmetryDefect`, the evaluation at floats: every stored value `v` at the row `i` and the column `j` compared with the entry `A[j, i]` across the diagonal through `ROps.max` and `ROps.abs`,
from `0`. -/
theorem Lemmas.symmetryDefect_eq_foldStored [ROps R] (A : CsrMatrix R I I) :
    A.symmetryDefect = A.layout.foldStored 0 fun acc i j v =>
      ROps.max acc (ROps.abs (v - A[(fromFin j : I), (fromFin i : I)])) := by
  unfold symmetryDefect; rfl

/-! ### The dense matrix and the transpose -/

section Dense

variable [Zero R]

/-- `A` is symmetric iff the dense matrix of its transpose is the dense matrix of `A`. -/
theorem Lemmas.isSymmetric_iff_toDense (A : CsrMatrix R I I) :
    A.IsSymmetric ↔ CscMatrix.toDense A.transpose = toDense A := by
  refine ⟨fun h => Tensor.Lemmas.ext fun ij => ?_, fun h i j => ?_⟩
  · obtain ⟨i, j⟩ := ij
    simp only [Lemmas.getElem_toDense_transpose, Lemmas.getElem_toDense]
    exact (h i j).symm
  · have := congrArg (fun T => T[(j, i)]) h
    simp only [Lemmas.getElem_toDense_transpose, Lemmas.getElem_toDense] at this
    exact this

/-- The transpose of `A` is symmetric iff `A` is. -/
theorem Lemmas.isSymmetric_transpose (A : CsrMatrix R I I) : A.transpose.IsSymmetric ↔ A.IsSymmetric :=
  ⟨fun h i j => h j i, fun h i j => h j i⟩

end Dense

end CsrMatrix

namespace CscMatrix

section Check

variable [Zero R]

/-- The check is `true` iff the matrix is symmetric, for a lawful `==`. -/
theorem Lemmas.isSymmetric_eq_true_iff [BEq R] [LawfulBEq R] (A : CscMatrix R I I) :
    A.isSymmetric = true ↔ A.IsSymmetric := by
  unfold isSymmetric
  exact Internal.foldStored_mirror_iff A

end Check

/-- At exact real scalars the symmetry defect is the sup norm (Mathlib's norm of `I × I → ℝ`) of the differences
`A[i, j] - A[j, i]` over all pairs: a pair with neither entry stored contributes `0`, and a pair with one entry
stored is seen from that one. -/
theorem Lemmas.symmetryDefect_eq_norm [Fintype I] [ROps R] [ToReal R] [LawfulROps R] (A : CscMatrix R I I) :
    let D : I × I → ℝ := fun ij => toReal (A[ij.1, ij.2]) - toReal (A[ij.2, ij.1])
    toReal A.symmetryDefect = ‖D‖ := by
  unfold symmetryDefect
  exact Internal.toReal_symmetryDefectFold A

/-! ### The evaluation at floats -/

/-- The fold of `isSymmetric`, the evaluation at floats: every stored value `v` at the column `o` and the row `n` (the entry `A[n, o]`) compared with the entry `A[o, n]` across the diagonal with `==` (so a `NaN` gives `false`, and
`-0.0 == 0.0` is `true`). -/
theorem Lemmas.isSymmetric_eq_foldStored [Zero R] [BEq R] (A : CscMatrix R I I) :
    A.isSymmetric = A.layout.foldStored true fun acc o n v => acc && v == A[(fromFin o : I), (fromFin n : I)] := by
  unfold isSymmetric; rfl

/-- The fold of `symmetryDefect`, the evaluation at floats: every stored value `v` at the column `o` and the row `n` (the entry `A[n, o]`) compared with the entry `A[o, n]` across the diagonal through `ROps.max` and `ROps.abs`,
from `0`. -/
theorem Lemmas.symmetryDefect_eq_foldStored [ROps R] (A : CscMatrix R I I) :
    A.symmetryDefect = A.layout.foldStored 0 fun acc o n v =>
      ROps.max acc (ROps.abs (v - A[(fromFin o : I), (fromFin n : I)])) := by
  unfold symmetryDefect; rfl

/-! ### The dense matrix and the transpose -/

section Dense

variable [Zero R]

/-- `A` is symmetric iff the dense matrix of its transpose is the dense matrix of `A`. -/
theorem Lemmas.isSymmetric_iff_toDense (A : CscMatrix R I I) :
    A.IsSymmetric ↔ CsrMatrix.toDense A.transpose = toDense A := by
  refine ⟨fun h => Tensor.Lemmas.ext fun ij => ?_, fun h i j => ?_⟩
  · obtain ⟨i, j⟩ := ij
    simp only [Lemmas.getElem_toDense_transpose, Lemmas.getElem_toDense]
    exact (h i j).symm
  · have := congrArg (fun T => T[(j, i)]) h
    simp only [Lemmas.getElem_toDense_transpose, Lemmas.getElem_toDense] at this
    exact this

/-- The transpose of `A` is symmetric iff `A` is. -/
theorem Lemmas.isSymmetric_transpose (A : CscMatrix R I I) : A.transpose.IsSymmetric ↔ A.IsSymmetric :=
  ⟨fun h i j => h j i, fun h i j => h j i⟩

end Dense

end CscMatrix

end Symmetry

end NumLean
