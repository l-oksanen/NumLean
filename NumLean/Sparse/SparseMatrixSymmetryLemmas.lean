module

public import NumLean.Sparse.SparseMatrixSymmetry
public import NumLean.Sparse.CsrCscConversionLemmas
public import NumLean.Scalar.ROpsLemmas

/-!
# Symmetry of a sparse matrix: lemmas

For a square `CsrMatrix R I I` or `CscMatrix R I I`, in this order for each format:

1. `isSymmetric_eq_true_iff`: the check `isSymmetric` is `true` iff `A.IsSymmetric`, for a lawful `==`;
2. `symmetryDefect_eq_norm`: at exact real scalars (`LawfulROps`), `toReal A.symmetryDefect` is the sup norm of
   `D (i, j) = toReal A[i, j] - toReal A[j, i]` over all pairs;
3. the folds over the stored entries, the evaluation at floats: `isSymmetric_eq_foldStored`,
   `symmetryDefect_eq_foldStored`;
4. `isSymmetric_iff_toDense` (with the dense matrix of the transpose) and `isSymmetric_transpose`.
-/

@[expose] public section

namespace NumLean

universe v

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
theorem Lemmas.symmetryDefect_eq_norm [ROps R] [ToReal R] [LawfulROps R] (A : CsrMatrix R I I) :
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
theorem Lemmas.symmetryDefect_eq_norm [ROps R] [ToReal R] [LawfulROps R] (A : CscMatrix R I I) :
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

end NumLean
