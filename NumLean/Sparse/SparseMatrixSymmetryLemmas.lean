module

public import NumLean.Sparse.SparseMatrixSymmetry
public import NumLean.Sparse.CsrCscConversionLemmas

/-!
# Symmetry of a sparse matrix: lemmas

`A.IsSymmetric` for a square `CsrMatrix` or `CscMatrix` with scalar entries, in terms of the dense matrix and
of the transpose:

* `isSymmetric_iff_toDense`: `A` is symmetric iff the dense matrix of its transpose is the dense matrix of `A`
  (`CsrMatrix.Lemmas.isSymmetric_iff_toDense` with `CscMatrix.toDense A.transpose`, and the same the other way round);
* `isSymmetric_transpose`: `A.transpose` is symmetric iff `A` is.

The decision of `A.IsSymmetric` by the check `isSymmetric` is in `SparseMatrixSymmetry.lean`
(`isSymmetric_eq_true_iff`, the `Decidable` instance).
-/

@[expose] public section

namespace NumLean

universe v

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {I : Type v} {nI : Nat} [IndexType I nI]
  [Zero R]

namespace CsrMatrix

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

end CsrMatrix

namespace CscMatrix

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

end CscMatrix

end NumLean
