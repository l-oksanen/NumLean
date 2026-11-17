module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of `CscMatrix` and `transpose`. -/

namespace NumLean.CscMatrixTests

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A[i, j] = A.layout.get (toFin j) (toFin i) := rfl

example (A : CscMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (i : Fin 2 × Fin 3) (j : Fin 4) :
    (CscMatrix.toDense A)[i, j] = A[i, j] := CscMatrix.getElem_toDense A i j

-- the transpose moves no data
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) : A.transpose.layout = A.layout := rfl
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) : A.transpose.transpose = A := rfl
example (A : CscMatrix Float64 (Fin 2) (Fin 4)) : A.transpose.transpose = A := rfl

example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A.transpose[j, i] = A[i, j] := CsrMatrix.getElem_transpose A i j

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    A.transpose[j, i] = A[i, j] := CscMatrix.getElem_transpose A i j

-- for every entry type, entrywise
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    (CscMatrix.toDense A.transpose)[j, i] = (CsrMatrix.toDense A)[i, j] :=
  CsrMatrix.getElem_toDense_transpose A i j

-- for scalar entries, with NumLean's `Tensor.transpose`
example (A : CsrMatrix Float64 (Fin 2) (Fin 4)) :
    CscMatrix.toDense A.transpose = (CsrMatrix.toDense A).transpose := CsrMatrix.toDense_transpose A

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) :
    CsrMatrix.toDense A.transpose = (CscMatrix.toDense A).transpose := CscMatrix.toDense_transpose A

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) : A.nnz ≤ 2 * 4 := CscMatrix.nnz_le A

example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (c : Fin 4) (k : Fin A.nnz)
    (h1 : A.pattern.start c ≤ k.1) (h2 : k.1 < A.pattern.stop c) :
    (CscMatrix.toDense A)[((fromFin ⟨A.indices[k], A.pattern.bounded k⟩ : Fin 2), (fromFin c : Fin 4))] =
      A.values[k] :=
  CscMatrix.getElem_toDense_index A c k h1 h2

-- a column as a sparse vector: its entries and its dense vector
example (A : CscMatrix Float64 (Fin 2) (Fin 4)) (i : Fin 2) (j : Fin 4) :
    (A.col j)[i] = A[i, j] := CscMatrix.getElem_col A i j

example (A : CscMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (i : Fin 2 × Fin 3) (j : Fin 4) :
    (SparseVector.toDense (A.col j))[i] = (CscMatrix.toDense A)[i, j] :=
  CscMatrix.getElem_toDense_col A i j

-- the values of a fixed pattern over `ℝ`: the dense matrices of `0`, `a • A`, `-A` and `addSamePattern`
example : CscMatrix.toDense (0 : CscMatrix ℝ (Fin 2) (Fin 4)) = 0 := CscMatrix.toDense_zero

example (a : ℝ) (A : CscMatrix ℝ (Fin 2) (Fin 4)) : CscMatrix.toDense (a • A) = a • CscMatrix.toDense A :=
  CscMatrix.toDense_smul a A

example (A : CscMatrix ℝ (Fin 2) (Fin 4)) : CscMatrix.toDense (-A) = -CscMatrix.toDense A := CscMatrix.toDense_neg A

example (A B : CscMatrix ℝ (Fin 2) (Fin 4)) (h : A.pattern = B.pattern) :
    CscMatrix.toDense (A.addSamePattern B h) = CscMatrix.toDense A + CscMatrix.toDense B :=
  CscMatrix.toDense_addSamePattern A B h

end NumLean.CscMatrixTests
