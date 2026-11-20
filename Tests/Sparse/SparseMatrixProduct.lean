module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of the products of `CsrMatrix` and `CscMatrix` with dense tensors. -/

namespace NumLean.Tests.SparseMatrixProduct

section Csr

variable (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (x : Tensor Float64 (Fin 4)) (y : Tensor Float64 (Fin 2))
  (B : Tensor Float64 (Fin 4 × Fin 3))

example : Tensor Float64 (Fin 2) := A *ᵥ x
example : Tensor Float64 (Fin 4) := y *ᵥ A
example : Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ B

example (i : Fin 2) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : Fin 4)] :=
  CsrMatrix.Lemmas.getElem_matVecMul_eq_foldSegment A x i

end Csr

section Csc

variable (A : CscMatrix Float64 (Fin 2) (Fin 4)) (x : Tensor Float64 (Fin 4)) (y : Tensor Float64 (Fin 2))
  (B : Tensor Float64 (Fin 4 × Fin 3))

example : Tensor Float64 (Fin 2) := A *ᵥ x
example : Tensor Float64 (Fin 4) := y *ᵥ A
example : Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ B

example (j : Fin 4) :
    (y *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * y[(fromFin i : Fin 2)] :=
  CscMatrix.Lemmas.getElem_vecMatMul_eq_foldSegment y A j

end Csc

-- the index types may be products
example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (x : Tensor Float64 (Fin 4)) :
    Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ x

example (A : CscMatrix Float64 (Fin 2) (Fin 4 × Fin 3)) (x : Tensor Float64 (Fin 2)) :
    Tensor Float64 (Fin 4 × Fin 3) := x *ᵥ A

-- the definitions are the folds; compiled code runs the kernels
example : @CsrMatrix.matVecMul = @CsrMatrix.matVecMulImpl := CsrMatrix.Lemmas.matVecMul_eq_matVecMulImpl
example : @CsrMatrix.vecMatMul = @CsrMatrix.vecMatMulImpl := CsrMatrix.Lemmas.vecMatMul_eq_vecMatMulImpl
example : @CsrMatrix.matMul = @CsrMatrix.matMulImpl := CsrMatrix.Lemmas.matMul_eq_matMulImpl
example : @CscMatrix.matVecMul = @CscMatrix.matVecMulImpl := CscMatrix.Lemmas.matVecMul_eq_matVecMulImpl
example : @CscMatrix.vecMatMul = @CscMatrix.vecMatMulImpl := CscMatrix.Lemmas.vecMatMul_eq_vecMatMulImpl
example : @CscMatrix.matMul = @CscMatrix.matMulImpl := CscMatrix.Lemmas.matMul_eq_matMulImpl

-- the sums over a commutative ring, the headline laws of the products
section Sums

variable (A : CsrMatrix ℝ (Fin 2) (Fin 4)) (x : Tensor ℝ (Fin 4)) (y : Tensor ℝ (Fin 2))
  (B : Tensor ℝ (Fin 4 × Fin 3))

example (i : Fin 2) : (A *ᵥ x)[i] = ∑ j : Fin 4, A[i, j] * x[j] := CsrMatrix.Lemmas.getElem_matVecMul A x i
example (j : Fin 4) : (y *ᵥ A)[j] = ∑ i : Fin 2, y[i] * A[i, j] := CsrMatrix.Lemmas.getElem_vecMatMul y A j
example (i : Fin 2) (l : Fin 3) : (A *ᵥ B)[i, l] = ∑ j : Fin 4, A[i, j] * B[j, l] :=
  CsrMatrix.Lemmas.getElem_matMul A B i l

variable (C : CscMatrix ℝ (Fin 2) (Fin 4))

example (i : Fin 2) : (C *ᵥ x)[i] = ∑ j : Fin 4, C[i, j] * x[j] := CscMatrix.Lemmas.getElem_matVecMul C x i
example (j : Fin 4) : (y *ᵥ C)[j] = ∑ i : Fin 2, y[i] * C[i, j] := CscMatrix.Lemmas.getElem_vecMatMul y C j
example (i : Fin 2) (l : Fin 3) : (C *ᵥ B)[i, l] = ∑ j : Fin 4, C[i, j] * B[j, l] :=
  CscMatrix.Lemmas.getElem_matMul C B i l

-- the folds, which fix the order of the additions, for every scalar type
example (i : Fin 2) :
    (A *ᵥ x)[i] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : Fin 4)] :=
  CsrMatrix.Lemmas.getElem_matVecMul_eq_foldSegment A x i
example (j : Fin 4) :
    (y *ᵥ A)[j] = A.layout.foldInner (toFin j) 0 fun acc i v => acc + v * y[(fromFin i : Fin 2)] :=
  CsrMatrix.Lemmas.getElem_vecMatMul_eq_foldInner y A j
example (i : Fin 2) (l : Fin 3) :
    (A *ᵥ B)[i, l] = A.layout.foldSegment (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : Fin 4), l] :=
  CsrMatrix.Lemmas.getElem_matMul_eq_foldSegment A B i l
example (i : Fin 2) :
    (C *ᵥ x)[i] = C.layout.foldInner (toFin i) 0 fun acc j v => acc + v * x[(fromFin j : Fin 4)] :=
  CscMatrix.Lemmas.getElem_matVecMul_eq_foldInner C x i
example (j : Fin 4) :
    (y *ᵥ C)[j] = C.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * y[(fromFin i : Fin 2)] :=
  CscMatrix.Lemmas.getElem_vecMatMul_eq_foldSegment y C j
example (i : Fin 2) (l : Fin 3) :
    (C *ᵥ B)[i, l] = C.layout.foldInner (toFin i) 0 fun acc j v => acc + v * B[(fromFin j : Fin 4), l] :=
  CscMatrix.Lemmas.getElem_matMul_eq_foldInner C B i l

end Sums

end NumLean.Tests.SparseMatrixProduct
