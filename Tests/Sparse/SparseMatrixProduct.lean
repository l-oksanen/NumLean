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
  CsrMatrix.Lemmas.getElem_matVecMul A x i

end Csr

section Csc

variable (A : CscMatrix Float64 (Fin 2) (Fin 4)) (x : Tensor Float64 (Fin 4)) (y : Tensor Float64 (Fin 2))
  (B : Tensor Float64 (Fin 4 × Fin 3))

example : Tensor Float64 (Fin 2) := A *ᵥ x
example : Tensor Float64 (Fin 4) := y *ᵥ A
example : Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ B

example (j : Fin 4) :
    (y *ᵥ A)[j] = A.layout.foldSegment (toFin j) 0 fun acc i v => acc + v * y[(fromFin i : Fin 2)] :=
  CscMatrix.Lemmas.getElem_vecMatMul y A j

end Csc

-- the index types may be products
example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (x : Tensor Float64 (Fin 4)) :
    Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ x

example (A : CscMatrix Float64 (Fin 2) (Fin 4 × Fin 3)) (x : Tensor Float64 (Fin 2)) :
    Tensor Float64 (Fin 4 × Fin 3) := x *ᵥ A

end NumLean.Tests.SparseMatrixProduct
