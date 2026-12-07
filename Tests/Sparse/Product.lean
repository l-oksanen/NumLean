/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse
public import NumLean

@[expose] public section

/-! Compile-time tests of the products of `CsrMatrix` and `CscMatrix` with dense tensors. -/

namespace NumLean.Tests.Product

section Csr

variable (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (x : Tensor Float64 (Fin 4)) (y : Tensor Float64 (Fin 2))
  (B : Tensor Float64 (Fin 4 × Fin 3))

example : Tensor Float64 (Fin 2) := A *ᵥ x
example : Tensor Float64 (Fin 4) := y *ᵥ A
example : Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ B

example (i : Fin 2) :
    (A *ᵥ x)[i] = A.foldRow i 0 fun acc j v => acc + v * x[j] :=
  SparseMatrix.Lemmas.getElem_matVecMul_eq_foldRow A x i

end Csr

section Csc

variable (A : CscMatrix Float64 (Fin 2) (Fin 4)) (x : Tensor Float64 (Fin 4)) (y : Tensor Float64 (Fin 2))
  (B : Tensor Float64 (Fin 4 × Fin 3))

example : Tensor Float64 (Fin 2) := A *ᵥ x
example : Tensor Float64 (Fin 4) := y *ᵥ A
example : Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ B

example (j : Fin 4) :
    (y *ᵥ A)[j] = A.foldCol j 0 fun acc i v => acc + v * y[i] :=
  SparseMatrix.Lemmas.getElem_vecMatMul_eq_foldCol y A j

end Csc

-- the index types may be products
example (A : CsrMatrix Float64 (Fin 2 × Fin 3) (Fin 4)) (x : Tensor Float64 (Fin 4)) :
    Tensor Float64 (Fin 2 × Fin 3) := A *ᵥ x

example (A : CscMatrix Float64 (Fin 2) (Fin 4 × Fin 3)) (x : Tensor Float64 (Fin 2)) :
    Tensor Float64 (Fin 4 × Fin 3) := x *ᵥ A

-- the products are one call of the segmented operations of `Tensor.Ragged` on the layout (`toRagged`)
section Segmented

variable (A : CsrMatrix Float64 (Fin 2) (Fin 4)) (C : CscMatrix Float64 (Fin 2) (Fin 4))
  (x : Tensor Float64 (Fin 4)) (y : Tensor Float64 (Fin 2)) (B : Tensor Float64 (Fin 4 × Fin 3))

example : A *ᵥ x =
    (A.layout.toRagged.segmentGatherDot A.pattern.indices (x.reindex (J := Fin 4) rfl)).reindex rfl := by
  show SparseMatrix.matVecMul A x = _
  unfold SparseMatrix.matVecMul; rfl
example : y *ᵥ A =
    (A.layout.toRagged.scatterAddScaled A.pattern.indices (y.reindex (J := Fin 2) rfl)
      (Tensor.replicate 0)).reindex rfl := by
  show SparseMatrix.vecMatMul y A = _
  unfold SparseMatrix.vecMatMul; rfl
example : A *ᵥ B =
    (A.layout.toRagged.segmentGatherRowsDot A.pattern.indices (B.reindex (J := Fin 4 × Fin 3) rfl)).reindex rfl := by
  show SparseMatrix.matMul A B = _
  unfold SparseMatrix.matMul; rfl
example : C *ᵥ x =
    (C.layout.toRagged.scatterAddScaled C.pattern.indices (x.reindex (J := Fin 4) rfl)
      (Tensor.replicate 0)).reindex rfl := by
  show SparseMatrix.matVecMul C x = _
  unfold SparseMatrix.matVecMul; rfl
example : y *ᵥ C =
    (C.layout.toRagged.segmentGatherDot C.pattern.indices (y.reindex (J := Fin 2) rfl)).reindex rfl := by
  show SparseMatrix.vecMatMul y C = _
  unfold SparseMatrix.vecMatMul; rfl
example : C *ᵥ B =
    (C.layout.toRagged.scatterAddScaledRows C.pattern.indices (B.reindex (J := Fin 4 × Fin 3) rfl)
      (Tensor.replicate 0)).reindex rfl := by
  show SparseMatrix.matMul C B = _
  unfold SparseMatrix.matMul; rfl

end Segmented

-- the sums over a commutative ring, the headline laws of the products
section Sums

variable (A : CsrMatrix ℝ (Fin 2) (Fin 4)) (x : Tensor ℝ (Fin 4)) (y : Tensor ℝ (Fin 2))
  (B : Tensor ℝ (Fin 4 × Fin 3))

example (i : Fin 2) : (A *ᵥ x)[i] = ∑ j : Fin 4, A[i, j] * x[j] := SparseMatrix.Lemmas.getElem_matVecMul A x i
example (j : Fin 4) : (y *ᵥ A)[j] = ∑ i : Fin 2, y[i] * A[i, j] := SparseMatrix.Lemmas.getElem_vecMatMul y A j
example (i : Fin 2) (l : Fin 3) : (A *ᵥ B)[i, l] = ∑ j : Fin 4, A[i, j] * B[j, l] :=
  SparseMatrix.Lemmas.getElem_matMul A B i l

variable (C : CscMatrix ℝ (Fin 2) (Fin 4))

example (i : Fin 2) : (C *ᵥ x)[i] = ∑ j : Fin 4, C[i, j] * x[j] := SparseMatrix.Lemmas.getElem_matVecMul C x i
example (j : Fin 4) : (y *ᵥ C)[j] = ∑ i : Fin 2, y[i] * C[i, j] := SparseMatrix.Lemmas.getElem_vecMatMul y C j
example (i : Fin 2) (l : Fin 3) : (C *ᵥ B)[i, l] = ∑ j : Fin 4, C[i, j] * B[j, l] :=
  SparseMatrix.Lemmas.getElem_matMul C B i l

-- the folds, which fix the order of the additions, for every scalar type
example (i : Fin 2) :
    (A *ᵥ x)[i] = A.foldRow i 0 fun acc j v => acc + v * x[j] :=
  SparseMatrix.Lemmas.getElem_matVecMul_eq_foldRow A x i
example (j : Fin 4) :
    (y *ᵥ A)[j] = A.foldCol j 0 fun acc i v => acc + v * y[i] :=
  SparseMatrix.Lemmas.getElem_vecMatMul_eq_foldCol y A j
example (i : Fin 2) (l : Fin 3) :
    (A *ᵥ B)[i, l] = A.foldRow i 0 fun acc j v => acc + v * B[j, l] :=
  SparseMatrix.Lemmas.getElem_matMul_eq_foldRow A B i l
example (i : Fin 2) :
    (C *ᵥ x)[i] = C.foldRow i 0 fun acc j v => acc + v * x[j] :=
  SparseMatrix.Lemmas.getElem_matVecMul_eq_foldRow C x i
example (j : Fin 4) :
    (y *ᵥ C)[j] = C.foldCol j 0 fun acc i v => acc + v * y[i] :=
  SparseMatrix.Lemmas.getElem_vecMatMul_eq_foldCol y C j
example (i : Fin 2) (l : Fin 3) :
    (C *ᵥ B)[i, l] = C.foldRow i 0 fun acc j v => acc + v * B[j, l] :=
  SparseMatrix.Lemmas.getElem_matMul_eq_foldRow C B i l

end Sums

end NumLean.Tests.Product
