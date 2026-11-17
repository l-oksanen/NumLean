module

public import NumLean.SmallTensor.Equiv

/-!
# Exact laws of the `SmallTensor` contractions

The contractions of `LinAlg.lean` (`dot`, `matVecMul`, `matMul`, `trace`, `ddot`) at a `CommRing`:
their sum forms, and their images under `vecEquiv` and `matrixEquiv` of `Equiv.lean` as Mathlib's
`⬝ᵥ`, `*ᵥ`, `*` and `Matrix.trace`. They cannot be applied at `Float64`, which has no `CommRing`
instance; the componentwise laws that hold at floats are the `getElem_*` laws of `Ops.lean` and
`LinAlg.lean`. The file serves `LinAlg.lean` and `Equiv.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}
  {m n k : Nat}

section Exact

variable [CommRing R]

theorem dot_eq_sum (x y : SmallTensor R h(n)) :
    x.dot y = ∑ i : Fin n, x[i] * y[i] := by
  simp [dot]

theorem dot_eq_dotProduct (x y : SmallTensor R h(n)) : x.dot y = vecEquiv x ⬝ᵥ vecEquiv y := by
  simp [dot_eq_sum, dotProduct]

theorem getElem_matVecMul_eq_sum (A : SmallTensor R h(m, n)) (v : SmallTensor R h(n)) (i : ℕ)
    (hi : i < m) : (A.matVecMul v)[i] = ∑ j : Fin n, A[i, (j : ℕ)] * v[(j : ℕ)] :=
  (getElem_matVecMul A v i hi).trans (unrolledSum_eq_sum _)

theorem matrixEquiv_mulVec (A : SmallTensor R h(m, n)) (v : SmallTensor R h(n)) :
    vecEquiv (A.matVecMul v) = matrixEquiv A *ᵥ vecEquiv v :=
  funext fun i => getElem_matVecMul_eq_sum A v i i.2

/-- The product of the zero block with a small vector is `0`. -/
theorem matVecMul_zero_left (y : SmallTensor R h(n)) : (0 : SmallTensor R h(m, n)).matVecMul y = 0 :=
  vecEquiv.injective (by
    rw [matrixEquiv_mulVec, map_zero, Matrix.zero_mulVec, map_zero])

/-- The product of the transposed zero block with a small vector is `0`. -/
theorem transpose_matVecMul_zero_left (y : SmallTensor R h(m)) :
    (transpose (0 : SmallTensor R h(m, n))).matVecMul y = 0 :=
  vecEquiv.injective (by
    rw [matrixEquiv_mulVec, matrixEquiv_transpose, map_zero, Matrix.transpose_zero,
      Matrix.zero_mulVec, map_zero])

theorem getElem_matMul_eq_sum (A : SmallTensor R h(m, k)) (B : SmallTensor R h(k, n)) (i j : ℕ)
    (hi : i < m) (hj : j < n) :
    (A.matMul B)[i, j] = ∑ l : Fin k, A[i, (l : ℕ)] * B[(l : ℕ), j] :=
  (getElem_matMul A B i j hi hj).trans (unrolledSum_eq_sum _)

theorem matrixEquiv_mul (A : SmallTensor R h(m, k)) (B : SmallTensor R h(k, n)) :
    matrixEquiv (A.matMul B) = matrixEquiv A * matrixEquiv B :=
  Matrix.ext fun i j => getElem_matMul_eq_sum A B i j i.2 j.2

theorem trace_eq_trace (A : SmallTensor R h(n, n)) : A.trace = (matrixEquiv A).trace := by
  simp [trace, Matrix.trace]

theorem ddot_eq_sum (A B : SmallTensor R h(m, n)) :
    A.ddot B = ∑ i : Fin m, ∑ j : Fin n, A[i, j] * B[i, j] := by
  simp [ddot]

theorem ddot_eq_trace (A B : SmallTensor R h(m, n)) :
    A.ddot B = ((matrixEquiv A)ᵀ * matrixEquiv B).trace := by
  rw [ddot_eq_sum, Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply]

end Exact

end SmallTensor

end NumLean
