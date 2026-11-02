module

public import NumLean.Data.STensor.LinAlg
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# The Mathlib images of `STensor`, and the exact contraction laws

`STensor.toVec x : Fin n → R` and `STensor.toMatrix A : Matrix (Fin m) (Fin n) R` are the Mathlib
images of the small vectors and matrices, generic in `[STensorOps R Rs]` and the scalar: the
components `x[i]` and `A[i, j]`.

* The elementwise laws (`toVec_add`, `toMatrix_smul`, `toMatrix_transpose`, `toMatrix_outer`, …)
  need only the scalar operation they mention, so they hold for floats too.
* The exact laws of the contractions (`dot_eq_dotProduct`, `toVec_matVecMul`, `toMatrix_matMul`,
  `trace_eq_trace`, `ddot_eq_trace`, and the sum forms `getElem_matVecMul_eq_sum`, `getElem_matMul_eq_sum`) are stated under
  `[CommRing R]`: `unrolledSum_eq_sum` turns the unrolled sum into `∑` there. They cannot be applied
  at `Float64`, which has no `CommRing` instance.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open scoped Matrix

namespace STensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {m n k : Nat}

/-- The vector `x` as a function `Fin n → R`. -/
def toVec (x : STensor R h(n)) : Fin n → R := fun i => x[i]

/-- The matrix `A` as a Mathlib matrix. -/
def toMatrix (A : STensor R h(m, n)) : Matrix (Fin m) (Fin n) R := Matrix.of fun i j => A[i, j]

@[simp] theorem toVec_apply (x : STensor R h(n)) (i : Fin n) : x.toVec i = x[(i : ℕ)] := rfl

@[simp] theorem toMatrix_apply (A : STensor R h(m, n)) (i : Fin m) (j : Fin n) :
    A.toMatrix i j = A[(i : ℕ), (j : ℕ)] := rfl

theorem toVec_injective : Function.Injective (toVec : STensor R h(n) → Fin n → R) := by
  intro x y h
  ext i
  obtain ⟨v, hi⟩ := i
  cases v with
  | leaf i => exact congrFun h ⟨i, hi⟩

theorem toMatrix_injective : Function.Injective (toMatrix : STensor R h(m, n) → Matrix _ _ R) := by
  intro A B h
  ext ij
  obtain ⟨v, hij⟩ := ij
  cases v with
  | prod a b =>
    cases a with
    | leaf i =>
      cases b with
      | leaf j => exact congrFun (congrFun h ⟨i, hij.1⟩) ⟨j, hij.2⟩

/-! ### Elementwise laws -/

section Elementwise

theorem toVec_add [Add R] (x y : STensor R h(n)) : (x + y).toVec = x.toVec + y.toVec :=
  funext fun i => by simp

theorem toVec_sub [Sub R] (x y : STensor R h(n)) : (x - y).toVec = x.toVec - y.toVec :=
  funext fun i => by simp

theorem toVec_neg [Neg R] (x : STensor R h(n)) : (-x).toVec = -x.toVec :=
  funext fun i => by simp

theorem toVec_smul [Mul R] (a : R) (x : STensor R h(n)) : (a • x).toVec = a • x.toVec :=
  funext fun i => by simp

theorem toVec_zero [Zero R] : (0 : STensor R h(n)).toVec = 0 :=
  funext fun i => by simp

theorem toMatrix_add [Add R] (A B : STensor R h(m, n)) :
    (A + B).toMatrix = A.toMatrix + B.toMatrix :=
  Matrix.ext fun i j => by simp

theorem toMatrix_sub [Sub R] (A B : STensor R h(m, n)) :
    (A - B).toMatrix = A.toMatrix - B.toMatrix :=
  Matrix.ext fun i j => by simp

theorem toMatrix_neg [Neg R] (A : STensor R h(m, n)) : (-A).toMatrix = -A.toMatrix :=
  Matrix.ext fun i j => by simp

theorem toMatrix_smul [Mul R] (a : R) (A : STensor R h(m, n)) :
    (a • A).toMatrix = a • A.toMatrix :=
  Matrix.ext fun i j => by simp

theorem toMatrix_zero [Zero R] : (0 : STensor R h(m, n)).toMatrix = 0 :=
  Matrix.ext fun i j => by simp

theorem toMatrix_transpose (A : STensor R h(m, n)) : (transpose A).toMatrix = A.toMatrixᵀ :=
  Matrix.ext fun i j => getElem_transpose A i j i.2 j.2

theorem toMatrix_outer [Mul R] (u : STensor R h(m)) (v : STensor R h(n)) :
    (outer u v).toMatrix = Matrix.vecMulVec u.toVec v.toVec :=
  Matrix.ext fun i j => (getElem_outer u v i j i.2 j.2).trans (Matrix.vecMulVec_apply ..).symm

end Elementwise

/-! ### Exact laws -/

section Exact

variable [CommRing R]

theorem dot_eq_sum (x y : STensor R h(n)) :
    x.dot y = ∑ i : Fin n, x[i] * y[i] := by
  simp [dot]

theorem dot_eq_dotProduct (x y : STensor R h(n)) : x.dot y = x.toVec ⬝ᵥ y.toVec := by
  simp [dot_eq_sum, dotProduct]

theorem getElem_matVecMul_eq_sum (A : STensor R h(m, n)) (v : STensor R h(n)) (i : ℕ)
    (hi : i < m) : (A.matVecMul v)[i] = ∑ j : Fin n, A[i, (j : ℕ)] * v[(j : ℕ)] :=
  (getElem_matVecMul A v i hi).trans (unrolledSum_eq_sum _)

theorem toVec_matVecMul (A : STensor R h(m, n)) (v : STensor R h(n)) :
    (A.matVecMul v).toVec = A.toMatrix *ᵥ v.toVec :=
  funext fun i => getElem_matVecMul_eq_sum A v i i.2

theorem getElem_matMul_eq_sum (A : STensor R h(m, k)) (B : STensor R h(k, n)) (i j : ℕ)
    (hi : i < m) (hj : j < n) :
    (A.matMul B)[i, j] = ∑ l : Fin k, A[i, (l : ℕ)] * B[(l : ℕ), j] :=
  (getElem_matMul A B i j hi hj).trans (unrolledSum_eq_sum _)

theorem toMatrix_matMul (A : STensor R h(m, k)) (B : STensor R h(k, n)) :
    (A.matMul B).toMatrix = A.toMatrix * B.toMatrix :=
  Matrix.ext fun i j => getElem_matMul_eq_sum A B i j i.2 j.2

theorem trace_eq_trace (A : STensor R h(n, n)) : A.trace = A.toMatrix.trace := by
  simp [trace, Matrix.trace]

theorem ddot_eq_sum (A B : STensor R h(m, n)) :
    A.ddot B = ∑ i : Fin m, ∑ j : Fin n, A[i, j] * B[i, j] := by
  simp [ddot]

theorem ddot_eq_trace (A B : STensor R h(m, n)) :
    A.ddot B = (A.toMatrixᵀ * B.toMatrix).trace := by
  rw [ddot_eq_sum, Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply]

end Exact

end STensor

end NumLean
