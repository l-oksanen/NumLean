module

public import NumLean.Data.SmallTensor.LinAlg
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Entry-coordinate equivalences of `SmallTensor`, and the exact contraction laws

The same maps as `Tensor` (`Tensor.equivFun`, `Tensor.linearEquivFun`, `Tensor.matrixEquiv`,
`NumLean/Data/Tensor/Algebra/Equiv.lean`), at the index types of a static shape:

* `equivFun : SmallTensor R s ≃ (FinHTuple s → R)`, the entries `x[i]`, with inverse `ofFn`. It needs no
  algebra, so it applies at floats;
* under `[CommRing R]`, where `SmallTensor R s` is an `R`-module (`instAddCommGroup`, `instModule`):
  `linearEquivFun`, the same map `R`-linearly, and its `Fin`-indexed forms at ranks 1 and 2,
  `vecEquiv : SmallTensor R h(n) ≃ₗ[R] (Fin n → R)` and
  `matrixEquiv : SmallTensor R h(m, n) ≃ₗ[R] Matrix (Fin m) (Fin n) R`. Mathlib's `⬝ᵥ`, `*ᵥ` and `*` act
  on these images.

The exact laws of the contractions (`dot_eq_dotProduct`, `matrixEquiv_mulVec`, `matrixEquiv_mul`,
`trace_eq_trace`, `ddot_eq_trace`, and the sum forms `getElem_matVecMul_eq_sum`,
`getElem_matMul_eq_sum`) cannot be applied at `Float64`, which has no `CommRing` instance. The
componentwise laws that hold at floats are the `getElem_*` laws of `Ops.lean` and `LinAlg.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}
  {m n k : Nat}

/-! ### The entries -/

/-- The canonical equivalence of a small tensor with the function of its entries. -/
def equivFun : SmallTensor R s ≃ (FinHTuple s → R) where
  toFun x := fun i => x[i]
  invFun := ofFn
  left_inv x := by ext i; simp
  right_inv f := by funext i; simp

@[simp] theorem equivFun_apply (x : SmallTensor R s) (i : FinHTuple s) : equivFun x i = x[i] := rfl

@[simp] theorem equivFun_symm_apply (f : FinHTuple s → R) : equivFun.symm f = ofFn f := rfl

/-! ### The module structure -/

instance instAddCommGroup [AddCommGroup R] : AddCommGroup (SmallTensor R s) where
  add_assoc x y z := by ext i; simp [add_assoc]
  zero_add x := by ext i; simp
  add_zero x := by ext i; simp
  add_comm x y := by ext i; simp [add_comm]
  neg_add_cancel x := by ext i; simp
  sub_eq_add_neg x y := by ext i; simp [sub_eq_add_neg]
  nsmul := nsmulRec
  zsmul := zsmulRec

instance instModule [Ring R] : Module R (SmallTensor R s) where
  one_smul x := by ext i; simp
  mul_smul a b x := by ext i; simp [mul_assoc]
  smul_zero a := by ext i; simp
  smul_add a x y := by ext i; simp [mul_add]
  add_smul a b x := by ext i; simp [add_mul]
  zero_smul x := by ext i; simp

/-! ### The linear equivalences -/

section Linear

variable [CommRing R]

/-- The entries of a small tensor, `R`-linearly: `SmallTensor.equivFun` as a linear equivalence. -/
def linearEquivFun : SmallTensor R s ≃ₗ[R] (FinHTuple s → R) :=
  { equivFun with
    map_add' := fun x y => funext fun i => by simp
    map_smul' := fun a x => funext fun i => by simp }

theorem linearEquivFun_toEquiv :
    (linearEquivFun : SmallTensor R s ≃ₗ[R] (FinHTuple s → R)).toEquiv = equivFun := rfl

@[simp] theorem linearEquivFun_apply (x : SmallTensor R s) (i : FinHTuple s) :
    linearEquivFun x i = x[i] := rfl

@[simp] theorem linearEquivFun_symm_apply (f : FinHTuple s → R) :
    linearEquivFun.symm f = ofFn f := rfl

/-- The entries of a small vector as a function of `Fin n`, `R`-linearly. -/
def vecEquiv : SmallTensor R h(n) ≃ₗ[R] (Fin n → R) where
  toFun x := fun i => x[(i : ℕ)]
  map_add' x y := funext fun i => by simp
  map_smul' a x := funext fun i => by simp
  invFun f := ofFn fun i => f (toFin1 i)
  left_inv x := by
    ext ⟨v, hi⟩
    cases v with
    | leaf i => simp only [getElem_ofFn]; rfl
  right_inv f := funext fun i => by simp [← getElem_ix1, toFin1_ix1]

@[simp] theorem vecEquiv_apply (x : SmallTensor R h(n)) (i : Fin n) : vecEquiv x i = x[(i : ℕ)] := rfl

/-- The entries of a small matrix as a Mathlib matrix, `R`-linearly. -/
def matrixEquiv : SmallTensor R h(m, n) ≃ₗ[R] Matrix (Fin m) (Fin n) R where
  toFun A := Matrix.of fun i j => A[(i : ℕ), (j : ℕ)]
  map_add' A B := Matrix.ext fun i j => by simp
  map_smul' a A := Matrix.ext fun i j => by simp
  invFun M := ofFn fun i => M (toFin2 i).1 (toFin2 i).2
  left_inv A := by
    ext ⟨v, hij⟩
    cases v with
    | prod a b =>
      cases a with
      | leaf i =>
        cases b with
        | leaf j => simp only [getElem_ofFn]; rfl
  right_inv M := Matrix.ext fun i j => by simp [← getElem_ix2, toFin2_ix2]

@[simp] theorem matrixEquiv_apply (A : SmallTensor R h(m, n)) (i : Fin m) (j : Fin n) :
    matrixEquiv A i j = A[(i : ℕ), (j : ℕ)] := rfl

theorem matrixEquiv_transpose (A : SmallTensor R h(m, n)) :
    matrixEquiv (transpose A) = (matrixEquiv A)ᵀ :=
  Matrix.ext fun i j => getElem_transpose A i j i.2 j.2

theorem matrixEquiv_outer (u : SmallTensor R h(m)) (v : SmallTensor R h(n)) :
    matrixEquiv (outer u v) = Matrix.vecMulVec (vecEquiv u) (vecEquiv v) :=
  Matrix.ext fun i j => (getElem_outer u v i j i.2 j.2).trans (Matrix.vecMulVec_apply ..).symm

end Linear

/-! ### Exact laws -/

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
