module

public import NumLean.SmallTensor.LinAlg
public import NumLean.SmallTensor.Module
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Entry-coordinate equivalences of `SmallTensor`

The same maps as `Tensor` (`Tensor.equivFun`, `Tensor.linearEquivFun`, `Tensor.matrixEquiv`,
`NumLean/Tensor/Algebra/Equiv.lean`), at the index types of a static shape:

* `equivFun : SmallTensor R s ≃ (FinHTuple s → R)`, the entries `x[i]`, with inverse `ofFn`. It needs no
  algebra, so it applies at floats;
* under `[CommRing R]`, where `SmallTensor R s` is an `R`-module (`instAddCommGroup` and `instModule`
  of `Module.lean`): `linearEquivFun`, the same map `R`-linearly, and its `Fin`-indexed forms at ranks 1
  and 2, `vecEquiv : SmallTensor R h(n) ≃ₗ[R] (Fin n → R)` and
  `matrixEquiv : SmallTensor R h(m, n) ≃ₗ[R] Matrix (Fin m) (Fin n) R`. Mathlib's `⬝ᵥ`, `*ᵥ` and `*` act
  on these images.

The exact laws of the contractions (`dot_eq_dotProduct`, `matrixEquiv_mulVec`, `matrixEquiv_mul`,
`trace_eq_trace`, `ddot_eq_trace`, and the sum forms) are in `LinAlgLemmas.lean`.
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

/-- The component `a` of a finite sum of small vectors is the sum of the components. -/
theorem getElem_sum {ι : Type*} (t : Finset ι) (f : ι → SmallTensor R h(m)) (a : Fin m) :
    (∑ k ∈ t, f k)[(a : ℕ)] = ∑ k ∈ t, (f k)[(a : ℕ)] := by
  have h := congrFun (map_sum (vecEquiv (R := R) (n := m)) f t) a
  simpa only [vecEquiv_apply, Finset.sum_apply] using h

end Linear

end SmallTensor

end NumLean
