/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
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
  and 2, `vecEquiv : R^⟦n⟧ ≃ₗ[R] (Fin n → R)` and
  `matrixEquiv : R^⟦m, n⟧ ≃ₗ[R] Matrix (Fin m) (Fin n) R`. Mathlib's `⬝ᵥ`, `*ᵥ` and `*` act
  on these images.

The exact laws of the contractions (`dot_eq_dotProduct`, `matrixEquiv_mulVec`, `matrixEquiv_mul`,
`trace_eq_trace`, `ddot_eq_trace`, and the sum forms) are in `LinAlgLemmas.lean`.

The theorems are in `SmallTensor/LinAlgLemmas.lean`, in the namespace `SmallTensor.Lemmas`.
-/

@[expose] public section

open NumLean.SmallTensor.Lemmas

namespace NumLean

open NumLean.FinHTuple.Lemmas
open Tensor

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

/-! ### The linear equivalences -/

section Linear

variable [CommRing R]

/-- The entries of a small tensor, `R`-linearly: `SmallTensor.equivFun` as a linear equivalence. -/
def linearEquivFun : SmallTensor R s ≃ₗ[R] (FinHTuple s → R) :=
  { equivFun with
    map_add' := fun x y => funext fun i => by simp [equivFun]
    map_smul' := fun a x => funext fun i => by simp [equivFun] }

/-- The entries of a small vector as a function of `Fin n`, `R`-linearly. -/
def vecEquiv : R^⟦n⟧ ≃ₗ[R] (Fin n → R) where
  toFun x := fun i => x[(i : ℕ)]
  map_add' x y := funext fun i => by simp
  map_smul' a x := funext fun i => by simp
  invFun f := ofFn fun i => f (toFin1 i)
  left_inv x := by
    ext ⟨v, hi⟩
    cases v with
    | leaf i => simp only [getElem_ofFn]; rfl
  right_inv f := funext fun i => by simp [← getElem_ix1, toFin1_ix1]

/-- The entries of a small matrix as a Mathlib matrix, `R`-linearly. -/
def matrixEquiv : R^⟦m, n⟧ ≃ₗ[R] Matrix (Fin m) (Fin n) R where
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

end Linear

end SmallTensor

end NumLean
