/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.SmallTensor.LinAlg
public import NumLean.SmallTensor.Scalars
public import NumLean.Scalar.Real
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The ℝ specifications of the `SmallTensor` operations

At the model `SmallTensor ℝ s = (FinHTuple s → ℝ)` (`Real.lean`) the operations are the Mathlib ones
through the images `vecEquiv` and `matrixEquiv` (`Equiv.lean`): `dot` is `⬝ᵥ`, `matVecMul` is `*ᵥ`,
`matMul` is the matrix product, `trace` and `det` are `Matrix.trace` and `Matrix.det`, `inv` is
`A⁻¹`, and the inner product and the norm are those of `EuclideanSpace ℝ (Fin n)`
(`toEuclidean`). Most are the generic laws of `LinAlgLemmas.lean` and `LinAlgLemmas.lean` at `R = ℝ`; the point is
that the scalar operations that the contractions use (from `ROps ℝ`, with `ROps.sqrt = Real.sqrt`)
are the ones of `CommRing ℝ`/`Field ℝ`, so the generic laws apply.

It serves `Internal/Scalars/Real.lean`, the model, and `LinAlg.lean`, `LinAlg.lean`, `Equiv.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor

open NumLean.SmallTensor.Lemmas

variable {m n k : Nat}

/-- The vector `x : ℝ^⟦n⟧` in Euclidean space. -/
noncomputable def toEuclidean (x : ℝ^⟦n⟧) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 (vecEquiv x)

@[simp] theorem Lemmas.toEuclidean_apply (x : ℝ^⟦n⟧) (i : Fin n) :
    x.toEuclidean i = x[(i : ℕ)] := rfl

@[simp] theorem Lemmas.toEuclidean_zero : (0 : ℝ^⟦n⟧).toEuclidean = 0 := by
  ext i; simp

@[simp] theorem Lemmas.toEuclidean_add (x y : ℝ^⟦n⟧) :
    (x + y).toEuclidean = x.toEuclidean + y.toEuclidean := by
  ext i; simp

@[simp] theorem Lemmas.toEuclidean_sub (x y : ℝ^⟦n⟧) :
    (x - y).toEuclidean = x.toEuclidean - y.toEuclidean := by
  ext i; simp

@[simp] theorem Lemmas.toEuclidean_neg (x : ℝ^⟦n⟧) : (-x).toEuclidean = -x.toEuclidean := by
  ext i; simp

@[simp] theorem Lemmas.toEuclidean_smul (a : ℝ) (x : ℝ^⟦n⟧) :
    (a • x).toEuclidean = a • x.toEuclidean := by
  ext i; simp

theorem Lemmas.dot_real (x y : ℝ^⟦n⟧) : x.dot y = vecEquiv x ⬝ᵥ vecEquiv y :=
  dot_eq_dotProduct x y

theorem Lemmas.matrixEquiv_mulVec_real (A : ℝ^⟦m, n⟧) (v : ℝ^⟦n⟧) :
    vecEquiv (A.matVecMul v) = matrixEquiv A *ᵥ vecEquiv v :=
  matrixEquiv_mulVec A v

theorem Lemmas.matrixEquiv_mul_real (A : ℝ^⟦m, k⟧) (B : ℝ^⟦k, n⟧) :
    matrixEquiv (A.matMul B) = matrixEquiv A * matrixEquiv B :=
  matrixEquiv_mul A B

theorem Lemmas.trace_real (A : ℝ^⟦n, n⟧) : A.trace = (matrixEquiv A).trace :=
  trace_eq_trace A

theorem Lemmas.det_real (A : ℝ^⟦n, n⟧) : A.det = (matrixEquiv A).det :=
  det_eq_det A

theorem Lemmas.perm_real (A : ℝ^⟦n, n⟧) : A.perm = (matrixEquiv A).permanent :=
  perm_eq_permanent A

theorem Lemmas.matrixEquiv_inv_real (A : ℝ^⟦n, n⟧) : matrixEquiv A.inv = (matrixEquiv A)⁻¹ :=
  matrixEquiv_inv A

theorem Lemmas.matrixEquiv_matMul_inv_real (A : ℝ^⟦n, n⟧) (h : A.det ≠ 0) :
    matrixEquiv (A.matMul A.inv) = 1 :=
  matrixEquiv_matMul_inv A h

theorem Lemmas.matrixEquiv_inv_matMul_real (A : ℝ^⟦n, n⟧) (h : A.det ≠ 0) :
    matrixEquiv (A.inv.matMul A) = 1 :=
  matrixEquiv_inv_matMul A h

theorem Lemmas.isUnit_matrixEquiv_real (A : ℝ^⟦n, n⟧) (h : A.det ≠ 0) : IsUnit (matrixEquiv A) := by
  rw [Matrix.isUnit_iff_isUnit_det, ← det_real]
  exact isUnit_iff_ne_zero.mpr h

theorem Lemmas.inner_real (x y : ℝ^⟦n⟧) :
    inner ℝ x y = inner ℝ x.toEuclidean y.toEuclidean := by
  rw [inner_eq_dot, dot_real]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem Lemmas.norm_real (x : ℝ^⟦n⟧) : x.norm = ‖x.toEuclidean‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [norm, dot_real, dotProduct, sq]
  rfl

theorem Lemmas.rnorm_real (x : ℝ^⟦n⟧) : RNorm.rnorm x = ‖x.toEuclidean‖ :=
  norm_real x

end SmallTensor

end NumLean
