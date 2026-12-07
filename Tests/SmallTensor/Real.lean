/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

open NumLean.SmallTensor.Lemmas

/-!
Examples that use the ℝ specifications of `NumLean/SmallTensor/RealSpec.lean`: the operations of
`SmallTensor ℝ …` rewritten to Mathlib's `⬝ᵥ`, `*ᵥ`, `Matrix.det`, `A⁻¹` and the Euclidean norm.
-/

namespace NumLean.Tests.SmallTensorReal

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.SmallTensor
open scoped Matrix

def axpyMv {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [Add R] [Mul R]
    [Zero R] {m n : Nat} (a : R) (A : R^⟦m, n⟧) (x y : R^⟦n⟧) :
    R^⟦m⟧ :=
  A.matVecMul (x + a • y)

example {m n : Nat} (a : ℝ) (A : ℝ^⟦m, n⟧) (x y : ℝ^⟦n⟧) :
    vecEquiv (axpyMv a A x y) = matrixEquiv A *ᵥ (vecEquiv x + a • vecEquiv y) := by
  rw [axpyMv, matrixEquiv_mulVec_real, map_add, map_smul]

example {n : Nat} (x y : ℝ^⟦n⟧) : x.dot y = y.dot x := by
  rw [dot_real, dot_real, dotProduct_comm]

example {n : Nat} (A B : ℝ^⟦n, n⟧) : (A.matMul B).det = A.det * B.det := by
  rw [det_real, det_real, det_real, matrixEquiv_mul_real, Matrix.det_mul]

example (A : ℝ^⟦2, 2⟧) :
    A.det = A[0, 0] * A[1, 1] - A[0, 1] * A[1, 0] := by
  rw [det_real, Matrix.det_fin_two]
  rfl

example {n : Nat} (A : ℝ^⟦n, n⟧) (h : A.det ≠ 0) :
    matrixEquiv A.inv * matrixEquiv A = 1 := by
  rw [matrixEquiv_inv_real, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_matrixEquiv_real A h))]

example {n : Nat} (A : ℝ^⟦n, n⟧) : A.trace = ∑ i : Fin n, A[i, i] := by
  rw [trace_real]
  rfl

example {n : Nat} (x : ℝ^⟦n⟧) : 0 ≤ x.norm := by
  rw [norm_real]
  exact norm_nonneg _

example {n : Nat} (x y : ℝ^⟦n⟧) : |inner ℝ x y| ≤ x.norm * y.norm := by
  rw [inner_real, norm_real, norm_real]
  exact abs_real_inner_le_norm _ _

example {n : Nat} (x : ℝ^⟦n⟧) : RNorm.rnorm x ^ 2 = x.dot x := by
  rw [rnorm_real, dot_real, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]

example {n : Nat} : (0 : ℝ^⟦n⟧).toEuclidean = 0 := by simp
example {n : Nat} (x y : ℝ^⟦n⟧) :
    (x + y).toEuclidean = x.toEuclidean + y.toEuclidean := by simp
example {n : Nat} (x y : ℝ^⟦n⟧) :
    (x - y).toEuclidean = x.toEuclidean - y.toEuclidean := by simp
example {n : Nat} (x : ℝ^⟦n⟧) : (-x).toEuclidean = -x.toEuclidean := by simp
example {n : Nat} (a : ℝ) (x : ℝ^⟦n⟧) : (a • x).toEuclidean = a • x.toEuclidean := by simp

example {n : Nat} (a b : ℝ^⟦n⟧) : (a - b).norm = ‖a.toEuclidean - b.toEuclidean‖ := by
  rw [← SmallTensor.Lemmas.toEuclidean_sub]; exact SmallTensor.Lemmas.norm_real (a - b)

end NumLean.Tests.SmallTensorReal
