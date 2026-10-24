module

public import NumLean
public import Mathlib.Basic.Real.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

@[expose] public section

/-!
Examples that use the ℝ specifications of `NumLean/Data/STensor/RealSpec.lean`: the operations of
`STensor ℝ …` rewritten to Mathlib's `⬝ᵥ`, `*ᵥ`, `Matrix.det`, `A⁻¹` and the Euclidean norm.
-/

namespace NumLean.Tests.STensorReal

open NumLean NumLean.Tensor NumLean.FinHTuple NumLean.STensor
open scoped Matrix

def axpyMv {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] [Add R] [Mul R]
    [Zero R] {m n : Nat} (a : R) (A : STensor R h(m, n)) (x y : STensor R h(n)) :
    STensor R h(m) :=
  A.matVecMul (x + a • y)

example {m n : Nat} (a : ℝ) (A : STensor ℝ h(m, n)) (x y : STensor ℝ h(n)) :
    (axpyMv a A x y).toVec = A.toMatrix *ᵥ (x.toVec + a • y.toVec) := by
  rw [axpyMv, toVec_matVecMul_real, toVec_add, toVec_smul]

example {n : Nat} (x y : STensor ℝ h(n)) : x.dot y = y.dot x := by
  rw [dot_real, dot_real, dotProduct_comm]

example {n : Nat} (A B : STensor ℝ h(n, n)) : (A.matMul B).det = A.det * B.det := by
  rw [det_real, det_real, det_real, toMatrix_matMul_real, Matrix.det_mul]

example (A : STensor ℝ h(2, 2)) :
    A.det = A.get (ix2 0 0) * A.get (ix2 1 1) - A.get (ix2 0 1) * A.get (ix2 1 0) := by
  rw [det_real, Matrix.det_fin_two]
  rfl

example {n : Nat} (A : STensor ℝ h(n, n)) (h : A.det ≠ 0) :
    A.inv.toMatrix * A.toMatrix = 1 := by
  rw [toMatrix_inv_real, Matrix.nonsing_inv_mul _
    ((Matrix.isUnit_iff_isUnit_det _).mp (isUnit_toMatrix_real A h))]

example {n : Nat} (A : STensor ℝ h(n, n)) : A.trace = ∑ i, A.get (ix2 i i) := by
  rw [trace_real]
  rfl

example {n : Nat} (x : STensor ℝ h(n)) : 0 ≤ x.norm := by
  rw [norm_real]
  exact norm_nonneg _

example {n : Nat} (x y : STensor ℝ h(n)) : |inner ℝ x y| ≤ x.norm * y.norm := by
  rw [inner_real, norm_real, norm_real]
  exact abs_real_inner_le_norm _ _

example {n : Nat} (x : STensor ℝ h(n)) : RNorm.rnorm x ^ 2 = x.dot x := by
  rw [rnorm_real, dot_real, EuclideanSpace.norm_eq, Real.sq_sqrt (by positivity)]
  simp [dotProduct, sq]

end NumLean.Tests.STensorReal
