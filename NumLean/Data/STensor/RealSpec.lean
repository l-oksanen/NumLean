module

public import NumLean.Data.STensor.Det
public import NumLean.Data.STensor.LinAlg
public import NumLean.Data.STensor.Matrix
public import NumLean.Data.STensor.Real
public import NumLean.Interfaces.Algebra.RCLike.Lawful
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# The ℝ specifications of the `STensor` operations

At the model `STensor ℝ s = (FinHTuple s → ℝ)` (`Real.lean`) the operations are the Mathlib ones
through the images `toVec` and `toMatrix` (`Matrix.lean`): `dot` is `⬝ᵥ`, `matVecMul` is `*ᵥ`,
`matMul` is the matrix product, `trace` and `det` are `Matrix.trace` and `Matrix.det`, `inv` is
`A⁻¹`, and the inner product and the norm are those of `EuclideanSpace ℝ (Fin n)`
(`toEuclidean`). Most are the generic laws of `Matrix.lean` and `Det.lean` at `R = ℝ`; the point is
that the scalar operations that the contractions use (from `ROps ℝ`, with `ROps.sqrt = Real.sqrt`)
are the ones of `CommRing ℝ`/`Field ℝ`, so the generic laws apply.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open scoped Matrix

namespace STensor

variable {m n k : Nat}

/-- The vector `x : STensor ℝ h(n)` in Euclidean space. -/
noncomputable def toEuclidean (x : STensor ℝ h(n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 x.toVec

@[simp] theorem toEuclidean_apply (x : STensor ℝ h(n)) (i : Fin n) :
    x.toEuclidean i = x.get (ix1 i) := rfl

theorem dot_real (x y : STensor ℝ h(n)) : x.dot y = x.toVec ⬝ᵥ y.toVec :=
  dot_eq_dotProduct x y

theorem toVec_matVecMul_real (A : STensor ℝ h(m, n)) (v : STensor ℝ h(n)) :
    (A.matVecMul v).toVec = A.toMatrix *ᵥ v.toVec :=
  toVec_matVecMul A v

theorem toMatrix_matMul_real (A : STensor ℝ h(m, k)) (B : STensor ℝ h(k, n)) :
    (A.matMul B).toMatrix = A.toMatrix * B.toMatrix :=
  toMatrix_matMul A B

theorem trace_real (A : STensor ℝ h(n, n)) : A.trace = A.toMatrix.trace :=
  trace_eq_trace A

theorem det_real (A : STensor ℝ h(n, n)) : A.det = A.toMatrix.det :=
  det_eq_det A

theorem toMatrix_inv_real (A : STensor ℝ h(n, n)) : A.inv.toMatrix = A.toMatrix⁻¹ :=
  toMatrix_inv A

theorem toMatrix_matMul_inv_real (A : STensor ℝ h(n, n)) (h : A.det ≠ 0) :
    (A.matMul A.inv).toMatrix = 1 :=
  toMatrix_matMul_inv A h

theorem toMatrix_inv_matMul_real (A : STensor ℝ h(n, n)) (h : A.det ≠ 0) :
    (A.inv.matMul A).toMatrix = 1 :=
  toMatrix_inv_matMul A h

theorem isUnit_toMatrix_real (A : STensor ℝ h(n, n)) (h : A.det ≠ 0) : IsUnit A.toMatrix := by
  rw [Matrix.isUnit_iff_isUnit_det, ← det_real]
  exact isUnit_iff_ne_zero.mpr h

theorem inner_real (x y : STensor ℝ h(n)) :
    inner ℝ x y = inner ℝ x.toEuclidean y.toEuclidean := by
  rw [inner_eq_dot, dot_real]
  simp [PiLp.inner_apply, dotProduct, mul_comm]

theorem norm_real (x : STensor ℝ h(n)) : x.norm = ‖x.toEuclidean‖ := by
  rw [EuclideanSpace.norm_eq]
  simp [norm, dot_real, dotProduct, sq]
  rfl

theorem rnorm_real (x : STensor ℝ h(n)) : RNorm.rnorm x = ‖x.toEuclidean‖ :=
  norm_real x

end STensor

end NumLean
