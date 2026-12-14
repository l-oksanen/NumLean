/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Normed.Lp.PiLp
public import NumLean.Algebra.Bridge.Group
public import NumLean.Algebra.Bridge.Normed
public import NumLean.Algebra.Normed
public import NumLean.Algebra.NormedLemmas
public import NumLean.Mathlib.Analysis.InnerProductSpace.ProdPi
public import NumLean.Scalar.ROps
public import NumLean.Scalar.Real

/-!
# Norm on pi types

The L2 norm on `ι → E` for a finite `ι`: `‖x‖₂² = ∑ i, ‖x i‖₂²` and
`‖x‖₂ = sqrt (‖x‖₂²)` (`instRNormPi`), and the lawful instances `instLawfulRNormPi`,
`instLawfulNormedAddGroupOpsPi` (`ℝ`-valued norms) and `instLawfulRNormInnerPi` (with the sum
`instInnerPi`). The value type `R` needs `AddCommMonoid R` for
the sum, so the instance is at `ℝ` and the exact scalars, not at the floats. `instNormedAddMonoidOpsPi`
and `instNormedAddGroupOpsPi` bundle it with the group operations of `ι → E`, as the product
instances of `Algebra/Prod.lean` do.

As on products, `RNorm` is NumLean's computational norm, decoupled from Mathlib's `Norm`: Mathlib's
`‖·‖` on `ι → E` is the sup norm, and the Mathlib→Ops bridges (priority 50) would give a sup-norm
`NormedAddGroupOps ℝ (ι → E)`. The default-priority instances below hide it from instance search.
-/

@[expose] public section

namespace NumLean

/-- The norm of a function on a finite type: `rnormSq` is the sum of the `rnormSq` of its values and
`rnorm` its square root.

The sum `∑` is that of `[AddCommMonoid R]`, a second `+` on `R` next to the one of `ROps R` that every
other NumLean norm adds with; the instance is meant for an `R` where the two agree, as at `ℝ` (its one
use: both are Mathlib's `+`). A fold over `ROps`' `+` in the order of an `IndexType ι` would need no
`AddCommMonoid R` and would also give the floats a pi norm; it is not written yet.

The component instance comes before `[ROps R]`: `R` is an `outParam` of `RNorm`, so it is fixed by
`E` before the instances on `R` are searched. -/
instance instRNormPi {R ι E : Type _} [Fintype ι] [RNorm E R] [ROps R] [AddCommMonoid R] :
    RNorm (ι → E) R where
  rnormSq x := ∑ i, ‖x i‖₂²
  rnorm x := ROps.sqrt (∑ i, ‖x i‖₂²)

theorem rnormSq_pi_def {R ι E : Type _} [Fintype ι] [RNorm E R] [ROps R] [AddCommMonoid R]
    (x : ι → E) : ‖x‖₂² = ∑ i, ‖x i‖₂² := rfl

theorem rnorm_pi_def {R ι E : Type _} [Fintype ι] [RNorm E R] [ROps R] [AddCommMonoid R]
    (x : ι → E) : ‖x‖₂ = ROps.sqrt ‖x‖₂² := rfl

instance instNormedAddMonoidOpsPi {R ι E : Type _} [Fintype ι] [NormedAddMonoidOps R E] [ROps R]
    [AddCommMonoid R] [AddMonoidOps (ι → E)] : NormedAddMonoidOps R (ι → E) where

instance instNormedAddGroupOpsPi {R ι E : Type _} [Fintype ι] [NormedAddGroupOps R E] [ROps R]
    [AddCommMonoid R] [AddGroupOps (ι → E)] : NormedAddGroupOps R (ι → E) where

/-! ## Laws -/

/-- `√(∑ aᵢ²)` is the norm of `a` in `ℓ²(ι, ℝ)`. -/
private theorem sqrt_sum_sq_eq_norm {ι : Type*} [Fintype ι] (a : ι → ℝ) :
    Real.sqrt (∑ i, a i ^ 2) = ‖(WithLp.toLp 2 a : PiLp 2 fun _ : ι => ℝ)‖ := by
  rw [PiLp.norm_eq_of_L2]
  simp only [Real.norm_eq_abs, sq_abs]

section Lawful

variable {ι X : Type} [Fintype ι] [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [RNorm X ℝ]
  [LawfulRNorm X]

/-- `‖x‖₂ = √(∑ i, ‖x i‖₂²)` for values with a lawful `ℝ`-valued norm. -/
private theorem rnorm_pi_eq_sqrt (v : ι → X) :
    ‖v‖₂ = Real.sqrt (∑ i, ‖v i‖₂ ^ 2) := by
  simp only [LawfulRNorm.rnorm_sq]
  rfl

/-- Functions on a finite type with lawful values, with NumLean's L2 `instRNormPi`. -/
instance instLawfulRNormPi : LawfulRNorm (ι → X) where
  rnorm_sq v := by
    rw [rnorm_pi_eq_sqrt, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    simp only [LawfulRNorm.rnorm_sq]
    rfl
  rnorm_add_le u v := by
    rw [rnorm_pi_eq_sqrt, rnorm_pi_eq_sqrt, rnorm_pi_eq_sqrt, sqrt_sum_sq_eq_norm,
      sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm]
    refine le_trans ?_ (norm_add_le _ _)
    rw [← WithLp.toLp_add, ← sqrt_sum_sq_eq_norm, ← sqrt_sum_sq_eq_norm]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    exact pow_le_pow_left₀ (LawfulRNorm.rnorm_nonneg _) (LawfulRNorm.rnorm_add_le _ _) 2
  rnorm_smul c v := by
    rw [rnorm_pi_eq_sqrt, rnorm_pi_eq_sqrt]
    simp only [Pi.smul_apply, LawfulRNorm.rnorm_smul, mul_pow]
    rw [← Finset.mul_sum, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (abs_nonneg c)]
  continuous_rnorm := by
    have h : (RNorm.rnorm : (ι → X) → ℝ) = fun v => Real.sqrt (∑ i, ‖v i‖₂ ^ 2) :=
      funext rnorm_pi_eq_sqrt
    rw [h]
    exact Real.continuous_sqrt.comp (continuous_finsetSum _ fun i _ =>
      ((LawfulRNorm.continuous_rnorm (X := X)).comp (continuous_apply i)).pow 2)

end Lawful

section LawfulNormed

variable {ι E : Type _} [Fintype ι] [AddCommGroup E] [RNorm E ℝ] [LawfulNormedAddGroupOps E]

/-- A norm with the group laws is nonnegative: `0 = ‖a + -a‖₂ ≤ 2 ‖a‖₂`. -/
private theorem rnorm_nonneg_of_lawful (a : E) : 0 ≤ ‖a‖₂ := by
  have h := LawfulNormedAddGroupOps.rnorm_add_le a (-a)
  rw [LawfulNormedAddGroupOps.rnorm_neg, add_neg_cancel, LawfulNormedAddGroupOps.rnorm_zero] at h
  change (0 : ℝ) ≤ ‖a‖₂ + ‖a‖₂ at h
  linarith

/-- `‖x‖₂ = √(∑ i, ‖x i‖₂²)` for values with the group laws of an `ℝ`-valued norm. -/
private theorem rnorm_pi_eq_sqrt_of_lawful (v : ι → E) :
    ‖v‖₂ = Real.sqrt (∑ i, ‖v i‖₂ ^ 2) := by
  have h : ∀ a : E, ‖a‖₂ ^ 2 = ‖a‖₂² :=
    fun a => LawfulNormedAddGroupOps.rnorm_sq (E := E) a
  simp only [h]
  rfl

/-- The group laws of the L2 norm of `ι → E`, for `ℝ`-valued norms on `E` (the sum in `instRNormPi`
needs `AddCommMonoid R`). The group operations are Mathlib's pointwise ones on `ι → E`. -/
instance instLawfulNormedAddGroupOpsPi : LawfulNormedAddGroupOps (ι → E) where
  toLawfulAddGroupOps := inferInstance
  rnorm_sq v := by
    change ‖v‖₂ ^ 2 = ‖v‖₂²
    rw [rnorm_pi_eq_sqrt_of_lawful, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _)]
    have h : ∀ a : E, ‖a‖₂ ^ 2 = ‖a‖₂² :=
      fun a => LawfulNormedAddGroupOps.rnorm_sq (E := E) a
    simp only [h]
    rfl
  rnorm_zero := by
    change ‖(0 : ι → E)‖₂ = 0
    rw [rnorm_pi_eq_sqrt_of_lawful]
    have h0 : ‖(0 : E)‖₂ = 0 := LawfulNormedAddGroupOps.rnorm_zero (E := E)
    simp [h0]
  rnorm_neg v := by
    change ‖-v‖₂ = ‖v‖₂
    rw [rnorm_pi_eq_sqrt_of_lawful, rnorm_pi_eq_sqrt_of_lawful]
    have h : ∀ a : E, ‖-a‖₂ = ‖a‖₂ :=
      fun a => LawfulNormedAddGroupOps.rnorm_neg (E := E) a
    simp only [Pi.neg_apply, h]
  rnorm_add_le u v := by
    change ‖u + v‖₂ ≤ ‖u‖₂ + ‖v‖₂
    rw [rnorm_pi_eq_sqrt_of_lawful, rnorm_pi_eq_sqrt_of_lawful, rnorm_pi_eq_sqrt_of_lawful,
      sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm, sqrt_sum_sq_eq_norm]
    refine le_trans ?_ (norm_add_le _ _)
    rw [← WithLp.toLp_add, ← sqrt_sum_sq_eq_norm, ← sqrt_sum_sq_eq_norm]
    refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun i _ => ?_)
    exact pow_le_pow_left₀ (rnorm_nonneg_of_lawful _)
      (LawfulNormedAddGroupOps.rnorm_add_le (u i) (v i)) 2
  eq_zero_of_rnorm_eq_zero v h := by
    change ‖v‖₂ = 0 at h
    rw [rnorm_pi_eq_sqrt_of_lawful, Real.sqrt_eq_zero (Finset.sum_nonneg fun _ _ => sq_nonneg _),
      Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _] at h
    funext i
    exact LawfulNormedAddGroupOps.eq_zero_of_rnorm_eq_zero (v i)
      (pow_eq_zero_iff two_ne_zero |>.mp (h i (Finset.mem_univ i)))

end LawfulNormed

/-- Functions on a finite type whose values have `‖v‖₂² = re ⟪v, v⟫`, with the L2 `instRNormPi`
and the sum `instInnerPi`. -/
instance instLawfulRNormInnerPi {𝕜 : Type} [RCLike 𝕜] {ι X : Type} [Fintype ι] [Inner 𝕜 X]
    [RNorm X ℝ] [LawfulRNormInner 𝕜 X] : LawfulRNormInner 𝕜 (ι → X) where
  rnormSq_eq_re_inner v := by
    change ∑ i, ‖v i‖₂² = RCLike.re (∑ i, inner 𝕜 (v i) (v i))
    rw [map_sum]
    exact Finset.sum_congr rfl fun i _ => LawfulRNormInner.rnormSq_eq_re_inner (v i)
  rnorm_eq_norm₂ v := by
    change Real.sqrt (∑ i, ‖v i‖₂²) = Real.sqrt (RCLike.re (∑ i, inner 𝕜 (v i) (v i)))
    rw [map_sum]
    exact congrArg Real.sqrt
      (Finset.sum_congr rfl fun i _ => LawfulRNormInner.rnormSq_eq_re_inner (v i))

end NumLean
