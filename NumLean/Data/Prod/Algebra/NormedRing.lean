module

public import NumLean.Interfaces.Algebra.NormedRing.Lawful
public import NumLean.Data.Prod.Algebra.NormedGroup
public import NumLean.Data.Prod.Algebra.Ring
public import Mathlib.Analysis.Normed.Ring.Basic

@[expose] public section

namespace NumLean

/- An explicit default-priority instance: without it, `NormedRingOps ℝ (ℝ × ℝ)` would depend on
the order of two priority-50 candidates, the generic L2 one and the max one from
`instNormedRingOpsOfNormedCommRing`. The law `rnorm_mul_le` holds for the L2 norm:
`|a₁b₁|² + |a₂b₂|² ≤ (|a₁|² + |a₂|²)(|b₁|² + |b₂|²)`. -/
instance instNormedRingOpsProd {R A B : Type _} [NormedRingOps R A] [NormedRingOps R B]
    [ROps R] : NormedRingOps R (A × B) where

instance instLawfulDataNormedRingOpsProd {R A B : Type _} [NormedRingOps R A]
    [NormedRingOps R B] [ROps R] [LawfulDataROps R] : LawfulDataNormedRingOps (A × B) where

/-- Submultiplicativity of the L2 combination: for `0 ≤ uᵢ ≤ aᵢ bᵢ`,
`√(u₁² + u₂²) ≤ √(a₁² + a₂²) √(b₁² + b₂²)`, since
`(a₁b₁)² + (a₂b₂)² ≤ (a₁² + a₂²)(b₁² + b₂²)`. -/
theorem sqrt_sq_add_sq_le_mul {u₁ u₂ a₁ a₂ b₁ b₂ : ℝ} (hu₁ : 0 ≤ u₁) (hu₂ : 0 ≤ u₂)
    (h₁ : u₁ ≤ a₁ * b₁) (h₂ : u₂ ≤ a₂ * b₂) :
    Real.sqrt (u₁ ^ 2 + u₂ ^ 2) ≤ Real.sqrt (a₁ ^ 2 + a₂ ^ 2) * Real.sqrt (b₁ ^ 2 + b₂ ^ 2) := by
  rw [← Real.sqrt_mul (by positivity)]
  apply Real.sqrt_le_sqrt
  have e₁ : u₁ ^ 2 ≤ (a₁ * b₁) ^ 2 := pow_le_pow_left₀ hu₁ h₁ 2
  have e₂ : u₂ ^ 2 ≤ (a₂ * b₂) ^ 2 := pow_le_pow_left₀ hu₂ h₂ 2
  nlinarith [sq_nonneg a₁, sq_nonneg a₂, sq_nonneg b₁, sq_nonneg b₂, mul_nonneg (sq_nonneg a₁)
    (sq_nonneg b₂), mul_nonneg (sq_nonneg a₂) (sq_nonneg b₁)]

/- The component bounds come from the bridged normed rings, where `‖a‖ = requiv (rnorm a)` by
`rfl`. `LawfulRNormOver R A` needs `ROps R`, so it comes after the real scalar's instances. -/
open scoped Bridge in
instance instLawfulNormedRingOpsProd {R A B : Type _} [NormedRingOps R A]
    [LawfulDataNormedRingOps A] [LawfulNormedRingOps A] [NormedRingOps R B]
    [LawfulDataNormedRingOps B] [LawfulNormedRingOps B] [ROps R] [LawfulDataROps R]
    [LawfulROps R] [LawfulRNormOver R A] [LawfulRNormOver R B] :
    LawfulNormedRingOps (A × B) where
  toLawfulRingOps := inferInstance
  rnorm_zero := by
    rw [requiv_rnorm_prod]
    change Real.sqrt (‖(0 : A)‖ ^ 2 + ‖(0 : B)‖ ^ 2) = 0
    simp
  rnorm_neg x := by
    rw [requiv_rnorm_prod, requiv_rnorm_prod]
    change Real.sqrt (‖-x.1‖ ^ 2 + ‖-x.2‖ ^ 2) = Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2)
    rw [norm_neg, norm_neg]
  rnorm_add_le x y := by
    rw [requiv_rnorm_prod, requiv_rnorm_prod, requiv_rnorm_prod]
    change Real.sqrt (‖x.1 + y.1‖ ^ 2 + ‖x.2 + y.2‖ ^ 2) ≤
      Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) + Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    exact sqrt_sq_add_sq_le (norm_nonneg _) (norm_nonneg _) (norm_nonneg _) (norm_nonneg _)
      (norm_nonneg _) (norm_nonneg _) (norm_add_le _ _) (norm_add_le _ _)
  eq_zero_of_rnorm_eq_zero x h := by
    rw [requiv_rnorm_prod] at h
    change Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) = 0 at h
    rw [Real.sqrt_eq_zero (by positivity), add_eq_zero_iff_of_nonneg (by positivity)
      (by positivity), sq_eq_zero_iff, sq_eq_zero_iff, norm_eq_zero, norm_eq_zero] at h
    exact Prod.ext h.1 h.2
  rnorm_mul_le x y := by
    rw [requiv_rnorm_prod, requiv_rnorm_prod, requiv_rnorm_prod]
    change Real.sqrt (‖x.1 * y.1‖ ^ 2 + ‖x.2 * y.2‖ ^ 2) ≤
      Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    exact sqrt_sq_add_sq_le_mul (norm_nonneg _) (norm_nonneg _) (norm_mul_le _ _)
      (norm_mul_le _ _)

end NumLean
