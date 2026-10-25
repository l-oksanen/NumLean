module

public import NumLean.Interfaces.Algebra.NormedRing.Lawful
public import NumLean.Data.Prod.Algebra.NormedGroup
public import NumLean.Data.Prod.Algebra.Ring
public import Mathlib.Analysis.Normed.Ring.Basic

@[expose] public section

namespace NumLean

/-! # Normed rings on a product

`LawfulNormedRingOps (A × B)` extends the group tier `instLawfulNormedAddGroupOpsProd` and the ring
laws of `Ring.lean`, and proves only `rnorm_mul_le`, which holds for the L2 norm:
`|a₁b₁|² + |a₂b₂|² ≤ (|a₁|² + |a₂|²)(|b₁|² + |b₂|²)`.

There is no `LawfulNormedFieldOps` on a product: zero divisors break `LawfulFieldOps`, and
`rnorm_mul` fails on `(1, 0) * (0, 1)` for both the max and the L2 norm. -/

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

/- The component bounds come from the bridged normed rings, where `‖a‖ = toReal (rnorm a)` by
`rfl`. -/
open scoped Bridge in
instance instLawfulNormedRingOpsProd {R A B : Type _} [RNorm A R] [RingOps A] [RNorm B R]
    [RingOps B] [ROps R] [ToReal R] [LawfulROps R] [LawfulNormedRingOps A]
    [LawfulNormedRingOps B] :
    LawfulNormedRingOps (A × B) where
  toLawfulNormedAddGroupOps := inferInstance
  __ := (inferInstance : LawfulRingOps (A × B))
  rnorm_mul_le x y := by
    rw [toReal_rnorm_prod, toReal_rnorm_prod, toReal_rnorm_prod]
    change Real.sqrt (‖x.1 * y.1‖ ^ 2 + ‖x.2 * y.2‖ ^ 2) ≤
      Real.sqrt (‖x.1‖ ^ 2 + ‖x.2‖ ^ 2) * Real.sqrt (‖y.1‖ ^ 2 + ‖y.2‖ ^ 2)
    exact sqrt_sq_add_sq_le_mul (norm_nonneg _) (norm_nonneg _) (norm_mul_le _ _)
      (norm_mul_le _ _)

end NumLean
