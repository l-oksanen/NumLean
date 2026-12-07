/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Normed

/-!
# Lemmas on `LawfulRNorm`

Tier 2. A continuous seminorm vanishes at `0`, is even and is nonnegative: `LawfulRNorm.rnorm_zero`,
`LawfulRNorm.rnorm_neg`, `LawfulRNorm.rnorm_nonneg`. The class is in `NumLean/Algebra/Normed.lean`.
-/

@[expose] public section

namespace NumLean

section Seminorm

variable {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [RNorm X ℝ]
  [LawfulRNorm X]

theorem LawfulRNorm.rnorm_zero : RNorm.rnorm (0 : X) = 0 := by
  have := LawfulRNorm.rnorm_smul (0 : ℝ) (0 : X)
  rwa [zero_smul, abs_zero, zero_mul] at this

theorem LawfulRNorm.rnorm_neg (v : X) : RNorm.rnorm (-v) = RNorm.rnorm v := by
  have h := LawfulRNorm.rnorm_smul (-1 : ℝ) v
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- A continuous seminorm is nonnegative: `0 = rnorm (v + (-v)) ≤ 2 * rnorm v`. -/
theorem LawfulRNorm.rnorm_nonneg (v : X) : 0 ≤ RNorm.rnorm v := by
  have h := LawfulRNorm.rnorm_add_le v (-v)
  rw [add_neg_cancel, LawfulRNorm.rnorm_zero, LawfulRNorm.rnorm_neg] at h
  linarith

end Seminorm

end NumLean
