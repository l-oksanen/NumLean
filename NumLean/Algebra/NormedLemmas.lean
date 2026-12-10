/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Algebra.Normed

/-!
# Lemmas on `LawfulRNorm` and `LawfulNormedAddGroupOps`

Tier 2. A continuous seminorm vanishes at `0`, is even and is nonnegative: `LawfulRNorm.rnorm_zero`,
`LawfulRNorm.rnorm_neg`, `LawfulRNorm.rnorm_nonneg`. For an `ℝ`-valued norm with the group laws,
`LawfulNormedAddGroupOps.rnorm_sq_real : ‖x‖₂ ^ 2 = ‖x‖₂²` is the law `rnorm_sq` without `toReal`, so that
simp reaches the normal form `‖x‖₂²` also there. The classes are in `NumLean/Algebra/Normed.lean`.
-/

@[expose] public section

namespace NumLean

section Seminorm

variable {X : Type} [AddCommGroup X] [Module ℝ X] [TopologicalSpace X] [RNorm X ℝ]
  [LawfulRNorm X]

theorem LawfulRNorm.rnorm_zero : ‖(0 : X)‖₂ = 0 := by
  have := LawfulRNorm.rnorm_smul (0 : ℝ) (0 : X)
  rwa [zero_smul, abs_zero, zero_mul] at this

theorem LawfulRNorm.rnorm_neg (v : X) : ‖-v‖₂ = ‖v‖₂ := by
  have h := LawfulRNorm.rnorm_smul (-1 : ℝ) v
  rwa [neg_one_smul, abs_neg, abs_one, one_mul] at h

/-- A continuous seminorm is nonnegative: `0 = ‖v + (-v)‖₂ ≤ 2 * ‖v‖₂`. -/
theorem LawfulRNorm.rnorm_nonneg (v : X) : 0 ≤ ‖v‖₂ := by
  have h := LawfulRNorm.rnorm_add_le v (-v)
  rw [add_neg_cancel, LawfulRNorm.rnorm_zero, LawfulRNorm.rnorm_neg] at h
  linarith

end Seminorm

/-- `rnorm_sq` of an `ℝ`-valued norm, without `toReal` (the identity at `ℝ`): the simp lemma that makes
`‖x‖₂²` the normal form of `‖x‖₂ ^ 2` under `[LawfulNormedAddGroupOps E]` alone. -/
@[simp] theorem LawfulNormedAddGroupOps.rnorm_sq_real {E : Type*} [RNorm E ℝ] [AddGroupOps E]
    [LawfulNormedAddGroupOps E] (x : E) : ‖x‖₂ ^ 2 = ‖x‖₂² :=
  LawfulNormedAddGroupOps.rnorm_sq x

end NumLean
