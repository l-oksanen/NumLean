/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Perturbation of square roots

Bounds on `|√a - √b|` used to propagate rounding errors through `Real.sqrt`, and the two
inequalities for the L2 combination `√(a² + b²)` used for norms on products.
-/

namespace Real

theorem abs_sqrt_sub_sqrt_le_sqrt (a b : ℝ) (hb : 0 ≤ b) :
    |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt |a - b| := by
  have hB := Real.sqrt_nonneg b
  have hbb := Real.sq_sqrt hb
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_sub, abs_neg, abs_of_nonneg hB]
    exact Real.sqrt_le_sqrt (by rw [abs_of_nonpos (by linarith)]; linarith)
  · have hA := Real.sqrt_nonneg a
    have haa := Real.sq_sqrt ha.le
    apply Real.le_sqrt_of_sq_le
    have h1 : |Real.sqrt a - Real.sqrt b| ≤ Real.sqrt a + Real.sqrt b := by
      rw [abs_le]; constructor <;> linarith
    have h2 : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + Real.sqrt b), ← abs_mul]
      congr 1; nlinarith
    rw [h2, sq]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg _)

theorem abs_sqrt_sub_sqrt_le_div (a b : ℝ) (hb : 0 < b) :
    |Real.sqrt a - Real.sqrt b| ≤ |a - b| / Real.sqrt b := by
  have hB := Real.sqrt_pos.mpr hb
  have hbb := Real.sq_sqrt hb.le
  rw [le_div_iff₀ hB]
  rcases le_or_gt a 0 with ha | ha
  · rw [Real.sqrt_eq_zero_of_nonpos ha, zero_sub, abs_neg, abs_of_nonneg hB.le,
      abs_of_nonpos (by linarith)]
    nlinarith
  · have hA := Real.sqrt_nonneg a
    have haa := Real.sq_sqrt ha.le
    have h2 : |a - b| = |Real.sqrt a - Real.sqrt b| * (Real.sqrt a + Real.sqrt b) := by
      rw [← abs_of_nonneg (by linarith : 0 ≤ Real.sqrt a + Real.sqrt b), ← abs_mul]
      congr 1; nlinarith
    rw [h2]
    exact mul_le_mul_of_nonneg_left (by linarith) (abs_nonneg _)

/-- If `|s - s₀| ≤ γ s₀ + D` then `|√s - √s₀| ≤ 2γ √s₀ + √(2D)`. -/
theorem abs_sqrt_sub_sqrt_le_of_perturb (s s₀ γ D : ℝ) (hs₀ : 0 ≤ s₀) (hγ : 0 ≤ γ) (hD : 0 ≤ D)
    (h : |s - s₀| ≤ γ * s₀ + D) :
    |Real.sqrt s - Real.sqrt s₀| ≤ 2 * γ * Real.sqrt s₀ + Real.sqrt (2 * D) := by
  have hS := Real.sqrt_nonneg s₀
  have hSD := Real.sqrt_nonneg (2 * D)
  rcases le_or_gt D (γ * s₀) with hc | hc
  · rcases eq_or_lt_of_le hs₀ with h0 | hpos
    · subst h0
      have : D = 0 := by simp at hc; linarith
      subst this
      have : s = 0 := by simpa using h
      simp [this]
    · refine (abs_sqrt_sub_sqrt_le_div s s₀ hpos).trans ?_
      have hsq := Real.sq_sqrt hs₀
      have hB := Real.sqrt_pos.mpr hpos
      rw [div_le_iff₀ hB]
      nlinarith
  · refine (abs_sqrt_sub_sqrt_le_sqrt s s₀ hs₀).trans ?_
    have : Real.sqrt |s - s₀| ≤ Real.sqrt (2 * D) := Real.sqrt_le_sqrt (by linarith)
    nlinarith [mul_nonneg (mul_nonneg (by norm_num : (0:ℝ) ≤ 2) hγ) hS]

/-- Minkowski's inequality in `ℝ²`, with monotonicity: the L2 combination of two nonnegative
values below sums is below the sum of the L2 combinations. -/
theorem sqrt_sq_add_sq_le {a b a₁ a₂ b₁ b₂ : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (ha₁ : 0 ≤ a₁)
    (ha₂ : 0 ≤ a₂) (hb₁ : 0 ≤ b₁) (hb₂ : 0 ≤ b₂) (hale : a ≤ a₁ + a₂) (hble : b ≤ b₁ + b₂) :
    Real.sqrt (a ^ 2 + b ^ 2) ≤ Real.sqrt (a₁ ^ 2 + b₁ ^ 2) + Real.sqrt (a₂ ^ 2 + b₂ ^ 2) := by
  set s₁ := Real.sqrt (a₁ ^ 2 + b₁ ^ 2)
  set s₂ := Real.sqrt (a₂ ^ 2 + b₂ ^ 2)
  have hs₁ : 0 ≤ s₁ := Real.sqrt_nonneg _
  have hs₂ : 0 ≤ s₂ := Real.sqrt_nonneg _
  have hs₁sq : s₁ ^ 2 = a₁ ^ 2 + b₁ ^ 2 := Real.sq_sqrt (by positivity)
  have hs₂sq : s₂ ^ 2 = a₂ ^ 2 + b₂ ^ 2 := Real.sq_sqrt (by positivity)
  -- Cauchy–Schwarz: `a₁ a₂ + b₁ b₂ ≤ s₁ s₂`
  have hcs : a₁ * a₂ + b₁ * b₂ ≤ s₁ * s₂ := by
    have hsq : (a₁ * a₂ + b₁ * b₂) ^ 2 ≤ (s₁ * s₂) ^ 2 := by
      rw [mul_pow, hs₁sq, hs₂sq]
      nlinarith [sq_nonneg (a₁ * b₂ - a₂ * b₁)]
    exact (pow_le_pow_iff_left₀ (by positivity) (mul_nonneg hs₁ hs₂) two_ne_zero).1 hsq
  have ha' : a ^ 2 ≤ (a₁ + a₂) ^ 2 := pow_le_pow_left₀ ha hale 2
  have hb' : b ^ 2 ≤ (b₁ + b₂) ^ 2 := pow_le_pow_left₀ hb hble 2
  rw [Real.sqrt_le_iff]
  exact ⟨add_nonneg hs₁ hs₂, by nlinarith⟩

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

end Real
