module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Perturbation of square roots

Bounds on `|√a - √b|` used to propagate rounding errors through `Real.sqrt`.
-/

namespace NumLean.Rounding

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

end NumLean.Rounding
