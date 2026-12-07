/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# From forward to backward error

A forward error bound `|F - Σ vᵢ| ≤ γ Σ |vᵢ| + D` can always be written as relative perturbations
`|θᵢ| ≤ γ` of the summands plus an absolute part `≤ D`.
-/

namespace Real

/-- **Forward ⇒ backward.** If `|F - Σ vᵢ| ≤ γ Σ |vᵢ| + D`, then `F = Σ vᵢ (1 + θᵢ) + e` with
`|θᵢ| ≤ γ` and `|e| ≤ D`. -/
theorem exists_backward_of_forward {ι : Type*} [Fintype ι] (v : ι → ℝ) (F γ D : ℝ) (hγ : 0 ≤ γ)
    (hD : 0 ≤ D) (h : |F - ∑ i, v i| ≤ γ * ∑ i, |v i| + D) :
    ∃ θ : ι → ℝ, (∀ i, |θ i| ≤ γ) ∧ ∃ e, |e| ≤ D ∧ F = ∑ i, v i * (1 + θ i) + e := by
  set S := ∑ i, |v i|
  have hS : 0 ≤ S := Finset.sum_nonneg fun _ _ => abs_nonneg _
  set err := F - ∑ i, v i
  -- clamp the error to `[-γS, γS]`
  set e₁ := max (-(γ * S)) (min (γ * S) err)
  have he₁ : |e₁| ≤ γ * S := by
    rw [abs_le]; constructor
    · exact le_max_left _ _
    · exact max_le (by nlinarith [mul_nonneg hγ hS]) (min_le_left _ _)
  have he₂ : |err - e₁| ≤ D := by
    have hγS : 0 ≤ γ * S := mul_nonneg hγ hS
    rw [abs_le] at h ⊢
    rcases le_total err (-(γ * S)) with h1 | h1
    · have : e₁ = -(γ * S) := by
        simp only [e₁]; rw [min_eq_right (by linarith), max_eq_left h1]
      rw [this]; constructor <;> linarith
    · rcases le_total err (γ * S) with h2 | h2
      · have : e₁ = err := by simp only [e₁]; rw [min_eq_right h2, max_eq_right h1]
        rw [this]; constructor <;> linarith
      · have : e₁ = γ * S := by
          simp only [e₁]; rw [min_eq_left h2, max_eq_right (by linarith)]
        rw [this]; constructor <;> linarith
  rcases eq_or_lt_of_le hS with hS0 | hSpos
  · -- all `vᵢ = 0`
    have hv : ∀ i, v i = 0 := by
      intro i
      have := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => abs_nonneg (v j))).mp hS0.symm i
        (Finset.mem_univ _)
      exact abs_eq_zero.mp this
    refine ⟨fun _ => 0, fun _ => by simpa using hγ, err, ?_, ?_⟩
    · rw [abs_le] at h ⊢; simp only [← hS0, mul_zero, zero_add] at h; exact h
    · simp [err, hv]
  · -- `θᵢ = (e₁ / S) · sign vᵢ`
    have hsg : ∀ i, v i * (SignType.sign (v i) : ℝ) = |v i| := fun i => self_mul_sign (v i)
    have hsg1 : ∀ i, |(SignType.sign (v i) : ℝ)| ≤ 1 := by
      intro i; cases SignType.sign (v i) <;> simp
    refine ⟨fun i => e₁ / S * (SignType.sign (v i) : ℝ), fun i => ?_, err - e₁, he₂, ?_⟩
    · rw [abs_mul, abs_div, abs_of_pos hSpos]
      calc |e₁| / S * |(SignType.sign (v i) : ℝ)| ≤ |e₁| / S * 1 := by gcongr; exact hsg1 i
        _ ≤ γ := by rw [mul_one, div_le_iff₀ hSpos]; exact he₁
    · have : ∑ i, v i * (1 + e₁ / S * (SignType.sign (v i) : ℝ)) = ∑ i, v i + e₁ := by
        simp only [mul_add, mul_one, Finset.sum_add_distrib]
        congr 1
        have : ∀ i, v i * (e₁ / S * (SignType.sign (v i) : ℝ)) = e₁ / S * |v i| := by
          intro i; rw [← hsg]; ring
        rw [Finset.sum_congr rfl (fun i _ => this i), ← Finset.mul_sum,
          div_mul_cancel₀ e₁ hSpos.ne']
      rw [this]; ring

end Real
