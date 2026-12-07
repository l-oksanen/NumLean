/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.Rounding.Model
@[expose] public section

/-!
# The constants `γₙ`

`γₙ = n u / (1 - n u)` bounds the accumulated relative error of `n` roundings
(Higham, Lemma 3.1). Here we need the step `γₖ + u + u γₖ ≤ γₖ₊₁`, which is how the
bound grows by one rounding, and the product rule `gamma_add_le`.
-/

namespace NumLean.Rounding

/-- Higham's `γₙ = n u / (1 - n u)`. -/
noncomputable def gamma (u : ℝ) (n : ℕ) : ℝ := n * u / (1 - n * u)

/-- The side condition `n u < 1` of the bounds on `γₙ`: `n` roundings of unit roundoff `u` leave a
relative error below `1`. -/
def GammaValid (u : ℝ) (n : ℕ) : Prop := (n : ℝ) * u < 1

variable {u : ℝ}

/-- Fewer roundings stay valid. -/
theorem GammaValid.mono (hu : 0 ≤ u) {m n : ℕ} (hmn : m ≤ n) (h : GammaValid u n) :
    GammaValid u m :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hu) h

@[simp] theorem gamma_zero : gamma u 0 = 0 := by simp [gamma]

@[simp] theorem gamma_zero_left (n : ℕ) : gamma 0 n = 0 := by simp [gamma]

theorem gamma_nonneg (hu : 0 ≤ u) {n : ℕ} (hn : GammaValid u n) : 0 ≤ gamma u n :=
  div_nonneg (by positivity) (by unfold GammaValid at hn; linarith)

theorem gamma_mono (hu : 0 ≤ u) {m n : ℕ} (hmn : m ≤ n) (hn : GammaValid u n) :
    gamma u m ≤ gamma u n := by
  have hm : (m : ℝ) * u ≤ n * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hu
  unfold GammaValid at hn
  exact div_le_div₀ (by positivity) hm (by linarith) (by linarith)

/-- One more rounding: `(1 + γₖ)(1 + u) - 1 ≤ γₖ₊₁`. -/
theorem gamma_succ (hu : 0 ≤ u) {k : ℕ} (hk : GammaValid u (k + 1)) :
    (1 + gamma u k) * (1 + u) - 1 ≤ gamma u (k + 1) := by
  unfold gamma
  unfold GammaValid at hk
  push_cast at hk ⊢
  have h1 : 0 < 1 - (k : ℝ) * u := by nlinarith
  have e : (1 + (k : ℝ) * u / (1 - k * u)) * (1 + u) - 1 = ((k : ℝ) + 1) * u / (1 - k * u) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)

theorem one_add_gamma {n : ℕ} (hn : GammaValid u n) : 1 + gamma u n = 1 / (1 - n * u) := by
  unfold GammaValid at hn
  have h : (1 : ℝ) - n * u ≠ 0 := by linarith
  unfold gamma; rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring

/-- Higham, Lemma 3.3: `(1 + γₐ)(1 + γ_b) ≤ 1 + γ_{a+b}`. -/
theorem gamma_add_le (hu : 0 ≤ u) {a b : ℕ} (hab : GammaValid u (a + b)) :
    (1 + gamma u a) * (1 + gamma u b) - 1 ≤ gamma u (a + b) := by
  have ha : GammaValid u a := hab.mono hu (by omega)
  have hb : GammaValid u b := hab.mono hu (by omega)
  rw [one_add_gamma ha, one_add_gamma hb]
  have h := one_add_gamma hab
  unfold GammaValid at hab ha hb
  push_cast at hab h ⊢
  have p1 : 0 < 1 - (a : ℝ) * u := by linarith
  have p2 : 0 < 1 - (b : ℝ) * u := by linarith
  have p3 : 0 < 1 - ((a : ℝ) + b) * u := by linarith
  have : 1 / (1 - (a : ℝ) * u) * (1 / (1 - b * u)) ≤ 1 / (1 - (a + b) * u) := by
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le p3
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a) (Nat.cast_nonneg b)) (mul_nonneg hu hu)]
  linarith

/-- `n` roundings of relative error `u` accumulate to at most `γₙ`: `(1 + u)ⁿ - 1 ≤ γₙ`. -/
theorem one_add_pow_sub_one_le_gamma (hu : 0 ≤ u) {n : ℕ} (hn : GammaValid u n) :
    (1 + u) ^ n - 1 ≤ gamma u n := by
  induction n with
  | zero => simp
  | succ k ih =>
    have ih := ih (hn.mono hu (Nat.le_succ k))
    have hs := gamma_succ hu hn
    rw [pow_succ]
    nlinarith [mul_le_mul_of_nonneg_right (show (1 + u) ^ k ≤ 1 + gamma u k by linarith)
      (by linarith : (0 : ℝ) ≤ 1 + u)]

/-- A single rounding is at most `γₙ`, `n ≥ 1`: `u ≤ γₙ`. -/
theorem le_gamma (hu : 0 ≤ u) {n : ℕ} (hn1 : 1 ≤ n) (hn : GammaValid u n) : u ≤ gamma u n := by
  unfold GammaValid at hn
  unfold gamma
  have hn1' : (1 : ℝ) ≤ n := by exact_mod_cast hn1
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg hu (Nat.cast_nonneg n : (0 : ℝ) ≤ n), mul_nonneg hu hu]

/-- Two more roundings: `(1 + u)² (1 + γₖ) - 1 ≤ γₖ₊₂`. -/
theorem gamma_add_two {k : ℕ} (hu : 0 ≤ u) (hk : GammaValid u (k + 2)) :
    (1 + u) ^ 2 * (1 + gamma u k) - 1 ≤ gamma u (k + 2) := by
  have hk1 : GammaValid u (k + 1) := hk.mono hu (by omega)
  have hk0 : GammaValid u k := hk.mono hu (by omega)
  have s1 := gamma_succ hu hk1
  have s2 := gamma_succ hu hk
  have g0 := gamma_nonneg hu hk0
  have g1 := gamma_nonneg hu hk1
  nlinarith

end NumLean.Rounding
