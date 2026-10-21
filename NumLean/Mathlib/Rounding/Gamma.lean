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

variable {u : ℝ}

@[simp] theorem gamma_zero : gamma u 0 = 0 := by simp [gamma]

theorem gamma_nonneg (hu : 0 ≤ u) {n : ℕ} (hn : n * u < 1) : 0 ≤ gamma u n :=
  div_nonneg (by positivity) (by linarith)

theorem gamma_mono (hu : 0 ≤ u) {m n : ℕ} (hmn : m ≤ n) (hn : n * u < 1) :
    gamma u m ≤ gamma u n := by
  have hm : (m : ℝ) * u ≤ n * u := mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hu
  exact div_le_div₀ (by positivity) hm (by linarith) (by linarith)

/-- One more rounding: `(1 + γₖ)(1 + u) - 1 ≤ γₖ₊₁`. -/
theorem gamma_succ (hu : 0 ≤ u) {k : ℕ} (hk : ((k + 1 : ℕ) : ℝ) * u < 1) :
    gamma u k + u + u * gamma u k ≤ gamma u (k + 1) := by
  unfold gamma
  push_cast at hk ⊢
  have h1 : 0 < 1 - (k : ℝ) * u := by nlinarith
  have e : (k : ℝ) * u / (1 - k * u) + u + u * ((k : ℝ) * u / (1 - k * u))
      = ((k : ℝ) + 1) * u / (1 - k * u) := by
    field_simp; ring
  rw [e]
  exact div_le_div_of_nonneg_left (by positivity) (by linarith) (by nlinarith)

theorem natCast_mul_lt_one_of_le (hu : 0 ≤ u) {m n : ℕ} (hmn : m ≤ n) (hn : (n : ℝ) * u < 1) :
    (m : ℝ) * u < 1 :=
  lt_of_le_of_lt (mul_le_mul_of_nonneg_right (by exact_mod_cast hmn) hu) hn

theorem one_add_gamma {n : ℕ} (hn : (n : ℝ) * u < 1) : 1 + gamma u n = 1 / (1 - n * u) := by
  have h : (1 : ℝ) - n * u ≠ 0 := by linarith
  unfold gamma; rw [eq_div_iff h, add_mul, div_mul_cancel₀ _ h]; ring

/-- Higham, Lemma 3.3: `(1 + γₐ)(1 + γ_b) ≤ 1 + γ_{a+b}`. -/
theorem gamma_add_le (hu : 0 ≤ u) {a b : ℕ} (hab : ((a + b : ℕ) : ℝ) * u < 1) :
    (1 + gamma u a) * (1 + gamma u b) - 1 ≤ gamma u (a + b) := by
  have ha : (a : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hab
  have hb : (b : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hab
  rw [one_add_gamma ha, one_add_gamma hb]
  have h := one_add_gamma hab
  push_cast at hab h ⊢
  have p1 : 0 < 1 - (a : ℝ) * u := by linarith
  have p2 : 0 < 1 - (b : ℝ) * u := by linarith
  have p3 : 0 < 1 - ((a : ℝ) + b) * u := by linarith
  have : 1 / (1 - (a : ℝ) * u) * (1 / (1 - b * u)) ≤ 1 / (1 - (a + b) * u) := by
    rw [div_mul_div_comm, one_mul]
    apply one_div_le_one_div_of_le p3
    nlinarith [mul_nonneg (mul_nonneg (Nat.cast_nonneg a : (0:ℝ) ≤ a) (Nat.cast_nonneg b)) (mul_nonneg hu hu)]
  linarith

/-- Two more roundings: `(1 + u)² (1 + γₖ) - 1 ≤ γₖ₊₂`. -/
theorem gamma_add_two {k : ℕ} (hu : 0 ≤ u) (hk : ((k + 2 : ℕ) : ℝ) * u < 1) :
    (1 + u) ^ 2 * (1 + gamma u k) - 1 ≤ gamma u (k + 2) := by
  have hk1 : ((k + 1 : ℕ) : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hk
  have hk0 : (k : ℝ) * u < 1 := natCast_mul_lt_one_of_le hu (by omega) hk
  have s1 := gamma_succ hu hk1
  have s2 := gamma_succ hu hk
  have g0 := gamma_nonneg hu hk0
  have g1 := gamma_nonneg hu hk1
  nlinarith

end NumLean.Rounding
