module

public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.MaxEntry
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Rounding.ExpLog
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# `logsumexp` and `softmax` as example algorithms

NumLean has no `logsumexp` or `softmax` operations, so these are documented example algorithms on
`R^[n]` with proved bounds, under the tier-3 assumption `ElementaryFnAccuracy` (the `exp` and
`log` of `R` are accurate to `ulpBudget` units of the unit roundoff). They are ports of the
prototype `LeanRounding/Softmax.lean`. The sum of exponentials is the left-to-right loop
`Fin.foldl` from `0`, as in the reference kernels.

Plain (unshifted) versions: `logSumExpNaive x = log (Σ exp xᵢ)` and
`softmaxNaive x i = exp xᵢ / Σ exp xⱼ`. Overflow of `exp` makes the result non-finite, so the
bounds, which assume a finite result, say nothing then.

With `S = Σ exp xᵢ`, `u` the unit roundoff, `η` the underflow bound, `b` the `exp` budget,
`θ = LogSumExpNaive.sumRelError R n = γₙ₋₁ (1 + b u) + b u`,
`D = LogSumExpNaive.sumAbsError R n = (1 + γₙ₋₁) n η` and `M = (1 - θ) S - D > 0`:

* `sumExp_error_le`: `|fl(Σ exp xᵢ) - S| ≤ θ S + D`;
* `logSumExpNaive_error_le`: `|fl(lse x) - log S| ≤ (1 + b' u) (θ S + D) / M + b' u |log S| + η`
  (`b'` the `log` budget); without underflow (`η = 0`) this is about `θ/(1-θ) + b' u |log S|`;
* `softmaxNaive_error_le`: `|fl(softmax x i) - exp xᵢ / S|
     ≤ (1 + u) ((b u + θ) Eᵢ S + η S + Eᵢ D) / (M S) + u Eᵢ / S + η`, `Eᵢ = exp xᵢ`;
  without underflow a relative error of about `(b u + θ)/(1 - θ) + u`.
-/

namespace NumLean.Rounding

open NumLean.Tensor

section Def

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

/-- The sum of the exponentials of the entries: a left-to-right loop from `0`. -/
@[inline] def sumExp {n : ℕ} (x : Tensor R (Fin n)) : R :=
  Fin.foldl n (fun s i => s + ROps.exp x[i]) 0

/-- `logsumexp`, unshifted: `log (Σ exp xᵢ)`. Overflows for large entries; see `logSumExp` for the
max-shifted version. -/
def logSumExpNaive {n : ℕ} (x : Tensor R (Fin n)) : R := ROps.log (sumExp x)

/-- `softmax`, unshifted: `exp xᵢ / Σ exp xⱼ`. -/
def softmaxNaive {n : ℕ} (x : Tensor R (Fin n)) : Tensor R (Fin n) :=
  let s := sumExp x
  Tensor.ofFn fun i => ROps.exp x[i] / s

end Def

namespace LogSumExpNaive

variable (R : Type) [ROps R] [ToReal R]

/-- `D = (1 + γₙ₋₁) n η`, the absolute (underflow) error of the sum of exponentials
(prototype `dExp`). -/
noncomputable def sumAbsError (N : ℕ) : ℝ :=
  (1 + Rounding.gamma (unitRoundoff R) (N - 1)) * N * underflowBound R

theorem sumAbsError_nonneg [LawfulRoundingROps R] {N : ℕ}
    (hn : ((N - 1 : ℕ) : ℝ) * unitRoundoff R < 1) : 0 ≤ sumAbsError R N := by
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  unfold sumAbsError
  positivity

variable [ElementaryFnAccuracy R]

/-- `θ = γₙ₋₁ (1 + b u) + b u`, the relative error of the sum of exponentials
(prototype `thetaExp`). -/
noncomputable def sumRelError (N : ℕ) : ℝ :=
  Rounding.gamma (unitRoundoff R) (N - 1) *
      (1 + ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R) +
    ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R

theorem sumRelError_nonneg [LawfulRoundingROps R] {N : ℕ}
    (hn : ((N - 1 : ℕ) : ℝ) * unitRoundoff R < 1) : 0 ≤ sumRelError R N := by
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hb := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  unfold sumRelError
  positivity

end LogSumExpNaive

section Bounds

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R] [ElementaryFnAccuracy R]

omit [ElementaryFnAccuracy R] in
/-- A finite `sumExp` has finite terms. -/
theorem isFinite_exp_of_isFinite_sumExp {n : ℕ} (x : Tensor R (Fin n))
    (hs : ROps.isFinite (sumExp x) = true) (i : Fin n) : ROps.isFinite (ROps.exp x[i]) = true := by
  rw [sumExp, Fin.foldl_eq_finRange_foldl] at hs
  exact ((LawfulRoundingROps.isRoundingModel (R := R)).isFinite_of_isFinite_foldl_add
    (List.finRange n) (fun i : Fin n => ROps.exp x[i]) 0 hs).2 i (List.mem_finRange i)

/-- **The sum of exponentials** (prototype `sumExp_err`): `|fl(Σ exp xᵢ) - Σ exp xᵢ| ≤ θ S + D`. -/
theorem sumExp_error_le {n : ℕ} (x : Tensor R (Fin n)) (hx : ∀ i : Fin n, ROps.isFinite x[i] = true)
    (hfin : ROps.isFinite (sumExp x) = true) (hn : ((n - 1 : ℕ) : ℝ) * unitRoundoff R < 1) :
    |toReal (sumExp x) - ∑ i : Fin n, Real.exp (toReal x[i])| ≤
      LogSumExpNaive.sumRelError R n * ∑ i : Fin n, Real.exp (toReal x[i]) +
        LogSumExpNaive.sumAbsError R n := by
  have hterm := isFinite_exp_of_isFinite_sumExp x hfin
  have h := Rounding.foldl_zero_add_error_le_of_approx
    (LawfulRoundingROps.isRoundingModel (R := R)) LawfulRoundingROps.toReal_zero
    LawfulRoundingROps.zero_add_exact (List.finRange n) (fun i : Fin n => ROps.exp x[i])
    (fun i : Fin n => Real.exp (toReal x[i]))
    (fun i : Fin n => ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R *
      Real.exp (toReal x[i]) + underflowBound R)
    (fun i _ hi => by
      have := ElementaryFnAccuracy.exp_error_le (hx i) hi
      rwa [abs_of_pos (Real.exp_pos _)] at this)
    (by rwa [sumExp, Fin.foldl_eq_finRange_foldl] at hfin) (by simpa using hn)
  have hS : ∀ f : Fin n → ℝ, ((List.finRange n).map f).sum = ∑ i, f i := fun f =>
    (Fin.sum_univ_def f).symm
  simp only [hS, List.length_finRange] at h
  set b := ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp
  set S := ∑ i : Fin n, Real.exp (toReal x[i])
  have e1 : ∑ i : Fin n, (|Real.exp (toReal x[i])| +
      (b * unitRoundoff R * Real.exp (toReal x[i]) + underflowBound R)) =
      (1 + b * unitRoundoff R) * S + n * underflowBound R := by
    simp only [abs_of_pos (Real.exp_pos _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : ∑ i : Fin n, (b * unitRoundoff R * Real.exp (toReal x[i]) + underflowBound R) =
      b * unitRoundoff R * S + n * underflowBound R := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [e1, e2] at h
  rw [sumExp, Fin.foldl_eq_finRange_foldl]
  refine h.trans (le_of_eq ?_)
  simp only [LogSumExpNaive.sumRelError, LogSumExpNaive.sumAbsError, b]
  ring

/-- Facts shared by `logSumExpNaive_error_le` and `softmaxNaive_error_le`. -/
private theorem sumExp_facts {n : ℕ} (x : Tensor R (Fin n)) (hx : ∀ i : Fin n, ROps.isFinite x[i] = true)
    (hs : ROps.isFinite (sumExp x) = true) (hn : ((n - 1 : ℕ) : ℝ) * unitRoundoff R < 1)
    (hM : 0 < (1 - LogSumExpNaive.sumRelError R n) * ∑ i : Fin n, Real.exp (toReal x[i]) -
      LogSumExpNaive.sumAbsError R n) :
    let S := ∑ i : Fin n, Real.exp (toReal x[i])
    let ŝ := toReal (sumExp x)
    let M := (1 - LogSumExpNaive.sumRelError R n) * S - LogSumExpNaive.sumAbsError R n
    0 < S ∧ M ≤ S ∧ M ≤ ŝ ∧
      |ŝ - S| ≤ LogSumExpNaive.sumRelError R n * S + LogSumExpNaive.sumAbsError R n := by
  intro S ŝ M
  have hθ := LogSumExpNaive.sumRelError_nonneg R hn
  have hD := LogSumExpNaive.sumAbsError_nonneg R hn
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have herr := sumExp_error_le x hx hs hn
  have hS : 0 < S := by
    rcases eq_or_lt_of_le hS0 with h | h
    · have : (1 - LogSumExpNaive.sumRelError R n) * S - LogSumExpNaive.sumAbsError R n ≤ 0 := by
        rw [← h]; linarith
      exact absurd hM (not_lt.mpr this)
    · exact h
  refine ⟨hS, by simp only [M]; nlinarith, ?_, herr⟩
  have := (abs_le.mp herr).1
  simp only [M]; linarith

/-- **`logsumexp`, unshifted** (prototype `lse_err`): with `S = Σ exp xᵢ`, `θ`, `D` as in
`sumExp_error_le`, `M = (1 - θ) S - D > 0` and `b'` the `log` budget,
`|fl(lse x) - log S| ≤ (1 + b' u) (θ S + D) / M + b' u |log S| + η`. -/
theorem logSumExpNaive_error_le {n : ℕ} (x : Tensor R (Fin n))
    (hx : ∀ i : Fin n, ROps.isFinite x[i] = true) (hs : ROps.isFinite (sumExp x) = true)
    (hfin : ROps.isFinite (logSumExpNaive x) = true) (hn : ((n - 1 : ℕ) : ℝ) * unitRoundoff R < 1)
    (hM : 0 < (1 - LogSumExpNaive.sumRelError R n) * ∑ i : Fin n, Real.exp (toReal x[i]) -
      LogSumExpNaive.sumAbsError R n) :
    |toReal (logSumExpNaive x) - Real.log (∑ i : Fin n, Real.exp (toReal x[i]))| ≤
      (1 + ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R) *
          ((LogSumExpNaive.sumRelError R n * ∑ i : Fin n, Real.exp (toReal x[i]) +
              LogSumExpNaive.sumAbsError R n) /
            ((1 - LogSumExpNaive.sumRelError R n) * ∑ i : Fin n, Real.exp (toReal x[i]) -
              LogSumExpNaive.sumAbsError R n)) +
        ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R *
          |Real.log (∑ i : Fin n, Real.exp (toReal x[i]))| + underflowBound R := by
  obtain ⟨hS, hMS, hMs, herr⟩ := sumExp_facts x hx hs hn hM
  set S := ∑ i : Fin n, Real.exp (toReal x[i])
  set ŝ := toReal (sumExp x)
  set M := (1 - LogSumExpNaive.sumRelError R n) * S - LogSumExpNaive.sumAbsError R n
  set B := ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R
  have hB : 0 ≤ B := mul_nonneg (ElementaryFnAccuracy.ulpBudget_nonneg _)
    (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
  have hlog := ElementaryFnAccuracy.log_error_le hs hfin
  change |toReal (logSumExpNaive x) - Real.log ŝ| ≤ B * |Real.log ŝ| + underflowBound R at hlog
  have hs0 : 0 < ŝ := lt_of_lt_of_le hM hMs
  have hδ : |Real.log ŝ - Real.log S| ≤
      (LogSumExpNaive.sumRelError R n * S + LogSumExpNaive.sumAbsError R n) / M := by
    refine (abs_log_sub_log_le hs0 hS).trans ?_
    have h0 : 0 ≤ LogSumExpNaive.sumRelError R n * S + LogSumExpNaive.sumAbsError R n := by
      have := LogSumExpNaive.sumRelError_nonneg R hn
      have := LogSumExpNaive.sumAbsError_nonneg R hn
      positivity
    exact div_le_div₀ h0 herr hM (le_min hMs hMS)
  set δ := (LogSumExpNaive.sumRelError R n * S + LogSumExpNaive.sumAbsError R n) / M
  have h1 : |Real.log ŝ| ≤ |Real.log S| + δ := by
    have := abs_sub_abs_le_abs_sub (Real.log ŝ) (Real.log S); linarith
  have h2 : |toReal (logSumExpNaive x) - Real.log S|
      ≤ |toReal (logSumExpNaive x) - Real.log ŝ| + |Real.log ŝ - Real.log S| := abs_sub_le _ _ _
  have h3 : B * |Real.log ŝ| ≤ B * (|Real.log S| + δ) := mul_le_mul_of_nonneg_left h1 hB
  nlinarith

/-- **`softmax`, unshifted** (prototype `softmax_err`): with `Eᵢ = exp xᵢ`, `S`, `θ`, `D`, `M` as
above and `b` the `exp` budget,
`|fl(softmax x i) - Eᵢ / S| ≤ (1 + u) ((b u + θ) Eᵢ S + η S + Eᵢ D) / (M S) + u (Eᵢ / S) + η`. -/
theorem softmaxNaive_error_le {n : ℕ} (x : Tensor R (Fin n))
    (hx : ∀ i : Fin n, ROps.isFinite x[i] = true) (hs : ROps.isFinite (sumExp x) = true)
    (i : Fin n) (hfin : ROps.isFinite (softmaxNaive x)[i] = true)
    (hn : ((n - 1 : ℕ) : ℝ) * unitRoundoff R < 1)
    (hM : 0 < (1 - LogSumExpNaive.sumRelError R n) * ∑ j : Fin n, Real.exp (toReal x[j]) -
      LogSumExpNaive.sumAbsError R n) :
    |toReal (softmaxNaive x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin n, Real.exp (toReal x[j])| ≤
      (1 + unitRoundoff R) *
          (((ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R +
                LogSumExpNaive.sumRelError R n) * Real.exp (toReal x[i]) *
              ∑ j : Fin n, Real.exp (toReal x[j]) +
            underflowBound R * ∑ j : Fin n, Real.exp (toReal x[j]) +
            Real.exp (toReal x[i]) * LogSumExpNaive.sumAbsError R n) /
          (((1 - LogSumExpNaive.sumRelError R n) * ∑ j : Fin n, Real.exp (toReal x[j]) -
              LogSumExpNaive.sumAbsError R n) * ∑ j : Fin n, Real.exp (toReal x[j]))) +
        unitRoundoff R * (Real.exp (toReal x[i]) / ∑ j : Fin n, Real.exp (toReal x[j])) +
        underflowBound R := by
  obtain ⟨hS, hMS, hMs, herr⟩ := sumExp_facts x hx hs hn hM
  set S := ∑ j : Fin n, Real.exp (toReal x[j])
  set ŝ := toReal (sumExp x)
  set M := (1 - LogSumExpNaive.sumRelError R n) * S - LogSumExpNaive.sumAbsError R n
  set E := Real.exp (toReal x[i])
  set b := ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hb := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have hE : 0 < E := Real.exp_pos _
  have hent : (softmaxNaive x)[i] = ROps.exp x[i] / sumExp x := by
    simp [softmaxNaive]
  rw [hent] at hfin ⊢
  have hefin : ROps.isFinite (ROps.exp x[i]) = true := isFinite_exp_of_isFinite_sumExp x hs i
  have hexp := ElementaryFnAccuracy.exp_error_le (hx i) hefin
  rw [abs_of_pos hE] at hexp
  set ê := toReal (ROps.exp x[i])
  have hdiv := LawfulRoundingROps.div_error_le hefin hs hfin
  have hs0 : 0 < ŝ := lt_of_lt_of_le hM hMs
  have hΔ : |ê / ŝ - E / S| ≤
      ((b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S + underflowBound R * S +
        E * LogSumExpNaive.sumAbsError R n) / (M * S) := by
    have : ê / ŝ - E / S = (ê * S - E * ŝ) / (ŝ * S) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hs0 hS)]
    have hnum : |ê * S - E * ŝ| ≤
        (b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S + underflowBound R * S +
          E * LogSumExpNaive.sumAbsError R n := by
      have : ê * S - E * ŝ = (ê - E) * S - E * (ŝ - S) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_pos hE]
      have := mul_le_mul_of_nonneg_right hexp hS.le
      have := mul_le_mul_of_nonneg_left herr hE.le
      nlinarith
    have hnum0 : 0 ≤ (b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S +
        underflowBound R * S + E * LogSumExpNaive.sumAbsError R n := by
      have := LogSumExpNaive.sumRelError_nonneg R hn
      have := LogSumExpNaive.sumAbsError_nonneg R hn
      positivity
    calc |ê * S - E * ŝ| / (ŝ * S) ≤ _ / (ŝ * S) := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left hnum0 (mul_pos hM hS)
        (mul_le_mul_of_nonneg_right hMs hS.le)
  set Δ := ((b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S + underflowBound R * S +
    E * LogSumExpNaive.sumAbsError R n) / (M * S)
  have h1 : |ê / ŝ| ≤ E / S + Δ := by
    have := abs_sub_abs_le_abs_sub (ê / ŝ) (E / S)
    rw [abs_of_pos (div_pos hE hS)] at this; linarith
  have h2 : |toReal (ROps.exp x[i] / sumExp x) - E / S| ≤
      |toReal (ROps.exp x[i] / sumExp x) - ê / ŝ| + |ê / ŝ - E / S| := abs_sub_le _ _ _
  have h3 : unitRoundoff R * |ê / ŝ| ≤ unitRoundoff R * (E / S + Δ) :=
    mul_le_mul_of_nonneg_left h1 hu
  nlinarith

end Bounds

end NumLean.Rounding
