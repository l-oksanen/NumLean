module

public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.MaxEntry
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Analysis.SpecialFunctions.ExpLog
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# `logsumexp` and `softmax` as example algorithms

NumLean has no `logsumexp` or `softmax` operations, so these are documented example algorithms on
`R^[n]` with proved bounds, under the tier-3 assumption `ElementaryFnAccuracy` (the `exp` and
`log` of `R` are accurate to `ulpBudget` units of the unit roundoff). They are ports of the
prototype `LeanRounding/Softmax.lean`. The sum of exponentials is the left-to-right loop
`Fin.foldl` from `0`, as in the reference kernels.

The operations and their bounds are in namespace `NumLean.Tensor` (`x.softmax`, `x.sumExp`); the
scalar error constants and lemmas are in `NumLean.LogSumExpNaive` and `NumLean.LogSumExp`, the
tensor-level helpers in `NumLean.Tensor.LogSumExp`.

Plain (unshifted) versions: `logSumExpNaive x = log (Σ exp xᵢ)` and
`softmaxNaive x i = exp xᵢ / Σ exp xⱼ`. Overflow of `exp` makes the result non-finite, so the
bounds, which assume a finite result, say nothing then.

With `S = Σ exp xᵢ`, `u` the unit roundoff, `η` the underflow bound, `b` the `exp` budget,
`θ = LogSumExpNaive.sumRelError R n = γₙ₋₁ (1 + b u) + b u`,
`D = Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n = (1 + γₙ₋₁) n η` and `M = (1 - θ) S - D > 0`:

* `sumExp_error_le`: `|fl(Σ exp xᵢ) - S| ≤ θ S + D`;
* `logSumExpNaive_error_le`: `|fl(lse x) - log S| ≤ (1 + b' u) (θ S + D) / M + b' u |log S| + η`
  (`b'` the `log` budget); without underflow (`η = 0`) this is about `θ/(1-θ) + b' u |log S|`;
* `softmaxNaive_error_le`: `|fl(softmax x i) - exp xᵢ / S|
     ≤ (1 + u) ((b u + θ) Eᵢ S + η S + Eᵢ D) / (M S) + u Eᵢ / S + η`, `Eᵢ = exp xᵢ`;
  without underflow a relative error of about `(b u + θ)/(1 - θ) + u`.

## Max-shifted versions

The stable algorithms on `R^[n+1]` (port of the prototype `LeanRounding/SoftmaxShift.lean`):
`m = x.maxEntry` (exact), `dᵢ = fl(xᵢ - m) ≤ 0`, `eᵢ = fl(exp dᵢ)`, `s = Σ eᵢ` (`sumExpSub`),
then `logSumExp x = fl(m + fl(log s))` and `softmax x i = fl(eᵢ / s)`. They are the default
`logSumExp` and `softmax`; the unshifted ones are `logSumExpNaive` and `softmaxNaive`.

`exp` of a slightly perturbed non-positive argument is within `u` (absolute) of the exact value,
and `S' = Σ exp(xᵢ - m) ≥ 1`, so all errors are relative to `S'` and no overflow can occur.
With `b` the `exp` budget and `N` terms:

* uniform version (suffix `OfHugeSpread`, useful when the spread is astronomically large):
  `LogSumExp.termErrorOfHugeSpread R = (b + 1) u + η` is the absolute error of each `eᵢ`, and
  `LogSumExp.sumRelErrorOfHugeSpread R N = γ(N-1) (1 + N ε) + N ε` the relative error of `s`;
* spread version, for a bound `A ≥ max xᵢ - xᵢ`: rounding `xᵢ - m` perturbs `exp` by a relative
  `LogSumExp.shiftPerturbation R A = u A e^{uA}`, so `LogSumExp.termError R A =
  b u (1 + ρ) + ρ` and `LogSumExp.sumRelError R N A =
  γ(N-1) (1 + ε) + ε + (1 + γ(N-1)) N η ≈ (N - 1) u + b u + u A + N η`.
-/

namespace NumLean.Tensor

open NumLean.Rounding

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

/-- The sum of the shifted exponentials `exp (xᵢ - m)`: a left-to-right loop from `0`. -/
@[inline] def sumExpSub {n : ℕ} (x : Tensor R (Fin (n + 1))) (m : R) : R :=
  Fin.foldl (n + 1) (fun s i => s + ROps.exp (x[i] - m)) 0

/-- Max-shifted `logsumexp`: `m + log (Σ exp (xᵢ - m))` with `m = max xᵢ`. -/
def logSumExp {n : ℕ} (x : Tensor R (Fin (n + 1))) : R :=
  let m := x.maxEntry
  m + ROps.log (sumExpSub x m)

/-- Max-shifted `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. -/
def softmax {n : ℕ} (x : Tensor R (Fin (n + 1))) : Tensor R (Fin (n + 1)) :=
  let m := x.maxEntry
  let s := sumExpSub x m
  Tensor.ofFn fun i => ROps.exp (x[i] - m) / s

end Def

end NumLean.Tensor

namespace NumLean.LogSumExpNaive

open NumLean.Rounding

variable (R : Type) [ROps R] [ToReal R]

variable [ElementaryFnAccuracy R]

/-- `θ = γₙ₋₁ (1 + b u) + b u`, the relative error of the sum of exponentials
(prototype `thetaExp`). -/
noncomputable def sumRelError (N : ℕ) : ℝ :=
  Rounding.gamma (unitRoundoff R) (N - 1) *
      (1 + ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R) +
    ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R

theorem sumRelError_nonneg [LawfulRoundingROps R] {N : ℕ}
    (hn : GammaValid (unitRoundoff R) (N - 1)) : 0 ≤ sumRelError R N := by
  have hγ := LawfulRoundingROps.gamma_nonneg hn
  have hb := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  unfold sumRelError
  positivity

end NumLean.LogSumExpNaive

namespace NumLean.Tensor

open NumLean.Rounding

section Bounds

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R] [ElementaryFnAccuracy R]

omit [ElementaryFnAccuracy R] in
/-- A finite `sumExp` has finite terms. -/
theorem isFinite_exp_of_isFinite_sumExp {n : ℕ} (x : Tensor R (Fin n))
    (hs : ROps.IsFinite (sumExp x)) (i : Fin n) : ROps.IsFinite (ROps.exp x[i]) := by
  rw [sumExp, Fin.foldl_eq_finRange_foldl] at hs
  exact ((LawfulRoundingROps.isRoundingModel (R := R)).isFinite_of_isFinite_foldl_add
    (List.finRange n) (fun i : Fin n => ROps.exp x[i]) 0 hs).2 i (List.mem_finRange i)

/-- **The sum of exponentials** (prototype `sumExp_err`): `|fl(Σ exp xᵢ) - Σ exp xᵢ| ≤ θ S + D`. -/
theorem sumExp_error_le {n : ℕ} (x : Tensor R (Fin n)) (hx : ∀ i : Fin n, ROps.IsFinite x[i])
    (hfin : ROps.IsFinite (sumExp x)) (hn : GammaValid (unitRoundoff R) (n - 1)) :
    |toReal (sumExp x) - ∑ i : Fin n, Real.exp (toReal x[i])| ≤
      LogSumExpNaive.sumRelError R n * ∑ i : Fin n, Real.exp (toReal x[i]) +
        Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n := by
  have hterm := isFinite_exp_of_isFinite_sumExp x hfin
  have h := Rounding.foldl_zero_add_error_le_of_approx
    (LawfulRoundingROps.isRoundingModel (R := R)) (List.finRange n) (fun i : Fin n => ROps.exp x[i])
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
  simp only [LogSumExpNaive.sumRelError, Rounding.loopUnderflow, b]
  ring

/-- Facts shared by `logSumExpNaive_error_le` and `softmaxNaive_error_le`. -/
private theorem sumExp_facts {n : ℕ} (x : Tensor R (Fin n)) (hx : ∀ i : Fin n, ROps.IsFinite x[i])
    (hs : ROps.IsFinite (sumExp x)) (hn : GammaValid (unitRoundoff R) (n - 1))
    (hM : 0 < (1 - LogSumExpNaive.sumRelError R n) * ∑ i : Fin n, Real.exp (toReal x[i]) -
      Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) :
    let S := ∑ i : Fin n, Real.exp (toReal x[i])
    let ŝ := toReal (sumExp x)
    let M := (1 - LogSumExpNaive.sumRelError R n) * S - Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n
    0 < S ∧ M ≤ S ∧ M ≤ ŝ ∧
      |ŝ - S| ≤ LogSumExpNaive.sumRelError R n * S + Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n := by
  intro S ŝ M
  have hθ := LogSumExpNaive.sumRelError_nonneg R hn
  have hD := Rounding.loopUnderflow_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
        (LawfulRoundingROps.underflowBound_nonneg (R := R)) hn
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have herr := sumExp_error_le x hx hs hn
  have hS : 0 < S := by
    rcases eq_or_lt_of_le hS0 with h | h
    · have : (1 - LogSumExpNaive.sumRelError R n) * S - Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n ≤ 0 := by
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
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite (sumExp x))
    (hfin : ROps.IsFinite (logSumExpNaive x)) (hn : GammaValid (unitRoundoff R) (n - 1))
    (hM : 0 < (1 - LogSumExpNaive.sumRelError R n) * ∑ i : Fin n, Real.exp (toReal x[i]) -
      Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) :
    |toReal (logSumExpNaive x) - Real.log (∑ i : Fin n, Real.exp (toReal x[i]))| ≤
      (1 + ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R) *
          ((LogSumExpNaive.sumRelError R n * ∑ i : Fin n, Real.exp (toReal x[i]) +
              Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) /
            ((1 - LogSumExpNaive.sumRelError R n) * ∑ i : Fin n, Real.exp (toReal x[i]) -
              Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n)) +
        ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R *
          |Real.log (∑ i : Fin n, Real.exp (toReal x[i]))| + underflowBound R := by
  obtain ⟨hS, hMS, hMs, herr⟩ := sumExp_facts x hx hs hn hM
  set S := ∑ i : Fin n, Real.exp (toReal x[i])
  set ŝ := toReal (sumExp x)
  set M := (1 - LogSumExpNaive.sumRelError R n) * S - Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n
  set B := ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R
  have hB : 0 ≤ B := mul_nonneg (ElementaryFnAccuracy.ulpBudget_nonneg _)
    (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
  have hlog := ElementaryFnAccuracy.log_error_le hs hfin
  change |toReal (logSumExpNaive x) - Real.log ŝ| ≤ B * |Real.log ŝ| + underflowBound R at hlog
  have hs0 : 0 < ŝ := lt_of_lt_of_le hM hMs
  have hδ : |Real.log ŝ - Real.log S| ≤
      (LogSumExpNaive.sumRelError R n * S + Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) / M := by
    refine (Real.abs_log_sub_log_le hs0 hS).trans ?_
    have h0 : 0 ≤ LogSumExpNaive.sumRelError R n * S + Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n := by
      have := LogSumExpNaive.sumRelError_nonneg R hn
      have := Rounding.loopUnderflow_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
        (LawfulRoundingROps.underflowBound_nonneg (R := R)) hn
      positivity
    exact div_le_div₀ h0 herr hM (le_min hMs hMS)
  set δ := (LogSumExpNaive.sumRelError R n * S + Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) / M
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
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite (sumExp x))
    (i : Fin n) (hfin : ROps.IsFinite (softmaxNaive x)[i])
    (hn : GammaValid (unitRoundoff R) (n - 1))
    (hM : 0 < (1 - LogSumExpNaive.sumRelError R n) * ∑ j : Fin n, Real.exp (toReal x[j]) -
      Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) :
    |toReal (softmaxNaive x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin n, Real.exp (toReal x[j])| ≤
      (1 + unitRoundoff R) *
          (((ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R +
                LogSumExpNaive.sumRelError R n) * Real.exp (toReal x[i]) *
              ∑ j : Fin n, Real.exp (toReal x[j]) +
            underflowBound R * ∑ j : Fin n, Real.exp (toReal x[j]) +
            Real.exp (toReal x[i]) * Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) /
          (((1 - LogSumExpNaive.sumRelError R n) * ∑ j : Fin n, Real.exp (toReal x[j]) -
              Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) * ∑ j : Fin n, Real.exp (toReal x[j]))) +
        unitRoundoff R * (Real.exp (toReal x[i]) / ∑ j : Fin n, Real.exp (toReal x[j])) +
        underflowBound R := by
  obtain ⟨hS, hMS, hMs, herr⟩ := sumExp_facts x hx hs hn hM
  set S := ∑ j : Fin n, Real.exp (toReal x[j])
  set ŝ := toReal (sumExp x)
  set M := (1 - LogSumExpNaive.sumRelError R n) * S - Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n
  set E := Real.exp (toReal x[i])
  set b := ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hb := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have hE : 0 < E := Real.exp_pos _
  have hent : (softmaxNaive x)[i] = ROps.exp x[i] / sumExp x := by
    simp [softmaxNaive]
  rw [hent] at hfin ⊢
  have hefin : ROps.IsFinite (ROps.exp x[i]) := isFinite_exp_of_isFinite_sumExp x hs i
  have hexp := ElementaryFnAccuracy.exp_error_le (hx i) hefin
  rw [abs_of_pos hE] at hexp
  set ê := toReal (ROps.exp x[i])
  have hdiv := LawfulRoundingROps.div_error_le hefin hs hfin
  have hs0 : 0 < ŝ := lt_of_lt_of_le hM hMs
  have hΔ : |ê / ŝ - E / S| ≤
      ((b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S + underflowBound R * S +
        E * Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) / (M * S) := by
    have : ê / ŝ - E / S = (ê * S - E * ŝ) / (ŝ * S) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hs0 hS)]
    have hnum : |ê * S - E * ŝ| ≤
        (b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S + underflowBound R * S +
          E * Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n := by
      have : ê * S - E * ŝ = (ê - E) * S - E * (ŝ - S) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_pos hE]
      have := mul_le_mul_of_nonneg_right hexp hS.le
      have := mul_le_mul_of_nonneg_left herr hE.le
      nlinarith
    have hnum0 : 0 ≤ (b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S +
        underflowBound R * S + E * Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n := by
      have := LogSumExpNaive.sumRelError_nonneg R hn
      have := Rounding.loopUnderflow_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
        (LawfulRoundingROps.underflowBound_nonneg (R := R)) hn
      positivity
    calc |ê * S - E * ŝ| / (ŝ * S) ≤ _ / (ŝ * S) := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left hnum0 (mul_pos hM hS)
        (mul_le_mul_of_nonneg_right hMs hS.le)
  set Δ := ((b * unitRoundoff R + LogSumExpNaive.sumRelError R n) * E * S + underflowBound R * S +
    E * Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) n) / (M * S)
  have h1 : |ê / ŝ| ≤ E / S + Δ := by
    have := abs_sub_abs_le_abs_sub (ê / ŝ) (E / S)
    rw [abs_of_pos (div_pos hE hS)] at this; linarith
  have h2 : |toReal (ROps.exp x[i] / sumExp x) - E / S| ≤
      |toReal (ROps.exp x[i] / sumExp x) - ê / ŝ| + |ê / ŝ - E / S| := abs_sub_le _ _ _
  have h3 : unitRoundoff R * |ê / ŝ| ≤ unitRoundoff R * (E / S + Δ) :=
    mul_le_mul_of_nonneg_left h1 hu
  nlinarith

end Bounds

end NumLean.Tensor

namespace NumLean.LogSumExp

open NumLean.Rounding

variable (R : Type) [ROps R] [ToReal R] [ElementaryFnAccuracy R]

/-- `ε = (b + 1) u + η`: absolute error of each `fl(exp(fl(xᵢ - m)))` (prototype `epsShift`). -/
noncomputable def termErrorOfHugeSpread : ℝ :=
  (ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp + 1) * unitRoundoff R + underflowBound R

/-- `θ = γ_{N-1} (1 + N ε) + N ε`: relative error of the shifted sum of `N` exponentials
(prototype `thetaShift`). -/
noncomputable def sumRelErrorOfHugeSpread (N : ℕ) : ℝ :=
  Rounding.gamma (unitRoundoff R) (N - 1) * (1 + N * termErrorOfHugeSpread R) +
    N * termErrorOfHugeSpread R

/-- `ρ = u A e^{uA}`: the relative perturbation of `exp` by rounding the shift `xᵢ - m`, for a
spread bound `A` (prototype `rhoShift`). -/
noncomputable def shiftPerturbation (A : ℝ) : ℝ := unitRoundoff R * A * Real.exp (unitRoundoff R * A)

/-- `ε_rel = b u (1 + ρ) + ρ`: relative error of each `fl(exp(fl(xᵢ - m)))` (plus `η`)
(prototype `epsRelShift`). -/
noncomputable def termError (A : ℝ) : ℝ :=
  ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R * (1 + shiftPerturbation R A) +
    shiftPerturbation R A

/-- `θ = γ_{N-1} (1 + ε_rel) + ε_rel + (1 + γ_{N-1}) N η`: relative error of the shifted sum for a
spread bound `A` (prototype `thetaShiftRel`). -/
noncomputable def sumRelError (N : ℕ) (A : ℝ) : ℝ :=
  Rounding.gamma (unitRoundoff R) (N - 1) * (1 + termError R A) + termError R A +
    Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) N

variable [LawfulRoundingROps R]

theorem termErrorOfHugeSpread_nonneg : 0 ≤ termErrorOfHugeSpread R := by
  have := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have := LawfulRoundingROps.underflowBound_nonneg (R := R)
  unfold termErrorOfHugeSpread; positivity

theorem sumRelErrorOfHugeSpread_nonneg {N : ℕ} (hn : GammaValid (unitRoundoff R) (N - 1)) :
    0 ≤ sumRelErrorOfHugeSpread R N := by
  have := LawfulRoundingROps.gamma_nonneg hn
  have := termErrorOfHugeSpread_nonneg R
  unfold sumRelErrorOfHugeSpread; positivity

omit [ElementaryFnAccuracy R] in
theorem shiftPerturbation_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ shiftPerturbation R A := by
  have := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  unfold shiftPerturbation; positivity

theorem termError_nonneg {A : ℝ} (hA : 0 ≤ A) : 0 ≤ termError R A := by
  have := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have := shiftPerturbation_nonneg R hA
  unfold termError; positivity

theorem sumRelError_nonneg {N : ℕ} {A : ℝ} (hA : 0 ≤ A)
    (hn : GammaValid (unitRoundoff R) (N - 1)) : 0 ≤ sumRelError R N A := by
  have := LawfulRoundingROps.gamma_nonneg hn
  have := termError_nonneg R hA
  have := Rounding.loopUnderflow_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
    (LawfulRoundingROps.underflowBound_nonneg (R := R)) hn
  unfold sumRelError; positivity

variable {R}

/-- Each shifted exponential is within `ε` of `exp (xᵢ - m)` (prototype `expShift_err`). -/
theorem exp_sub_error_le_of_huge_spread {m x : R} (hmx : toReal x ≤ toReal m)
    (hd : ROps.IsFinite (x - m)) (he : ROps.IsFinite (ROps.exp (x - m)))
    (hu2 : unitRoundoff R ≤ 1 / 2) :
    |toReal (ROps.exp (x - m)) - Real.exp (toReal x - toReal m)| ≤ termErrorOfHugeSpread R := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  obtain ⟨hdp, hexp⟩ := Real.exp_sub_exp_le_of_perturb (t := toReal x - toReal m)
    (d := toReal (x - m)) (by linarith) hu hu2 (LawfulRoundingROps.sub_error_le hd)
  have h1 := ElementaryFnAccuracy.exp_error_le hd he
  have hd1 : Real.exp (toReal (x - m)) ≤ 1 := Real.exp_le_one_iff.mpr hdp
  rw [abs_of_pos (Real.exp_pos _)] at h1
  have hb := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have : ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R *
        Real.exp (toReal (x - m)) ≤ ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp *
          unitRoundoff R := by
    have := mul_le_mul_of_nonneg_left hd1 (mul_nonneg hb hu); linarith
  calc |toReal (ROps.exp (x - m)) - Real.exp (toReal x - toReal m)|
      ≤ |toReal (ROps.exp (x - m)) - Real.exp (toReal (x - m))|
        + |Real.exp (toReal (x - m)) - Real.exp (toReal x - toReal m)| := abs_sub_le _ _ _
    _ ≤ _ := by unfold termErrorOfHugeSpread; linarith

/-- Each shifted exponential is within a relative `ε_rel` of `exp (xᵢ - m)` plus `η`, for a spread
bound `A` (prototype `expShift_err_rel`). -/
theorem exp_sub_error_le {m x : R} {A : ℝ} (hmx : toReal x ≤ toReal m)
    (hA : toReal m - toReal x ≤ A) (hd : ROps.IsFinite (x - m))
    (he : ROps.IsFinite (ROps.exp (x - m))) :
    |toReal (ROps.exp (x - m)) - Real.exp (toReal x - toReal m)| ≤
      termError R A * Real.exp (toReal x - toReal m) + underflowBound R := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  set t := toReal x - toReal m
  have ht : t ≤ 0 := by linarith
  have hta : |t| ≤ A := by rw [abs_of_nonpos ht]; linarith
  have hp := Real.exp_sub_exp_le_mul_of_perturb (d := toReal (x - m)) ht hu
    (LawfulRoundingROps.sub_error_le hd)
  have hρ : unitRoundoff R * |t| * Real.exp (unitRoundoff R * |t|) ≤ shiftPerturbation R A := by
    unfold shiftPerturbation
    have h1 := Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hta hu)
    have h2 := mul_le_mul_of_nonneg_left hta hu
    exact mul_le_mul h2 h1 (Real.exp_pos _).le (mul_nonneg hu (le_trans (abs_nonneg _) hta))
  have hE := Real.exp_pos t
  have hp' : |Real.exp (toReal (x - m)) - Real.exp t| ≤ shiftPerturbation R A * Real.exp t :=
    hp.trans (mul_le_mul_of_nonneg_right hρ hE.le)
  have h1 := ElementaryFnAccuracy.exp_error_le hd he
  rw [abs_of_pos (Real.exp_pos _)] at h1
  have hb := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have hd1 : Real.exp (toReal (x - m)) ≤ (1 + shiftPerturbation R A) * Real.exp t := by
    have := (abs_le.mp hp').2; linarith
  have : ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R *
        Real.exp (toReal (x - m)) ≤ ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp *
          unitRoundoff R * ((1 + shiftPerturbation R A) * Real.exp t) :=
    mul_le_mul_of_nonneg_left hd1 (mul_nonneg hb hu)
  calc |toReal (ROps.exp (x - m)) - Real.exp t|
      ≤ |toReal (ROps.exp (x - m)) - Real.exp (toReal (x - m))|
        + |Real.exp (toReal (x - m)) - Real.exp t| := abs_sub_le _ _ _
    _ ≤ _ := by unfold termError; nlinarith

end NumLean.LogSumExp

namespace NumLean.Tensor

open NumLean.Rounding

section Bounds

namespace LogSumExp

open NumLean.LogSumExp

variable {R : Type} [ROps R] [ToReal R] [ElementaryFnAccuracy R] [LawfulRoundingROps R]
variable {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {n : ℕ}
  (x : Tensor R (Fin (n + 1)))

omit [ElementaryFnAccuracy R] in
/-- `S' = Σ exp (xᵢ - m) ≥ 1`: the term at the maximum is `1`. -/
theorem one_le_sum_exp_sub_maxEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    1 ≤ ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) := by
  obtain ⟨i₀, hi₀⟩ := exists_toReal_maxEntry_eq x hx
  have : Real.exp (toReal x[i₀] - toReal x.maxEntry) = 1 := by rw [hi₀]; simp
  rw [← this]
  exact Finset.single_le_sum (f := fun i : Fin (n + 1) => Real.exp (toReal x[i] - toReal x.maxEntry))
    (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)

omit [ElementaryFnAccuracy R] in
/-- A finite shifted sum has finite shifted terms. -/
theorem isFinite_exp_sub_of_isFinite_sumExpSub (m : R) (hs : ROps.IsFinite (sumExpSub x m))
    (i : Fin (n + 1)) : ROps.IsFinite (ROps.exp (x[i] - m)) := by
  rw [sumExpSub, Fin.foldl_eq_finRange_foldl] at hs
  exact ((LawfulRoundingROps.isRoundingModel (R := R)).isFinite_of_isFinite_foldl_add
    (List.finRange (n + 1)) (fun i : Fin (n + 1) => ROps.exp (x[i] - m)) 0 hs).2 i
    (List.mem_finRange i)

/-- **The shifted sum, uniform version** (prototype `sumShift_err`): `S' ≥ 1` and
`|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'`, `S' = Σ exp (xᵢ - m)`, `m = max xᵢ`. -/
theorem sumExpSub_error_le_of_huge_spread
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry)) (hu2 : unitRoundoff R ≤ 1 / 2)
    (hn : GammaValid (unitRoundoff R) n) :
    1 ≤ ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) ∧
      |toReal (sumExpSub x x.maxEntry) -
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry)| ≤
        sumRelErrorOfHugeSpread R (n + 1) *
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) := by
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  set m := x.maxEntry
  set S := ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal m)
  have hS1 : 1 ≤ S := one_le_sum_exp_sub_maxEntry x hx
  refine ⟨hS1, ?_⟩
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hε := termErrorOfHugeSpread_nonneg R
  have hs' := hs
  rw [sumExpSub, Fin.foldl_eq_finRange_foldl] at hs'
  have h := Rounding.foldl_zero_add_error_le_of_approx
    (LawfulRoundingROps.isRoundingModel (R := R)) (List.finRange (n + 1))
    (fun i : Fin (n + 1) => ROps.exp (x[i] - m))
    (fun i : Fin (n + 1) => Real.exp (toReal x[i] - toReal m))
    (fun _ => termErrorOfHugeSpread R)
    (fun i _ hi => exp_sub_error_le_of_huge_spread (hle i) (hd i) hi hu2) hs' (by simpa using hn)
  have hSum : ∀ f : Fin (n + 1) → ℝ, ((List.finRange (n + 1)).map f).sum = ∑ i, f i := fun f =>
    (Fin.sum_univ_def f).symm
  simp only [hSum, List.length_finRange, Nat.add_sub_cancel] at h
  have e1 : ∑ i : Fin (n + 1), (|Real.exp (toReal x[i] - toReal m)| + termErrorOfHugeSpread R) =
      S + (n + 1 : ℕ) * termErrorOfHugeSpread R := by
    simp only [abs_of_pos (Real.exp_pos _)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have e2 : ∑ _i : Fin (n + 1), termErrorOfHugeSpread R =
      (n + 1 : ℕ) * termErrorOfHugeSpread R := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e1, e2] at h
  rw [sumExpSub, Fin.foldl_eq_finRange_foldl]
  refine h.trans ?_
  have hγ := Rounding.gamma_nonneg hu hn
  have hNε : 0 ≤ ((n + 1 : ℕ) : ℝ) * termErrorOfHugeSpread R := by positivity
  unfold sumRelErrorOfHugeSpread
  simp only [Nat.add_sub_cancel]
  nlinarith [mul_nonneg hγ hNε, mul_le_mul_of_nonneg_left hS1 (mul_nonneg hγ hNε),
    mul_le_mul_of_nonneg_left hS1 hNε]

/-- **The shifted sum, spread version** (prototype `sumShift_err_rel`): for a spread bound
`A ≥ max xᵢ - xᵢ`, `S' ≥ 1` and `|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'` with the smaller
`θ = LogSumExp.sumRelError R (n + 1) A`. -/
theorem sumExpSub_error_le {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ i : Fin (n + 1), toReal x.maxEntry - toReal x[i] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry))
    (hn : GammaValid (unitRoundoff R) n) :
    1 ≤ ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) ∧
      |toReal (sumExpSub x x.maxEntry) -
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry)| ≤
        sumRelError R (n + 1) A *
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) := by
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  set m := x.maxEntry
  set S := ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal m)
  have hS1 : 1 ≤ S := one_le_sum_exp_sub_maxEntry x hx
  refine ⟨hS1, ?_⟩
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  set er := termError R A
  have her : 0 ≤ er := termError_nonneg R hA0
  have hs' := hs
  rw [sumExpSub, Fin.foldl_eq_finRange_foldl] at hs'
  have h := Rounding.foldl_zero_add_error_le_of_approx
    (LawfulRoundingROps.isRoundingModel (R := R)) (List.finRange (n + 1))
    (fun i : Fin (n + 1) => ROps.exp (x[i] - m))
    (fun i : Fin (n + 1) => Real.exp (toReal x[i] - toReal m))
    (fun i : Fin (n + 1) => er * Real.exp (toReal x[i] - toReal m) + underflowBound R)
    (fun i _ hi => exp_sub_error_le (hle i) (hA i) (hd i) hi) hs' (by simpa using hn)
  have hSum : ∀ f : Fin (n + 1) → ℝ, ((List.finRange (n + 1)).map f).sum = ∑ i, f i := fun f =>
    (Fin.sum_univ_def f).symm
  simp only [hSum, List.length_finRange, Nat.add_sub_cancel] at h
  have e1 : ∑ i : Fin (n + 1), (|Real.exp (toReal x[i] - toReal m)| +
      (er * Real.exp (toReal x[i] - toReal m) + underflowBound R)) =
      (1 + er) * S + (n + 1 : ℕ) * underflowBound R := by
    simp only [abs_of_pos (Real.exp_pos _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : ∑ i : Fin (n + 1), (er * Real.exp (toReal x[i] - toReal m) + underflowBound R) =
      er * S + (n + 1 : ℕ) * underflowBound R := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [e1, e2] at h
  rw [sumExpSub, Fin.foldl_eq_finRange_foldl]
  refine h.trans ?_
  have hγ := Rounding.gamma_nonneg hu hn
  have hNη : 0 ≤ ((n + 1 : ℕ) : ℝ) * underflowBound R := by positivity
  unfold sumRelError Rounding.loopUnderflow
  simp only [Nat.add_sub_cancel]
  nlinarith [mul_nonneg hγ hNη, mul_le_mul_of_nonneg_left hS1
    (mul_nonneg (by positivity : (0 : ℝ) ≤ 1 + Rounding.gamma (unitRoundoff R) n) hNη)]

omit [ElementaryFnAccuracy R] in
/-- The per-term spread bound `max xᵢ - xᵢ ≤ A` from the data spread `xᵢ - xⱼ ≤ A`: the maximum is
attained. -/
theorem maxEntry_sub_le_of_spread_le {A : ℝ}
    (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i])
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A) (i : Fin (n + 1)) :
    toReal x.maxEntry - toReal x[i] ≤ A := by
  obtain ⟨i₀, hi₀⟩ := exists_toReal_maxEntry_eq x hx
  rw [hi₀]
  exact hA i₀ i

/-- **`logsumexp` from a bound on the shifted sum** (prototype `lseShift_core`): from `S' ≥ 1` and
`|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'` with `θ < 1`,
`|fl(lse x) - log Σ exp xᵢ| ≤ u |L| + (1 + u) ((1 + b' u) θ/(1-θ) + b' u log N + η)`,
`L = log Σ exp xᵢ`, `b'` the `log` budget and `N = n + 1`. -/
theorem logSumExp_error_le_of_sum_error_le (θ : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry))
    (hfin : ROps.IsFinite (logSumExp x))
    (hS1 : 1 ≤ ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry))
    (herr : |toReal (sumExpSub x x.maxEntry) -
        ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry)| ≤
      θ * ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry)) :
    |toReal (logSumExp x) - Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| ≤
      unitRoundoff R * |Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| +
        (1 + unitRoundoff R) *
          ((1 + ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R) *
              (θ / (1 - θ)) +
            ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R *
              Real.log (n + 1) + underflowBound R) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  set m := x.maxEntry
  set S := ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal m)
  set ŝ := toReal (sumExpSub x m)
  have hS : 0 < S := by linarith
  obtain ⟨hmfin, hlfin⟩ := LawfulRoundingROps.isFinite_add hfin
  have hlog := ElementaryFnAccuracy.log_error_le hs hlfin
  change |toReal (ROps.log (sumExpSub x m)) - Real.log ŝ| ≤
    ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R * |Real.log ŝ| +
      underflowBound R at hlog
  set l := toReal (ROps.log (sumExpSub x m))
  set B := ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R
  have hB : 0 ≤ B := mul_nonneg (ElementaryFnAccuracy.ulpBudget_nonneg _) hu
  have hs0 : (1 - θ) * S ≤ ŝ := by have := (abs_le.mp herr).1; nlinarith
  have hs0' : 0 < ŝ := lt_of_lt_of_le (by nlinarith) hs0
  set δ := θ / (1 - θ)
  have hδ : |Real.log ŝ - Real.log S| ≤ δ := by
    refine (Real.abs_log_sub_log_le hs0' hS).trans ?_
    have hmin : (1 - θ) * S ≤ min ŝ S := le_min hs0 (by nlinarith)
    calc |ŝ - S| / min ŝ S ≤ θ * S / ((1 - θ) * S) :=
          div_le_div₀ (by positivity) herr (by nlinarith) hmin
      _ = δ := mul_div_mul_right _ _ hS.ne'
  have hlogS : 0 ≤ Real.log S := Real.log_nonneg hS1
  have hlogS' : Real.log S ≤ Real.log (n + 1) := by
    apply Real.log_le_log hS
    calc S ≤ ∑ _i : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Real.exp_le_one_iff.mpr (by linarith [hle i])
      _ = n + 1 := by simp
  have hl : |l - Real.log S| ≤ (1 + B) * δ + B * Real.log S + underflowBound R := by
    have h1 : |Real.log ŝ| ≤ Real.log S + δ := by
      have := abs_sub_abs_le_abs_sub (Real.log ŝ) (Real.log S)
      rw [abs_of_nonneg hlogS] at this; linarith
    have := abs_sub_le l (Real.log ŝ) (Real.log S)
    have := mul_le_mul_of_nonneg_left h1 hB
    nlinarith
  have hadd := LawfulRoundingROps.add_error_le hfin
  change |toReal (logSumExp x) - (toReal m + l)| ≤ unitRoundoff R * |toReal m + l| at hadd
  have hL : Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i])) = toReal m + Real.log S := by
    have := Real.logSumExp_sub_const (fun i : Fin (n + 1) => toReal x[i]) (toReal m)
    simp only [Real.logSumExp] at this
    linarith
  rw [hL]
  have h2 : |toReal m + l| ≤ |toReal m + Real.log S| + |l - Real.log S| := by
    have := abs_add_le (toReal m + Real.log S) (l - Real.log S)
    rw [show toReal m + Real.log S + (l - Real.log S) = toReal m + l by ring] at this; exact this
  have h3 : |toReal (logSumExp x) - (toReal m + Real.log S)|
      ≤ |toReal (logSumExp x) - (toReal m + l)| + |l - Real.log S| := by
    have := abs_add_le (toReal (logSumExp x) - (toReal m + l)) (l - Real.log S)
    rw [show toReal (logSumExp x) - (toReal m + l) + (l - Real.log S)
      = toReal (logSumExp x) - (toReal m + Real.log S) by ring] at this; exact this
  have h4 : unitRoundoff R * |toReal m + l| ≤
      unitRoundoff R * (|toReal m + Real.log S| + |l - Real.log S|) :=
    mul_le_mul_of_nonneg_left h2 hu
  have h5 : B * Real.log S ≤ B * Real.log (n + 1) := mul_le_mul_of_nonneg_left hlogS' hB
  have hδ0 : 0 ≤ δ := div_nonneg hθ0 (by linarith)
  nlinarith [abs_nonneg (l - Real.log S)]

omit [ElementaryFnAccuracy R] in
/-- **`softmax` from a bound on the shifted sum** (prototype `softmaxShift_core`): from `S' ≥ 1`,
`|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'` with `θ < 1` and a term bound `|êᵢ - Eᵢ| ≤ α Eᵢ + β`,
`|fl(softmax x i) - pᵢ| ≤ (1 + u) ((α + θ) pᵢ + β)/(1 - θ) + u pᵢ + η`,
`pᵢ = exp xᵢ / Σ exp xⱼ`. -/
theorem softmax_error_le_of_sum_error_le (θ α β : ℝ) (hθ0 : 0 ≤ θ) (hθ : θ < 1) (hα : 0 ≤ α)
    (hβ : 0 ≤ β)
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry))
    (i : Fin (n + 1)) (hfin : ROps.IsFinite (softmax x)[i])
    (hS1 : 1 ≤ ∑ j : Fin (n + 1), Real.exp (toReal x[j] - toReal x.maxEntry))
    (herr : |toReal (sumExpSub x x.maxEntry) -
        ∑ j : Fin (n + 1), Real.exp (toReal x[j] - toReal x.maxEntry)| ≤
      θ * ∑ j : Fin (n + 1), Real.exp (toReal x[j] - toReal x.maxEntry))
    (hterm : ROps.IsFinite (ROps.exp (x[i] - x.maxEntry)) →
      |toReal (ROps.exp (x[i] - x.maxEntry)) - Real.exp (toReal x[i] - toReal x.maxEntry)| ≤
        α * Real.exp (toReal x[i] - toReal x.maxEntry) + β) :
    |toReal (softmax x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])| ≤
      (1 + unitRoundoff R) *
          (((α + θ) * (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) + β) /
            (1 - θ)) +
        unitRoundoff R * (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) +
        underflowBound R := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  set m := x.maxEntry
  set S := ∑ j : Fin (n + 1), Real.exp (toReal x[j] - toReal m)
  set ŝ := toReal (sumExpSub x m)
  have hS : 0 < S := by linarith
  set E := Real.exp (toReal x[i] - toReal m)
  have hent : (softmax x)[i] = ROps.exp (x[i] - m) / sumExpSub x m := by
    simp [softmax, m]
  rw [hent] at hfin ⊢
  have hp : Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j]) = E / S := by
    have : ∑ j : Fin (n + 1), Real.exp (toReal x[j]) = Real.exp (toReal m) * S := by
      rw [Finset.mul_sum]; congr 1; funext j; rw [← Real.exp_add]; ring_nf
    rw [this, show Real.exp (toReal x[i]) = Real.exp (toReal m) * E by
      rw [← Real.exp_add]; ring_nf]
    field_simp
  rw [hp]
  set p := E / S
  have hE : 0 < E := Real.exp_pos _
  have hp0 : 0 ≤ p := by positivity
  have hefin : ROps.IsFinite (ROps.exp (x[i] - m)) :=
    isFinite_exp_sub_of_isFinite_sumExpSub x m hs i
  have he := hterm hefin
  set ê := toReal (ROps.exp (x[i] - m))
  have hdiv := LawfulRoundingROps.div_error_le hefin hs hfin
  have hs0 : (1 - θ) * S ≤ ŝ := by have := (abs_le.mp herr).1; nlinarith
  have hs0' : 0 < ŝ := lt_of_lt_of_le (by nlinarith) hs0
  have hΔ : |ê / ŝ - p| ≤ ((α + θ) * p + β) / (1 - θ) := by
    have : ê / ŝ - p = ((ê - E) * S - E * (ŝ - S)) / (ŝ * S) := by
      simp only [p]; field_simp; ring
    rw [this, abs_div, abs_of_pos (mul_pos hs0' hS)]
    have hnum : |(ê - E) * S - E * (ŝ - S)| ≤ (α * E + β) * S + E * (θ * S) := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_pos hE]
      have := mul_le_mul_of_nonneg_right he hS.le
      have := mul_le_mul_of_nonneg_left herr hE.le
      linarith
    have hden : (1 - θ) * S * S ≤ ŝ * S := mul_le_mul_of_nonneg_right hs0 hS.le
    have h1θ : 0 < 1 - θ := by linarith
    calc |(ê - E) * S - E * (ŝ - S)| / (ŝ * S)
        ≤ ((α * E + β) * S + E * (θ * S)) / ((1 - θ) * S * S) :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = ((α + θ) * p + β / S) / (1 - θ) := by simp only [p]; field_simp; ring
      _ ≤ ((α + θ) * p + β) / (1 - θ) := by
          gcongr
          exact div_le_self hβ hS1
  set Δ := ((α + θ) * p + β) / (1 - θ)
  have h1 : |ê / ŝ| ≤ p + Δ := by
    have := abs_sub_abs_le_abs_sub (ê / ŝ) p
    rw [abs_of_nonneg hp0] at this; linarith
  have h2 := abs_sub_le (toReal (ROps.exp (x[i] - m) / sumExpSub x m)) (ê / ŝ) p
  have h3 : unitRoundoff R * |ê / ŝ| ≤ unitRoundoff R * (p + Δ) :=
    mul_le_mul_of_nonneg_left h1 hu
  nlinarith

end LogSumExp

end Bounds

section ShiftedBounds

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R] [ElementaryFnAccuracy R] {n : ℕ} (x : Tensor R (Fin (n + 1)))

/-- **Max-shifted `logsumexp`, uniform version** (prototype `lseShift_err`): no assumption on the
spread of `x`. With `θ = LogSumExp.sumRelErrorOfHugeSpread R (n + 1) < 1`,
`|fl(lse x) - log Σ exp xᵢ| ≤ u |L| + (1 + u) ((1 + b' u) θ/(1-θ) + b' u log (n+1) + η)`. -/
theorem logSumExp_error_le_of_huge_spread
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry))
    (hfin : ROps.IsFinite (logSumExp x)) (hu2 : unitRoundoff R ≤ 1 / 2)
    (hn : GammaValid (unitRoundoff R) n)
    (hθ : LogSumExp.sumRelErrorOfHugeSpread R (n + 1) < 1) :
    |toReal (logSumExp x) - Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| ≤
      unitRoundoff R * |Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| +
        (1 + unitRoundoff R) *
          ((1 + ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R) *
              (LogSumExp.sumRelErrorOfHugeSpread R (n + 1) /
                (1 - LogSumExp.sumRelErrorOfHugeSpread R (n + 1))) +
            ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R *
              Real.log (n + 1) + underflowBound R) := by
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le_of_huge_spread x hd hs hu2 hn
  exact LogSumExp.logSumExp_error_le_of_sum_error_le x _
    (LogSumExp.sumRelErrorOfHugeSpread_nonneg R (by simpa using hn)) hθ hd hs hfin hS1 herr

/-- **Max-shifted `softmax`, uniform version** (prototype `softmaxShift_err`): absolute error of
`pᵢ = exp xᵢ / Σ exp xⱼ`, with `ε = LogSumExp.termErrorOfHugeSpread R`,
`θ = LogSumExp.sumRelErrorOfHugeSpread R (n + 1) < 1`:
`|fl(softmax x i) - pᵢ| ≤ (1 + u) (ε + θ pᵢ)/(1 - θ) + u pᵢ + η`. -/
theorem softmax_error_le_of_huge_spread
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry))
    (i : Fin (n + 1)) (hfin : ROps.IsFinite (softmax x)[i])
    (hu2 : unitRoundoff R ≤ 1 / 2) (hn : GammaValid (unitRoundoff R) n)
    (hθ : LogSumExp.sumRelErrorOfHugeSpread R (n + 1) < 1) :
    |toReal (softmax x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])| ≤
      (1 + unitRoundoff R) *
          ((LogSumExp.termErrorOfHugeSpread R +
              LogSumExp.sumRelErrorOfHugeSpread R (n + 1) *
                (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j]))) /
            (1 - LogSumExp.sumRelErrorOfHugeSpread R (n + 1))) +
        unitRoundoff R * (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) +
        underflowBound R := by
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le_of_huge_spread x hd hs hu2 hn
  have hε := LogSumExp.termErrorOfHugeSpread_nonneg R
  have := LogSumExp.softmax_error_le_of_sum_error_le x _ 0 _
    (LogSumExp.sumRelErrorOfHugeSpread_nonneg R (by simpa using hn)) hθ le_rfl hε hs i hfin hS1
    herr (fun he => by simpa using LogSumExp.exp_sub_error_le_of_huge_spread (hle i) (hd i) he hu2)
  refine this.trans (le_of_eq ?_)
  ring

/-- **Max-shifted `logsumexp`, spread version** (prototype `lseShift_err_rel`): for a bound
`A ≥ xᵢ - xⱼ` on the spread of the data and `θ = LogSumExp.sumRelError R (n + 1) A < 1`,
`|fl(lse x) - log Σ exp xᵢ| ≤ u |L| + (1 + u) ((1 + b' u) θ/(1-θ) + b' u log (n+1) + η)`,
about `u |L| + (N + b + A) u + b' u log N`: as good as the naive bound but valid for all
inputs. -/
theorem logSumExp_error_le (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry))
    (hfin : ROps.IsFinite (logSumExp x)) (hn : GammaValid (unitRoundoff R) n)
    (hθ : LogSumExp.sumRelError R (n + 1) A < 1) :
    |toReal (logSumExp x) - Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| ≤
      unitRoundoff R * |Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| +
        (1 + unitRoundoff R) *
          ((1 + ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R) *
              (LogSumExp.sumRelError R (n + 1) A / (1 - LogSumExp.sumRelError R (n + 1) A)) +
            ElementaryFnAccuracy.ulpBudget R ElementaryFn.log * unitRoundoff R *
              Real.log (n + 1) + underflowBound R) := by
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le x hA0
    (LogSumExp.maxEntry_sub_le_of_spread_le x hx hA) hd hs hn
  exact LogSumExp.logSumExp_error_le_of_sum_error_le x _
    (LogSumExp.sumRelError_nonneg R hA0 (by simpa using hn)) hθ hd hs hfin hS1 herr

/-- **Max-shifted `softmax`, spread version** (prototype `softmaxShift_err_rel`): for a bound
`A ≥ xᵢ - xⱼ` on the spread of the data, `ε = LogSumExp.termError R A` and
`θ = LogSumExp.sumRelError R (n + 1) A < 1`,
`|fl(softmax x i) - pᵢ| ≤ (1 + u) ((ε + θ) pᵢ + η)/(1 - θ) + u pᵢ + η`: relative in
`pᵢ = exp xᵢ / Σ exp xⱼ` up to underflow. -/
theorem softmax_error_le (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry))
    (i : Fin (n + 1)) (hfin : ROps.IsFinite (softmax x)[i])
    (hn : GammaValid (unitRoundoff R) n) (hθ : LogSumExp.sumRelError R (n + 1) A < 1) :
    |toReal (softmax x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])| ≤
      (1 + unitRoundoff R) *
          (((LogSumExp.termError R A + LogSumExp.sumRelError R (n + 1) A) *
                (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) +
              underflowBound R) /
            (1 - LogSumExp.sumRelError R (n + 1) A)) +
        unitRoundoff R * (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) +
        underflowBound R := by
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  have hA' := LogSumExp.maxEntry_sub_le_of_spread_le x hx hA
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le x hA0 hA' hd hs hn
  exact LogSumExp.softmax_error_le_of_sum_error_le x _ _ _
    (LogSumExp.sumRelError_nonneg R hA0 (by simpa using hn)) hθ (LogSumExp.termError_nonneg R hA0)
    (LawfulRoundingROps.underflowBound_nonneg (R := R)) hs i hfin hS1 herr
    (fun he => LogSumExp.exp_sub_error_le (hle i) (hA' i) (hd i) he)

end ShiftedBounds

end NumLean.Tensor
