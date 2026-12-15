/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.AlgorithmsLemmas

@[expose] public section

open NumLean.Tensor.Lemmas
/-!
# The proofs of the `logsumexp` and `softmax` error bounds

The proofs of `Tensor.Lemmas.logSumExpNaive_error_le`, `Tensor.Lemmas.softmaxNaive_error_le`,
`Tensor.Lemmas.softmax_error_le_of_huge_spread` and `Tensor.Lemmas.softmax_error_le`
(`NumLean/Rounding/Algorithms.lean`), as the theorems of the same names in
`NumLean.Internal.Tensor`, from the error constants and lemmas of `NumLean/Rounding/AlgorithmsLemmas.lean`.
-/

namespace NumLean.Internal.Tensor

open NumLean.Tensor NumLean.Rounding

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R] [ElementaryFnAccuracy R]

section Bounds

/-- Facts shared by `logSumExpNaive_error_le` and `softmaxNaive_error_le`. -/
private theorem sumExp_facts {n : ℕ} (x : R^[n]) (hx : ∀ i : Fin n, ROps.IsFinite x[i])
    (hs : ROps.IsFinite x.sumExp) (hn : GammaValid (unitRoundoff R) (n - 1)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ i, Real.exp (toRealVec x i)
    let ŝ := toReal x.sumExp
    let θ := LogSumExpNaive.sumRelError R n
    let D := Rounding.loopUnderflow u η n
    let M := (1 - θ) * S - D
    0 < M → 0 < S ∧ M ≤ S ∧ M ≤ ŝ ∧ 0 ≤ θ * S + D ∧ |ŝ - S| ≤ θ * S + D := by
  intro u η S ŝ θ D M hM
  have hθ : 0 ≤ θ := LogSumExpNaive.sumRelError_nonneg R hn
  have hD : 0 ≤ D := Rounding.loopUnderflow_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
    (LawfulRoundingROps.underflowBound_nonneg (R := R)) hn
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ => (Real.exp_pos _).le
  have herr : |ŝ - S| ≤ θ * S + D := sumExp_error_le x hx hs hn
  have hMdef : M = (1 - θ) * S - D := rfl
  have hS : 0 < S := by
    rcases eq_or_lt_of_le hS0 with h | h
    · rw [← h] at hMdef; linarith
    · exact h
  have := (abs_le.mp herr).1
  refine ⟨hS, by nlinarith, by linarith, by positivity, herr⟩

/-- The proof of `Tensor.Lemmas.logSumExpNaive_error_le` (`NumLean/Rounding/Algorithms.lean`). -/
theorem logSumExpNaive_error_le {n : ℕ} (x : R^[n])
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite x.sumExp)
    (hfin : ROps.IsFinite x.logSumExpNaive) (hn : GammaValid (unitRoundoff R) (n - 1)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let b' := ElementaryFnAccuracy.ulpBudget R ElementaryFn.log
    let S := ∑ i, Real.exp (toRealVec x i)
    let L := Real.logSumExp (toRealVec x)
    let θ := LogSumExpNaive.sumRelError R n
    let D := Rounding.loopUnderflow u η n
    let M := (1 - θ) * S - D
    0 < M →
      |toReal x.logSumExpNaive - L| ≤ (1 + b' * u) * ((θ * S + D) / M) + b' * u * |L| + η := by
  intro u η b' S L θ D M hM
  obtain ⟨hS, hMS, hMs, h0, herr⟩ :
      0 < S ∧ M ≤ S ∧ M ≤ toReal x.sumExp ∧ 0 ≤ θ * S + D ∧
        |toReal x.sumExp - S| ≤ θ * S + D :=
    sumExp_facts x hx hs hn hM
  set ŝ := toReal x.sumExp
  have hL : L = Real.log S := rfl
  have hB : 0 ≤ b' * u := mul_nonneg (ElementaryFnAccuracy.ulpBudget_nonneg _)
    (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
  have hlog : |toReal x.logSumExpNaive - Real.log ŝ| ≤ b' * u * |Real.log ŝ| + η :=
    ElementaryFnAccuracy.log_error_le hs hfin
  have hs0 : 0 < ŝ := lt_of_lt_of_le hM hMs
  have hδ : |Real.log ŝ - L| ≤ (θ * S + D) / M :=
    (Real.abs_log_sub_log_le hs0 hS).trans (div_le_div₀ h0 herr hM (le_min hMs hMS))
  set δ := (θ * S + D) / M
  have h1 : |Real.log ŝ| ≤ |L| + δ := by
    have := abs_sub_abs_le_abs_sub (Real.log ŝ) L; linarith
  have h2 : |toReal x.logSumExpNaive - L|
      ≤ |toReal x.logSumExpNaive - Real.log ŝ| + |Real.log ŝ - L| := abs_sub_le _ _ _
  have h3 : b' * u * |Real.log ŝ| ≤ b' * u * (|L| + δ) := mul_le_mul_of_nonneg_left h1 hB
  nlinarith

/-- The proof of `Tensor.Lemmas.softmaxNaive_error_le` (`NumLean/Rounding/Algorithms.lean`). -/
theorem softmaxNaive_error_le {n : ℕ} (x : R^[n])
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite x.sumExp)
    (i : Fin n) (hfin : ROps.IsFinite x.softmaxNaive[i])
    (hn : GammaValid (unitRoundoff R) (n - 1)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let b := ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp
    let S := ∑ j, Real.exp (toRealVec x j)
    let E := Real.exp (toRealVec x i)
    let σ := Real.softmax (toRealVec x) i
    let θ := LogSumExpNaive.sumRelError R n
    let D := Rounding.loopUnderflow u η n
    let M := (1 - θ) * S - D
    0 < M →
      |toReal x.softmaxNaive[i] - σ| ≤
        (1 + u) * (((b * u + θ) * E * S + η * S + E * D) / (M * S)) + u * σ + η := by
  intro u η b S E σ θ D M hM
  obtain ⟨hS, hMS, hMs, -, herr⟩ :
      0 < S ∧ M ≤ S ∧ M ≤ toReal x.sumExp ∧ 0 ≤ θ * S + D ∧
        |toReal x.sumExp - S| ≤ θ * S + D :=
    sumExp_facts x hx hs hn hM
  set ŝ := toReal x.sumExp
  have hσ : σ = E / S := rfl
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη : 0 ≤ η := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hb : 0 ≤ b := ElementaryFnAccuracy.ulpBudget_nonneg (R := R) ElementaryFn.exp
  have hθ : 0 ≤ θ := LogSumExpNaive.sumRelError_nonneg R hn
  have hD : 0 ≤ D := Rounding.loopUnderflow_nonneg hu hη hn
  have hE : 0 < E := Real.exp_pos _
  have hent : x.softmaxNaive[i] = ROps.exp x[i] / x.sumExp := by
    simp [softmaxNaive]
  rw [hent] at hfin ⊢
  have hefin : ROps.IsFinite (ROps.exp x[i]) := isFinite_exp_of_isFinite_sumExp x hs i
  have hexp : |toReal (ROps.exp x[i]) - E| ≤ b * u * E + η := by
    have := ElementaryFnAccuracy.exp_error_le (hx i) hefin
    rwa [abs_of_pos (Real.exp_pos _)] at this
  set ê := toReal (ROps.exp x[i])
  have hdiv : |toReal (ROps.exp x[i] / x.sumExp) - ê / ŝ| ≤ u * |ê / ŝ| + η :=
    LawfulRoundingROps.div_error_le hefin hs hfin
  have hs0 : 0 < ŝ := lt_of_lt_of_le hM hMs
  have hΔ : |ê / ŝ - E / S| ≤ ((b * u + θ) * E * S + η * S + E * D) / (M * S) := by
    have : ê / ŝ - E / S = (ê * S - E * ŝ) / (ŝ * S) := by field_simp
    rw [this, abs_div, abs_of_pos (mul_pos hs0 hS)]
    have hnum : |ê * S - E * ŝ| ≤ (b * u + θ) * E * S + η * S + E * D := by
      have : ê * S - E * ŝ = (ê - E) * S - E * (ŝ - S) := by ring
      rw [this]
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_pos hE]
      have := mul_le_mul_of_nonneg_right hexp hS.le
      have := mul_le_mul_of_nonneg_left herr hE.le
      nlinarith
    have hnum0 : 0 ≤ (b * u + θ) * E * S + η * S + E * D := by positivity
    calc |ê * S - E * ŝ| / (ŝ * S) ≤ _ / (ŝ * S) := by gcongr
      _ ≤ _ := div_le_div_of_nonneg_left hnum0 (mul_pos hM hS)
        (mul_le_mul_of_nonneg_right hMs hS.le)
  set Δ := ((b * u + θ) * E * S + η * S + E * D) / (M * S)
  rw [hσ]
  have h1 : |ê / ŝ| ≤ E / S + Δ := by
    have := abs_sub_abs_le_abs_sub (ê / ŝ) (E / S)
    rw [abs_of_pos (div_pos hE hS)] at this; linarith
  have h2 : |toReal (ROps.exp x[i] / x.sumExp) - E / S| ≤
      |toReal (ROps.exp x[i] / x.sumExp) - ê / ŝ| + |ê / ŝ - E / S| := abs_sub_le _ _ _
  have h3 : u * |ê / ŝ| ≤ u * (E / S + Δ) := mul_le_mul_of_nonneg_left h1 hu
  nlinarith

end Bounds

section ShiftedBounds

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [KernelLang.KernelOps R] {n : ℕ} (x : R^[n + 1])

/-- The proof of `Tensor.Lemmas.softmax_error_le_of_huge_spread` (`NumLean/Rounding/Algorithms.lean`). -/
theorem softmax_error_le_of_huge_spread
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry))
    (i : Fin (n + 1)) (hfin : ROps.IsFinite x.softmax[i])
    (hu2 : unitRoundoff R ≤ 1 / 2) (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let p := Real.softmax (toRealVec x) i
    let ε := LogSumExp.termErrorOfHugeSpread R
    let θ := LogSumExp.sumRelErrorOfHugeSpread R (n + 1)
    θ < 1 →
      |toReal x.softmax[i] - p| ≤ (1 + u) * ((ε + θ * p) / (1 - θ)) + u * p + η := by
  intro u η p ε θ hθ
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le_of_huge_spread x hd hs hu2 hn
  have hε : 0 ≤ ε := LogSumExp.termErrorOfHugeSpread_nonneg R
  have := LogSumExp.softmax_error_le_of_sum_error_le x θ 0 ε
    (LogSumExp.sumRelErrorOfHugeSpread_nonneg R (by simpa using hn)) le_rfl hε hs i hfin hθ hS1
    herr (fun he => by simpa using LogSumExp.exp_sub_error_le_of_huge_spread (hle i) (hd i) he hu2)
  refine this.trans (le_of_eq ?_)
  ring

/-- The proof of `Tensor.Lemmas.softmax_error_le` (`NumLean/Rounding/Algorithms.lean`). -/
theorem softmax_error_le (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry))
    (i : Fin (n + 1)) (hfin : ROps.IsFinite x.softmax[i])
    (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let p := Real.softmax (toRealVec x) i
    let ε := LogSumExp.termError R A
    let θ := LogSumExp.sumRelError R (n + 1) A
    θ < 1 →
      |toReal x.softmax[i] - p| ≤ (1 + u) * (((ε + θ) * p + η) / (1 - θ)) + u * p + η := by
  intro u η p ε θ hθ
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  have hA' := LogSumExp.maxEntry_sub_le_of_spread_le x hx hA
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le x hA0 hA' hd hs hn
  exact LogSumExp.softmax_error_le_of_sum_error_le x θ ε η
    (LogSumExp.sumRelError_nonneg R hA0 (by simpa using hn)) (LogSumExp.termError_nonneg R hA0)
    (LawfulRoundingROps.underflowBound_nonneg (R := R)) hs i hfin hθ hS1 herr
    (fun he => LogSumExp.exp_sub_error_le (hle i) (hA' i) (hd i) he)

end ShiftedBounds

end NumLean.Internal.Tensor
