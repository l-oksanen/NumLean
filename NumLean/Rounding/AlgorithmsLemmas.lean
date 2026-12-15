/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.OperationsLemmas
public import NumLean.Kernel.SoftmaxLemmas
public import NumLean.Rounding.ElementaryFnLemmas
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Rounding.TensorLemmas
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
# Error constants and lemmas of the `logsumexp` and `softmax` bounds

The error constants that the bounds of `NumLean/Rounding/Algorithms.lean` are stated with
(`LogSumExpNaive.sumRelError`, `LogSumExp.termErrorOfHugeSpread`,
`LogSumExp.sumRelErrorOfHugeSpread`, `LogSumExp.shiftPerturbation`, `LogSumExp.termError`,
`LogSumExp.sumRelError`) with their nonnegativity, and the intermediate bounds: the sum of
exponentials (`Tensor.Lemmas.sumExp_error_le`), each shifted exponential (`LogSumExp.exp_sub_error_le…`),
the shifted sum and the reductions of the `logsumexp` and `softmax` bounds to a bound on that sum
(`Tensor.LogSumExp.*`).
-/

namespace NumLean.LogSumExpNaive

open NumLean.Rounding

variable (R : Type) [ROps R] [ToReal R]

variable [ElementaryFnAccuracy R]

/-- `θ = γₙ₋₁ (1 + b u) + b u`, the relative error of the sum of exponentials. -/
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
theorem Lemmas.isFinite_exp_of_isFinite_sumExp {n : ℕ} (x : R^[n])
    (hs : ROps.IsFinite x.sumExp) (i : Fin n) : ROps.IsFinite (ROps.exp x[i]) :=
  ((LawfulRoundingROps.isRoundingModel (R := R)).isFinite_of_isFinite_finFoldl_add
    (fun i : Fin n => ROps.exp x[i]) 0 hs).2 i

open NumLean.Tensor.Lemmas

/-- **The sum of exponentials**: with `S = Σ exp xᵢ`, `θ = LogSumExpNaive.sumRelError R n` and
`D = Rounding.loopUnderflow u η n`, `|fl(Σ exp xᵢ) - S| ≤ θ S + D`. -/
theorem Lemmas.sumExp_error_le {n : ℕ} (x : R^[n]) (hx : ∀ i : Fin n, ROps.IsFinite x[i])
    (hfin : ROps.IsFinite x.sumExp) (hn : GammaValid (unitRoundoff R) (n - 1)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let S := ∑ i, Real.exp (toRealVec x i)
    let θ := LogSumExpNaive.sumRelError R n
    let D := Rounding.loopUnderflow u η n
    |toReal x.sumExp - S| ≤ θ * S + D := by
  intro u η S θ D
  set b := ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp
  have h := Rounding.finFoldl_zero_add_error_le_of_approx
    (LawfulRoundingROps.isRoundingModel (R := R)) (fun i : Fin n => ROps.exp x[i])
    (fun i => Real.exp (toRealVec x i)) (fun i => b * u * Real.exp (toRealVec x i) + η)
    (fun i hi => by
      have := ElementaryFnAccuracy.exp_error_le (hx i) hi
      rwa [abs_of_pos (Real.exp_pos _)] at this)
    hfin hn
  have e1 : ∑ i, (|Real.exp (toRealVec x i)| + (b * u * Real.exp (toRealVec x i) + η)) =
      (1 + b * u) * S + n * η := by
    simp only [abs_of_pos (Real.exp_pos _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : ∑ i, (b * u * Real.exp (toRealVec x i) + η) = b * u * S + n * η := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [e1, e2] at h
  refine h.trans_eq ?_
  simp only [θ, D, LogSumExpNaive.sumRelError, Rounding.loopUnderflow, b, u, η]
  ring

end Bounds

end NumLean.Tensor

namespace NumLean.LogSumExp

open NumLean.Rounding

variable (R : Type) [ROps R] [ToReal R] [ElementaryFnAccuracy R]

/-- `ε = (b + 1) u + η`: absolute error of each `fl(exp(fl(xᵢ - m)))`. -/
noncomputable def termErrorOfHugeSpread : ℝ :=
  (ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp + 1) * unitRoundoff R + underflowBound R

/-- `θ = γ_{N-1} (1 + N ε) + N ε`: relative error of the shifted sum of `N` exponentials. -/
noncomputable def sumRelErrorOfHugeSpread (N : ℕ) : ℝ :=
  Rounding.gamma (unitRoundoff R) (N - 1) * (1 + N * termErrorOfHugeSpread R) +
    N * termErrorOfHugeSpread R

/-- `ρ = u A e^{uA}`: the relative perturbation of `exp` by rounding the shift `xᵢ - m`, for a
spread bound `A`. -/
noncomputable def shiftPerturbation (A : ℝ) : ℝ :=
  unitRoundoff R * A * Real.exp (unitRoundoff R * A)

/-- `ε_rel = b u (1 + ρ) + ρ`: relative error of each `fl(exp(fl(xᵢ - m)))` (plus `η`). -/
noncomputable def termError (A : ℝ) : ℝ :=
  ElementaryFnAccuracy.ulpBudget R ElementaryFn.exp * unitRoundoff R * (1 + shiftPerturbation R A) +
    shiftPerturbation R A

/-- `θ = γ_{N-1} (1 + ε_rel) + ε_rel + (1 + γ_{N-1}) N η`: relative error of the shifted sum for a
spread bound `A`. -/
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

/-- Each shifted exponential is within `ε` of `exp (xᵢ - m)`. -/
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
bound `A`. -/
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
variable {Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {Rt : {r : Rank} → Shape r → Type}
  [SmallTensorOps R Rt] [KernelLang.KernelOps R] {n : ℕ} (x : R^[n + 1])

omit [ElementaryFnAccuracy R] in
/-- `S' = Σ exp (xᵢ - m) ≥ 1`, `m = max xᵢ`: the term at the maximum is `1`. -/
theorem one_le_sum_exp_sub_maxEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    let m := x.maxEntry
    let S' := ∑ i, Real.exp (toRealVec x i - toReal m)
    1 ≤ S' := by
  intro m S'
  obtain ⟨i₀, hi₀⟩ := exists_toReal_maxEntry_eq x hx
  have : Real.exp (toRealVec x i₀ - toReal m) = 1 := by
    rw [toRealVec_apply, ← hi₀, sub_self, Real.exp_zero]
  rw [← this]
  exact Finset.single_le_sum (f := fun i => Real.exp (toRealVec x i - toReal m))
    (fun i _ => (Real.exp_pos _).le) (Finset.mem_univ i₀)

omit [ElementaryFnAccuracy R] in
/-- A finite shifted sum has finite shifted terms. -/
theorem isFinite_exp_sub_of_isFinite_sumExpSub (m : R) (hs : ROps.IsFinite (x.sumExpSub m))
    (i : Fin (n + 1)) : ROps.IsFinite (ROps.exp (x[i] - m)) := by
  rw [sumExpSub_eq_foldl] at hs
  exact ((LawfulRoundingROps.isRoundingModel (R := R)).isFinite_of_isFinite_finFoldl_add
    (fun i : Fin (n + 1) => ROps.exp (x[i] - m)) 0 hs).2 i

/-- **The shifted sum, uniform version**: with `m = max xᵢ`, `S' = Σ exp (xᵢ - m)` and
`θ = LogSumExp.sumRelErrorOfHugeSpread R (n + 1)`, `S' ≥ 1` and `|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'`.
-/
theorem sumExpSub_error_le_of_huge_spread
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry)) (hu2 : unitRoundoff R ≤ 1 / 2)
    (hn : GammaValid (unitRoundoff R) n) :
    let m := x.maxEntry
    let S' := ∑ i, Real.exp (toRealVec x i - toReal m)
    let θ := sumRelErrorOfHugeSpread R (n + 1)
    1 ≤ S' ∧ |toReal (x.sumExpSub m) - S'| ≤ θ * S' := by
  intro m S' θ
  rw [sumExpSub_eq_foldl x x.maxEntry] at hs
  rw [sumExpSub_eq_foldl x m]
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  have hS1 : 1 ≤ S' := one_le_sum_exp_sub_maxEntry x hx
  refine ⟨hS1, ?_⟩
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hε := termErrorOfHugeSpread_nonneg R
  have h := Rounding.finFoldl_zero_add_error_le_of_approx
    (LawfulRoundingROps.isRoundingModel (R := R)) (fun i : Fin (n + 1) => ROps.exp (x[i] - m))
    (fun i => Real.exp (toRealVec x i - toReal m)) (fun _ => termErrorOfHugeSpread R)
    (fun i hi => exp_sub_error_le_of_huge_spread (hle i) (hd i) hi hu2) hs (by simpa using hn)
  simp only [Nat.add_sub_cancel] at h
  have e1 : ∑ i, (|Real.exp (toRealVec x i - toReal m)| + termErrorOfHugeSpread R) =
      S' + (n + 1 : ℕ) * termErrorOfHugeSpread R := by
    simp only [abs_of_pos (Real.exp_pos _)]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
  have e2 : ∑ _i : Fin (n + 1), termErrorOfHugeSpread R =
      (n + 1 : ℕ) * termErrorOfHugeSpread R := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [e1, e2] at h
  refine h.trans ?_
  have hγ := Rounding.gamma_nonneg hu hn
  have hNε : 0 ≤ ((n + 1 : ℕ) : ℝ) * termErrorOfHugeSpread R := by positivity
  simp only [θ, sumRelErrorOfHugeSpread, Nat.add_sub_cancel]
  nlinarith [mul_nonneg hγ hNε, mul_le_mul_of_nonneg_left hS1 (mul_nonneg hγ hNε),
    mul_le_mul_of_nonneg_left hS1 hNε]

/-- **The shifted sum, spread version**: for a spread bound `A ≥ max xᵢ - xᵢ`, `S' ≥ 1` and
`|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'` with the smaller `θ = LogSumExp.sumRelError R (n + 1) A`. -/
theorem sumExpSub_error_le {A : ℝ} (hA0 : 0 ≤ A)
    (hA : ∀ i : Fin (n + 1), toReal x.maxEntry - toReal x[i] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry))
    (hn : GammaValid (unitRoundoff R) n) :
    let m := x.maxEntry
    let S' := ∑ i, Real.exp (toRealVec x i - toReal m)
    let θ := sumRelError R (n + 1) A
    1 ≤ S' ∧ |toReal (x.sumExpSub m) - S'| ≤ θ * S' := by
  intro m S' θ
  rw [sumExpSub_eq_foldl x x.maxEntry] at hs
  rw [sumExpSub_eq_foldl x m]
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  have hS1 : 1 ≤ S' := one_le_sum_exp_sub_maxEntry x hx
  refine ⟨hS1, ?_⟩
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  set er := termError R A
  have her : 0 ≤ er := termError_nonneg R hA0
  have h := Rounding.finFoldl_zero_add_error_le_of_approx
    (LawfulRoundingROps.isRoundingModel (R := R)) (fun i : Fin (n + 1) => ROps.exp (x[i] - m))
    (fun i => Real.exp (toRealVec x i - toReal m))
    (fun i => er * Real.exp (toRealVec x i - toReal m) + underflowBound R)
    (fun i hi => exp_sub_error_le (hle i) (hA i) (hd i) hi) hs (by simpa using hn)
  simp only [Nat.add_sub_cancel] at h
  have e1 : ∑ i, (|Real.exp (toRealVec x i - toReal m)| +
      (er * Real.exp (toRealVec x i - toReal m) + underflowBound R)) =
      (1 + er) * S' + (n + 1 : ℕ) * underflowBound R := by
    simp only [abs_of_pos (Real.exp_pos _)]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have e2 : ∑ i, (er * Real.exp (toRealVec x i - toReal m) + underflowBound R) =
      er * S' + (n + 1 : ℕ) * underflowBound R := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
  rw [e1, e2] at h
  refine h.trans ?_
  have hγ := Rounding.gamma_nonneg hu hn
  have hNη : 0 ≤ ((n + 1 : ℕ) : ℝ) * underflowBound R := by positivity
  simp only [θ, sumRelError, Rounding.loopUnderflow, Nat.add_sub_cancel]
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

/-- **`logsumexp` from a bound on the shifted sum**: with `m = max xᵢ`,
`S' = Σ exp (xᵢ - m)`, `L = Real.logSumExp (toRealVec x)` and `b'` the `log` budget, from `θ < 1`,
`S' ≥ 1` and `|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'`,
`|fl(lse x) - L| ≤ u |L| + (1 + u) ((1 + b' u) θ/(1-θ) + b' u log (n + 1) + η)`. -/
theorem logSumExp_error_le_of_sum_error_le (θ : ℝ) (hθ0 : 0 ≤ θ)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry))
    (hfin : ROps.IsFinite x.logSumExp) :
    let u := unitRoundoff R
    let η := underflowBound R
    let b' := ElementaryFnAccuracy.ulpBudget R ElementaryFn.log
    let m := x.maxEntry
    let S' := ∑ i, Real.exp (toRealVec x i - toReal m)
    let L := Real.logSumExp (toRealVec x)
    θ < 1 → 1 ≤ S' → |toReal (x.sumExpSub m) - S'| ≤ θ * S' →
      |toReal x.logSumExp - L| ≤
        u * |L| + (1 + u) * ((1 + b' * u) * (θ / (1 - θ)) + b' * u * Real.log (n + 1) + η) := by
  intro u η b' m S' L hθ hS1 herr
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη : 0 ≤ η := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  have hle := toReal_le_toReal_maxEntry x hx
  set ŝ := toReal (x.sumExpSub m)
  have hS : 0 < S' := by linarith
  obtain ⟨hmfin, hlfin⟩ := LawfulRoundingROps.isFinite_add hfin
  have hlog : |toReal (ROps.log (x.sumExpSub m)) - Real.log ŝ| ≤ b' * u * |Real.log ŝ| + η :=
    ElementaryFnAccuracy.log_error_le hs hlfin
  set l := toReal (ROps.log (x.sumExpSub m))
  have hB : 0 ≤ b' * u := mul_nonneg (ElementaryFnAccuracy.ulpBudget_nonneg _) hu
  have hs0 : (1 - θ) * S' ≤ ŝ := by have := (abs_le.mp herr).1; nlinarith
  have hs0' : 0 < ŝ := lt_of_lt_of_le (by nlinarith) hs0
  set δ := θ / (1 - θ)
  have hδ : |Real.log ŝ - Real.log S'| ≤ δ := by
    refine (Real.abs_log_sub_log_le hs0' hS).trans ?_
    have hmin : (1 - θ) * S' ≤ min ŝ S' := le_min hs0 (by nlinarith)
    calc |ŝ - S'| / min ŝ S' ≤ θ * S' / ((1 - θ) * S') :=
          div_le_div₀ (by positivity) herr (by nlinarith) hmin
      _ = δ := mul_div_mul_right _ _ hS.ne'
  have hlogS : 0 ≤ Real.log S' := Real.log_nonneg hS1
  have hlogS' : Real.log S' ≤ Real.log (n + 1) := by
    apply Real.log_le_log hS
    calc S' ≤ ∑ _i : Fin (n + 1), (1 : ℝ) :=
          Finset.sum_le_sum fun i _ => Real.exp_le_one_iff.mpr (sub_nonpos.mpr (hle i))
      _ = n + 1 := by simp
  have hl : |l - Real.log S'| ≤ (1 + b' * u) * δ + b' * u * Real.log S' + η := by
    have h1 : |Real.log ŝ| ≤ Real.log S' + δ := by
      have := abs_sub_abs_le_abs_sub (Real.log ŝ) (Real.log S')
      rw [abs_of_nonneg hlogS] at this; linarith
    have := abs_sub_le l (Real.log ŝ) (Real.log S')
    have := mul_le_mul_of_nonneg_left h1 hB
    nlinarith
  have hadd : |toReal x.logSumExp - (toReal m + l)| ≤ u * |toReal m + l| :=
    LawfulRoundingROps.add_error_le hfin
  have hL : L = toReal m + Real.log S' := by
    have := Real.logSumExp_sub_const (toRealVec x) (toReal m)
    have h' : Real.logSumExp (fun i => toRealVec x i - toReal m) = Real.log S' := rfl
    linarith
  rw [hL]
  have h2 : |toReal m + l| ≤ |toReal m + Real.log S'| + |l - Real.log S'| := by
    have := abs_add_le (toReal m + Real.log S') (l - Real.log S')
    rw [show toReal m + Real.log S' + (l - Real.log S') = toReal m + l by ring] at this
    exact this
  have h3 : |toReal x.logSumExp - (toReal m + Real.log S')|
      ≤ |toReal x.logSumExp - (toReal m + l)| + |l - Real.log S'| := by
    have := abs_add_le (toReal x.logSumExp - (toReal m + l)) (l - Real.log S')
    rw [show toReal x.logSumExp - (toReal m + l) + (l - Real.log S')
      = toReal x.logSumExp - (toReal m + Real.log S') by ring] at this; exact this
  have h4 : u * |toReal m + l| ≤ u * (|toReal m + Real.log S'| + |l - Real.log S'|) :=
    mul_le_mul_of_nonneg_left h2 hu
  have h5 : b' * u * Real.log S' ≤ b' * u * Real.log (n + 1) :=
    mul_le_mul_of_nonneg_left hlogS' hB
  have hδ0 : 0 ≤ δ := div_nonneg hθ0 (by linarith)
  nlinarith [abs_nonneg (l - Real.log S')]

omit [ElementaryFnAccuracy R] in
/-- **`softmax` from a bound on the shifted sum**: with `m`, `S'`
as above, `Eᵢ = exp (xᵢ - m)` and `pᵢ = Real.softmax (toRealVec x) i`, from `θ < 1`, `S' ≥ 1`,
`|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'` and a term bound `|êᵢ - Eᵢ| ≤ α Eᵢ + β`,
`|fl(softmax x i) - pᵢ| ≤ (1 + u) ((α + θ) pᵢ + β)/(1 - θ) + u pᵢ + η`. -/
theorem softmax_error_le_of_sum_error_le (θ α β : ℝ) (hθ0 : 0 ≤ θ) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry))
    (i : Fin (n + 1)) (hfin : ROps.IsFinite x.softmax[i]) :
    let u := unitRoundoff R
    let η := underflowBound R
    let m := x.maxEntry
    let S' := ∑ j, Real.exp (toRealVec x j - toReal m)
    let E := Real.exp (toRealVec x i - toReal m)
    let p := Real.softmax (toRealVec x) i
    θ < 1 → 1 ≤ S' → |toReal (x.sumExpSub m) - S'| ≤ θ * S' →
      (ROps.IsFinite (ROps.exp (x[i] - m)) → |toReal (ROps.exp (x[i] - m)) - E| ≤ α * E + β) →
      |toReal x.softmax[i] - p| ≤ (1 + u) * (((α + θ) * p + β) / (1 - θ)) + u * p + η := by
  intro u η m S' E p hθ hS1 herr hterm
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  set ŝ := toReal (x.sumExpSub m)
  have hS : 0 < S' := by linarith
  have hent : x.softmax[i] = ROps.exp (x[i] - m) / x.sumExpSub m :=
    getElem_softmax x i
  rw [hent] at hfin ⊢
  have hp : p = E / S' := (Real.softmax_sub_const (toRealVec x) (toReal m) i).symm
  have hE : 0 < E := Real.exp_pos _
  have hp0 : 0 ≤ p := by rw [hp]; positivity
  have hefin : ROps.IsFinite (ROps.exp (x[i] - m)) :=
    isFinite_exp_sub_of_isFinite_sumExpSub x m hs i
  have he := hterm hefin
  set ê := toReal (ROps.exp (x[i] - m))
  have hdiv : |toReal (ROps.exp (x[i] - m) / x.sumExpSub m) - ê / ŝ| ≤ u * |ê / ŝ| + η :=
    LawfulRoundingROps.div_error_le hefin hs hfin
  have hs0 : (1 - θ) * S' ≤ ŝ := by have := (abs_le.mp herr).1; nlinarith
  have hs0' : 0 < ŝ := lt_of_lt_of_le (by nlinarith) hs0
  have hΔ : |ê / ŝ - p| ≤ ((α + θ) * p + β) / (1 - θ) := by
    have : ê / ŝ - p = ((ê - E) * S' - E * (ŝ - S')) / (ŝ * S') := by
      rw [hp]; field_simp; ring
    rw [this, abs_div, abs_of_pos (mul_pos hs0' hS)]
    have hnum : |(ê - E) * S' - E * (ŝ - S')| ≤ (α * E + β) * S' + E * (θ * S') := by
      refine (abs_sub _ _).trans ?_
      rw [abs_mul, abs_mul, abs_of_pos hS, abs_of_pos hE]
      have := mul_le_mul_of_nonneg_right he hS.le
      have := mul_le_mul_of_nonneg_left herr hE.le
      linarith
    have hden : (1 - θ) * S' * S' ≤ ŝ * S' := mul_le_mul_of_nonneg_right hs0 hS.le
    have h1θ : 0 < 1 - θ := by linarith
    calc |(ê - E) * S' - E * (ŝ - S')| / (ŝ * S')
        ≤ ((α * E + β) * S' + E * (θ * S')) / ((1 - θ) * S' * S') :=
          div_le_div₀ (by positivity) hnum (by positivity) hden
      _ = ((α + θ) * p + β / S') / (1 - θ) := by rw [hp]; field_simp; ring
      _ ≤ ((α + θ) * p + β) / (1 - θ) := by
          gcongr
          exact div_le_self hβ hS1
  set Δ := ((α + θ) * p + β) / (1 - θ)
  have h1 : |ê / ŝ| ≤ p + Δ := by
    have := abs_sub_abs_le_abs_sub (ê / ŝ) p
    rw [abs_of_nonneg hp0] at this; linarith
  have h2 := abs_sub_le (toReal (ROps.exp (x[i] - m) / x.sumExpSub m)) (ê / ŝ) p
  have h3 : u * |ê / ŝ| ≤ u * (p + Δ) := mul_le_mul_of_nonneg_left h1 hu
  nlinarith

end LogSumExp

end Bounds

end NumLean.Tensor
