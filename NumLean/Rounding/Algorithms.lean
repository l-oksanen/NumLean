/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.LinearInterp
public import NumLean.Rounding.Internal.LogSumExp
public import NumLean.Rounding.AlgorithmsLemmas
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Tensor.Operations
public import NumLean.Kernel.Softmax

@[expose] public section

/-!
# Error bounds of the algorithms

The rounding error of the algorithms of `NumLean/Algorithms/`, for float scalars with
`LawfulRoundingROps`.

## Linear interpolation

`Tensor.linearInterp f s` (`NumLean/Tensor/Operations.lean`) is exact in the cell index
(`LawfulRoundingROps.cellIndex_eq_clamp_floor`) and in the fractional part (`toReal_sub_floor`), so
for `s ∈ [0, n]` only the three arithmetic operations round. With `|f j| ≤ M` and consecutive
differences at most `L` (`0 ≤ L`):

* `linearInterp_error_le`: `|fl(interp) - interp(s)| ≤ γ₃ (M + L) + (1 + u) η`;
* `linearInterp_error_le_of_perturb`: the same against the interpolant at any real `σ ∈ [0, n]`
  (for example the exact coordinate that the computed `s` approximates), plus `L |s - σ|`. This
  is the cell flip: the computed `s` may sit in the neighbouring cell of `σ`, and the
  interpolant is continuous across the node, so this costs only `L |s - σ|`.

## `logsumexp` and `softmax`

The functions of `NumLean/Tensor/Operations.lean`, under the assumption `ElementaryFnAccuracy`
(the `exp` and `log` of `R` are accurate to `ulpBudget` units of the unit roundoff). The bounds
assume a finite result. The statements name their constants with `let`: `u` the unit roundoff, `η`
the underflow bound, `b` and `b'` the `exp` and `log` budgets, `N` the number of terms, and
`γₖ = Rounding.gamma u k`.

Unshifted versions: `S = Σ exp xᵢ` with `xᵢ = toRealVec x i` the exact entries, `Eᵢ = exp xᵢ`,
`D = Rounding.loopUnderflow u η n = (1 + γₙ₋₁) n η` and `M = (1 - θ) S - D > 0`, with the relative
error of the sum

* `θ = LogSumExpNaive.sumRelError R n = γₙ₋₁ (1 + b u) + b u`.

The exact values are `L = Real.logSumExp (toRealVec x) = log S` and
`σᵢ = Real.softmax (toRealVec x) i = Eᵢ / S`.

* `logSumExpNaive_error_le`: `|fl(lse x) - L| ≤ (1 + b' u) ((θ S + D) / M) + b' u |L| + η`;
  without underflow (`η = 0`) this is about `θ/(1-θ) + b' u |L|`;
* `softmaxNaive_error_le`:
  `|fl(softmax x i) - σᵢ| ≤ (1 + u) (((b u + θ) Eᵢ S + η S + Eᵢ D) / (M S)) + u σᵢ + η`;
  without underflow a relative error of about `(b u + θ)/(1 - θ) + u`.

Max-shifted versions, `N = n + 1`: `exp` of a slightly perturbed non-positive argument is within
`u` (absolute) of the exact value, and `S' = Σ exp (xᵢ - m) ≥ 1`, so all errors are relative to
`S'` and no overflow can occur. The references are `L` and `pᵢ = Real.softmax (toRealVec x) i`;
`ε` is the error of each term `eᵢ`, `θ < 1` the relative error of the shifted sum:

* uniform version (suffix `_of_huge_spread`, useful when the spread is astronomically large):
  `ε = LogSumExp.termErrorOfHugeSpread R = (b + 1) u + η` (absolute) and
  `θ = LogSumExp.sumRelErrorOfHugeSpread R N = γₙ₋₁ (1 + N ε) + N ε`;
* spread version, for a bound `A ≥ xᵢ - xⱼ`: rounding `xᵢ - m` perturbs `exp` by a relative
  `ρ = LogSumExp.shiftPerturbation R A = u A e^{uA}`, so `ε = LogSumExp.termError R A =
  b u (1 + ρ) + ρ` (relative, plus `η`) and `θ = LogSumExp.sumRelError R N A =
  γₙ₋₁ (1 + ε) + ε + (1 + γₙ₋₁) N η ≈ (N - 1) u + b u + u A + N η`.

The bounds:

* `logSumExp_error_le(_of_huge_spread)`:
  `|fl(lse x) - L| ≤ u |L| + (1 + u) ((1 + b' u) (θ / (1 - θ)) + b' u log N + η)`;
* `softmax_error_le`: `|fl(softmax x i) - pᵢ| ≤ (1 + u) (((ε + θ) pᵢ + η) / (1 - θ)) + u pᵢ + η`;
* `softmax_error_le_of_huge_spread`:
  `|fl(softmax x i) - pᵢ| ≤ (1 + u) ((ε + θ pᵢ) / (1 - θ)) + u pᵢ + η`.

The constants are defined, and the intermediate bounds (the sum of exponentials, each shifted
term, the shifted sum) stated, in `NumLean/Rounding/AlgorithmsLemmas.lean`, which this file
imports, since the statements here are written with the constants.

The proofs are in `NumLean/Rounding/Internal/LinearInterp.lean` and
`NumLean/Rounding/Internal/LogSumExp.lean`.
-/

namespace NumLean.Tensor

open NumLean.Rounding

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R]

section Bounds

variable {n : ℕ} (f : R^[n + 1]) (s : R)

/-- **Interpolation error** (the three roundings `b - a`, `t * d`, `a + p`): for `s ∈ [0, n]`,
`|fl(interp f s) - interp(f, s)| ≤ γ₃ (M + L) + (1 + u) η`, `u = unitRoundoff R`,
`η = underflowBound R`, `γ₃ = Rounding.gamma u 3`, for node values bounded by `M` and consecutive
differences by `L`; `interp(f, s) = Real.linearInterp (toRealVec f) s`. The
hypothesis `0 ≤ L` is only needed for `n = 0`, where `hL` is vacuous. -/
theorem Lemmas.linearInterp_error_le {M L : ℝ} (hs : ROps.IsFinite s) (h0 : 0 ≤ toReal s)
    (hsn : toReal s ≤ n) (hfin : ROps.IsFinite (linearInterp f s))
    (hu : GammaValid (unitRoundoff R) 3) (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u 3
    |toReal (linearInterp f s) - Real.linearInterp (toRealVec f) (toReal s)| ≤
      γ * (M + L) + (1 + u) * η :=
  Internal.Tensor.linearInterp_error_le f s hs h0 hsn hfin hu hM hL hL0

open NumLean.Tensor.Lemmas

/-- **Cell flip** (`linearInterp_error_le` against any real coordinate): for `σ ∈ [0, n]`, for
example the exact coordinate that the computed `s` approximates,
`|fl(interp f s) - interp(f, σ)| ≤ L |s - σ| + γ₃ (M + L) + (1 + u) η`, with `interp(f, σ) =
Real.linearInterp (toRealVec f) σ`. -/
theorem Lemmas.linearInterp_error_le_of_perturb {M L σ : ℝ} (hs : ROps.IsFinite s)
    (h0 : 0 ≤ toReal s) (hsn : toReal s ≤ n) (hσ0 : 0 ≤ σ) (hσn : σ ≤ n)
    (hfin : ROps.IsFinite (linearInterp f s)) (hu : GammaValid (unitRoundoff R) 3)
    (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u 3
    |toReal (linearInterp f s) - Real.linearInterp (toRealVec f) σ| ≤
      L * |toReal s - σ| + γ * (M + L) + (1 + u) * η :=
  Internal.Tensor.linearInterp_error_le_of_perturb f s hs h0 hsn hσ0 hσn hfin hu hM hL hL0

end Bounds

section NaiveBounds

variable [ElementaryFnAccuracy R]

/-- **`logsumexp`, unshifted**: with `S = Σ exp xᵢ`, `L = log S` (`Real.logSumExp`), `θ`, `D` as
in `sumExp_error_le`, `M = (1 - θ) S - D > 0` and `b'` the `log` budget,
`|fl(lse x) - L| ≤ (1 + b' u) (θ S + D) / M + b' u |L| + η`. -/
theorem Lemmas.logSumExpNaive_error_le {n : ℕ} (x : R^[n])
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
      |toReal x.logSumExpNaive - L| ≤ (1 + b' * u) * ((θ * S + D) / M) + b' * u * |L| + η :=
  Internal.Tensor.logSumExpNaive_error_le x hx hs hfin hn

/-- **`softmax`, unshifted**: with `Eᵢ = exp xᵢ`, `S`, `θ`, `D`, `M` as above, `σᵢ = Eᵢ / S`
(`Real.softmax`) and `b` the `exp` budget,
`|fl(softmax x i) - σᵢ| ≤ (1 + u) ((b u + θ) Eᵢ S + η S + Eᵢ D) / (M S) + u σᵢ + η`. -/
theorem Lemmas.softmaxNaive_error_le {n : ℕ} (x : R^[n])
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
        (1 + u) * (((b * u + θ) * E * S + η * S + E * D) / (M * S)) + u * σ + η :=
  Internal.Tensor.softmaxNaive_error_le x hx hs i hfin hn

end NaiveBounds

section ShiftedBounds

variable {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [KernelLang.KernelOps R] [ElementaryFnAccuracy R] {n : ℕ}
  (x : R^[n + 1])

/-- **Max-shifted `logsumexp`, uniform version**: no assumption on the spread of `x`. With
`L = Real.logSumExp (toRealVec x)`, `b'` the `log` budget and
`θ = LogSumExp.sumRelErrorOfHugeSpread R (n + 1) < 1`,
`|fl(lse x) - L| ≤ u |L| + (1 + u) ((1 + b' u) θ/(1-θ) + b' u log (n+1) + η)`. -/
theorem Lemmas.logSumExp_error_le_of_huge_spread
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry))
    (hfin : ROps.IsFinite x.logSumExp) (hu2 : unitRoundoff R ≤ 1 / 2)
    (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let b' := ElementaryFnAccuracy.ulpBudget R ElementaryFn.log
    let L := Real.logSumExp (toRealVec x)
    let θ := LogSumExp.sumRelErrorOfHugeSpread R (n + 1)
    θ < 1 →
      |toReal x.logSumExp - L| ≤
        u * |L| + (1 + u) * ((1 + b' * u) * (θ / (1 - θ)) + b' * u * Real.log (n + 1) + η) := by
  intro u η b' L θ hθ
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le_of_huge_spread x hd hs hu2 hn
  exact LogSumExp.logSumExp_error_le_of_sum_error_le x θ
    (LogSumExp.sumRelErrorOfHugeSpread_nonneg R (by simpa using hn)) hd hs hfin hθ hS1 herr

/-- **Max-shifted `softmax`, uniform version**: absolute error of
`pᵢ = Real.softmax (toRealVec x) i`, with `ε = LogSumExp.termErrorOfHugeSpread R` and
`θ = LogSumExp.sumRelErrorOfHugeSpread R (n + 1) < 1`:
`|fl(softmax x i) - pᵢ| ≤ (1 + u) (ε + θ pᵢ)/(1 - θ) + u pᵢ + η`. -/
theorem Lemmas.softmax_error_le_of_huge_spread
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
      |toReal x.softmax[i] - p| ≤ (1 + u) * ((ε + θ * p) / (1 - θ)) + u * p + η :=
  Internal.Tensor.softmax_error_le_of_huge_spread x hd hs i hfin hu2 hn

/-- **Max-shifted `logsumexp`, spread version**: for a bound `A ≥ xᵢ - xⱼ` on the spread of the data
and `θ = LogSumExp.sumRelError R (n + 1) A < 1`,
`|fl(lse x) - L| ≤ u |L| + (1 + u) ((1 + b' u) θ/(1-θ) + b' u log (n+1) + η)`, about
`u |L| + (N + b + A) u + b' u log N`: as good as the naive bound but valid for all inputs. -/
theorem Lemmas.logSumExp_error_le (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry))
    (hfin : ROps.IsFinite x.logSumExp) (hn : GammaValid (unitRoundoff R) n) :
    let u := unitRoundoff R
    let η := underflowBound R
    let b' := ElementaryFnAccuracy.ulpBudget R ElementaryFn.log
    let L := Real.logSumExp (toRealVec x)
    let θ := LogSumExp.sumRelError R (n + 1) A
    θ < 1 →
      |toReal x.logSumExp - L| ≤
        u * |L| + (1 + u) * ((1 + b' * u) * (θ / (1 - θ)) + b' * u * Real.log (n + 1) + η) := by
  intro u η b' L θ hθ
  have hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i] := fun i =>
    (LawfulRoundingROps.isFinite_sub (hd i)).1
  obtain ⟨hS1, herr⟩ := LogSumExp.sumExpSub_error_le x hA0
    (LogSumExp.maxEntry_sub_le_of_spread_le x hx hA) hd hs hn
  exact LogSumExp.logSumExp_error_le_of_sum_error_le x θ
    (LogSumExp.sumRelError_nonneg R hA0 (by simpa using hn)) hd hs hfin hθ hS1 herr

/-- **Max-shifted `softmax`, spread version**: for a bound `A ≥ xᵢ - xⱼ` on the spread of the data,
`ε = LogSumExp.termError R A` and `θ = LogSumExp.sumRelError R (n + 1) A < 1`,
`|fl(softmax x i) - pᵢ| ≤ (1 + u) ((ε + θ) pᵢ + η)/(1 - θ) + u pᵢ + η`: relative in
`pᵢ = Real.softmax (toRealVec x) i` up to underflow. -/
theorem Lemmas.softmax_error_le (A : ℝ) (hA0 : 0 ≤ A)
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
      |toReal x.softmax[i] - p| ≤ (1 + u) * (((ε + θ) * p + η) / (1 - θ)) + u * p + η :=
  Internal.Tensor.softmax_error_le x A hA0 hA hd hs i hfin hn

end ShiftedBounds

end NumLean.Tensor
