module

public import NumLean.Data.Scalars.Float64.TensorRounding
public import NumLean.Data.Tensor.MaxEntry
public import NumLean.Data.Tensor.Notation
public import NumLean.Rounding.LogSumExp
public meta import NumLean

@[expose] public section

/-!
# Tests of the max reduction `Tensor.maxEntry` and the naive `logsumexp`/`softmax`

The run-time value of `maxEntry` on a `Float^[4]` literal and its three exactness lemmas at
`Float`; `logSumExpNaive` and `softmaxNaive` evaluated on a `Float^[3]`, and their bounds at `Float`
with `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵` filled in (`[ElementaryFnAccuracy Float]` is an instance
argument: core's libm has no accuracy instance).
-/

namespace NumLean.Tests.LogSumExp

open NumLean NumLean.Rounding Tensor

/-- info: 7.500000 -/
#guard_msgs in
#eval (⊞[1.0, -3, 7.5, 2] : Float^[4]).maxEntry

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true) :
    ROps.isFinite x.maxEntry = true :=
  isFinite_maxEntry x hx

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true)
    (i : Fin (n + 1)) : toReal x[i] ≤ toReal x.maxEntry :=
  toReal_le_toReal_maxEntry x hx i

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true) :
    ∃ i : Fin (n + 1), toReal x.maxEntry = toReal x[i] :=
  exists_toReal_maxEntry_eq x hx

/-- info: 2.407606 -/
#guard_msgs in
#eval logSumExpNaive (⊞[0.0, 1, 2] : Float^[3])

/-- info: 0.090031 -/
#guard_msgs in
#eval (softmaxNaive (⊞[0.0, 1, 2] : Float^[3]))[(0 : Fin 3)]

/-- info: 0.665241 -/
#guard_msgs in
#eval (softmaxNaive (⊞[0.0, 1, 2] : Float^[3]))[(2 : Fin 3)]

/-- `logSumExpNaive` on `Float^[n]` with the constants filled in: if the entries, the sum of
exponentials and the result are finite, `(n - 1) 2⁻⁵³ < 1` and `M = (1 - θ) S - D > 0`, then
`|fl(lse x) - log S| ≤ (1 + b' u) (θ S + D) / M + b' u |log S| + η`, with `u = 2⁻⁵³`,
`η = 2⁻¹⁰⁷⁵`, `θ = γ_{n-1} (1 + b u) + b u`, `D = (1 + γ_{n-1}) n η` and `b`, `b'` the `exp`
and `log` budgets. -/
theorem Float.logSumExpNaive_err [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n])
    (hx : ∀ i : Fin n, ROps.isFinite x[i] = true) (hs : ROps.isFinite (sumExp x) = true)
    (hfin : ROps.isFinite (logSumExpNaive x) = true)
    (hn : ((n - 1 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)
    (hM : 0 < (1 - (Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1) *
          (1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ)) +
        ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ))) *
        ∑ i : Fin n, Real.exp (toReal x[i]) -
      (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ)) :
    |toReal (logSumExpNaive x) - Real.log (∑ i : Fin n, Real.exp (toReal x[i]))| ≤
      (1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.log * 2 ^ (-53 : ℤ)) *
          (((Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1) *
                (1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ)) +
              ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ)) *
              ∑ i : Fin n, Real.exp (toReal x[i]) +
            (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ)) /
          ((1 - (Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1) *
                (1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ)) +
              ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ))) *
              ∑ i : Fin n, Real.exp (toReal x[i]) -
            (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ))) +
        ElementaryFnAccuracy.ulpBudget Float ElementaryFn.log * 2 ^ (-53 : ℤ) *
          |Real.log (∑ i : Fin n, Real.exp (toReal x[i]))| + 2 ^ (-1075 : ℤ) := by
  have := logSumExpNaive_error_le x hx hs hfin (by rwa [Float.unitRoundoff_eq_two_zpow]) (by
    simpa only [LogSumExpNaive.sumRelError, LogSumExpNaive.sumAbsError,
      Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] using hM)
  simpa only [LogSumExpNaive.sumRelError, LogSumExpNaive.sumAbsError,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] using this

/-- `softmaxNaive` on `Float^[n]` with the constants filled in (same hypotheses and constants as
`Float.logSumExpNaive_err`, plus the finiteness of the entry): with `E = exp xᵢ`,
`|fl(softmax x i) - E / S| ≤ (1 + u) ((b u + θ) E S + η S + E D) / (M S) + u (E / S) + η`. -/
theorem Float.softmaxNaive_err [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n])
    (hx : ∀ i : Fin n, ROps.isFinite x[i] = true) (hs : ROps.isFinite (sumExp x) = true)
    (i : Fin n) (hfin : ROps.isFinite (softmaxNaive x)[i] = true)
    (hn : ((n - 1 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1)
    (hM : 0 < (1 - (Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1) *
          (1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ)) +
        ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ))) *
        ∑ j : Fin n, Real.exp (toReal x[j]) -
      (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ)) :
    |toReal (softmaxNaive x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin n, Real.exp (toReal x[j])| ≤
      (1 + 2 ^ (-53 : ℤ)) *
          (((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) +
                (Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1) *
                    (1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ)) +
                  ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ))) *
              Real.exp (toReal x[i]) * ∑ j : Fin n, Real.exp (toReal x[j]) +
            2 ^ (-1075 : ℤ) * ∑ j : Fin n, Real.exp (toReal x[j]) +
            Real.exp (toReal x[i]) *
              ((1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ))) /
          (((1 - (Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1) *
                  (1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ)) +
                ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ))) *
                ∑ j : Fin n, Real.exp (toReal x[j]) -
              (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ)) *
            ∑ j : Fin n, Real.exp (toReal x[j]))) +
        2 ^ (-53 : ℤ) * (Real.exp (toReal x[i]) / ∑ j : Fin n, Real.exp (toReal x[j])) +
        2 ^ (-1075 : ℤ) := by
  have := softmaxNaive_error_le x hx hs i hfin (by rwa [Float.unitRoundoff_eq_two_zpow]) (by
    simpa only [LogSumExpNaive.sumRelError, LogSumExpNaive.sumAbsError,
      Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] using hM)
  simpa only [LogSumExpNaive.sumRelError, LogSumExpNaive.sumAbsError,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] using this

/-- info: 1000.000000 -/
#guard_msgs in
#eval logSumExp (⊞[1000.0, 0, -5] : Float^[3])

/-- info: inf -/
#guard_msgs in
#eval logSumExpNaive (⊞[1000.0, 0, -5] : Float^[3])

/-- info: 1.000000 -/
#guard_msgs in
#eval (softmax (⊞[1000.0, 0, -5] : Float^[3]))[(0 : Fin 3)]

/-- info: 0.000000 -/
#guard_msgs in
#eval (softmax (⊞[1000.0, 0, -5] : Float^[3]))[(2 : Fin 3)]

/-- info: 0.665241 -/
#guard_msgs in
#eval (softmax (⊞[0.0, 1, 2] : Float^[3]))[(2 : Fin 3)]

/-- The shifted sum on `Float^[n + 1]`, uniform version, with the constants filled in: if the
shifted differences and the sum are finite and `n 2⁻⁵³ < 1`, then `S' = Σ exp (xᵢ - m) ≥ 1` and
`|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'` with `θ = γ_n (1 + (n+1) ε) + (n+1) ε`,
`ε = (b + 1) 2⁻⁵³ + 2⁻¹⁰⁷⁵`, `b` the `exp` budget. -/
theorem Float.sumExpSub_err_of_huge_spread [ElementaryFnAccuracy Float] {n : ℕ}
    (x : Float^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.isFinite (x[i] - x.maxEntry) = true)
    (hs : ROps.isFinite (sumExpSub x x.maxEntry) = true)
    (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    1 ≤ ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) ∧
      |toReal (sumExpSub x x.maxEntry) -
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry)| ≤
        (Rounding.gamma (2 ^ (-53 : ℤ)) n *
              (1 + ((n + 1 : ℕ) : ℝ) *
                ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                  2 ^ (-1075 : ℤ))) +
            ((n + 1 : ℕ) : ℝ) *
              ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                2 ^ (-1075 : ℤ))) *
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) := by
  have hu : (2 : ℝ) ^ (-53 : ℤ) ≤ 1 / 2 := by
    rw [zpow_neg, zpow_ofNat]
    exact inv_le_of_inv_le₀ (by norm_num) (by norm_num)
  have := LogSumExp.sumExpSub_error_le_of_huge_spread x hd hs
    (by rwa [Float.unitRoundoff_eq_two_zpow]) (by rwa [Float.unitRoundoff_eq_two_zpow])
  simpa only [LogSumExp.sumRelErrorOfHugeSpread, LogSumExp.termErrorOfHugeSpread,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow, Nat.add_sub_cancel] using this

/-- The shifted sum on `Float^[n + 1]`, spread version, with the constants filled in: for
`A ≥ max xᵢ - xᵢ`, `S' ≥ 1` and `|fl(Σ exp (xᵢ - m)) - S'| ≤ θ S'` with
`θ = γ_n (1 + ε) + ε + (1 + γ_n) (n+1) η`, `ε = b u (1 + ρ) + ρ`, `ρ = u A e^{u A}`,
`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`. -/
theorem Float.sumExpSub_err [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1]) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ i : Fin (n + 1), toReal x.maxEntry - toReal x[i] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.isFinite (x[i] - x.maxEntry) = true)
    (hs : ROps.isFinite (sumExpSub x x.maxEntry) = true)
    (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    1 ≤ ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) ∧
      |toReal (sumExpSub x x.maxEntry) -
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry)| ≤
        (Rounding.gamma (2 ^ (-53 : ℤ)) n *
              (1 + (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                    (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                  2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A))) +
            (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
              2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
            (1 + Rounding.gamma (2 ^ (-53 : ℤ)) n) * ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ)) *
          ∑ i : Fin (n + 1), Real.exp (toReal x[i] - toReal x.maxEntry) := by
  have := LogSumExp.sumExpSub_error_le x hA0 hA hd hs (by rwa [Float.unitRoundoff_eq_two_zpow])
  simpa only [LogSumExp.sumRelError, LogSumExp.termError, LogSumExp.shiftPerturbation,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow, Nat.add_sub_cancel] using this

/-- `unitRoundoff Float ≤ 1/2`, the hypothesis `u ≤ 1/2` of the uniform-spread bounds. -/
theorem Float.unitRoundoff_le_half : unitRoundoff Float ≤ 1 / 2 := by
  rw [Float.unitRoundoff_eq_two_zpow]; norm_num

/-- `logSumExp` on `Float^[n + 1]`, uniform version, with the constants filled in: if the shifted
differences, the sum and the result are finite, `n 2⁻⁵³ < 1` and `θ < 1`, then
`|fl(lse x) - log Σ exp xᵢ| ≤ u |L| + (1 + u) ((1 + b' u) θ/(1-θ) + b' u log (n+1) + η)` with
`u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`, `θ = γ_n (1 + (n+1) ε) + (n+1) ε`, `ε = (b + 1) u + η` and `b`, `b'`
the `exp` and `log` budgets. -/
theorem Float.logSumExp_err_of_huge_spread [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.isFinite (x[i] - x.maxEntry) = true)
    (hs : ROps.isFinite (sumExpSub x x.maxEntry) = true)
    (hfin : ROps.isFinite (logSumExp x) = true) (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1)
    (hθ : (Rounding.gamma (2 ^ (-53 : ℤ)) n *
        (1 +
          ((n + 1 : ℕ) : ℝ) *
            ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
              2 ^ (-1075 : ℤ))) +
        ((n + 1 : ℕ) : ℝ) *
          ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
            2 ^ (-1075 : ℤ))) < 1) :
    |toReal (logSumExp x) - Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| ≤
      2 ^ (-53 : ℤ) * |Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| +
        (1 + 2 ^ (-53 : ℤ)) *
          ((1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.log * 2 ^ (-53 : ℤ)) *
            ((Rounding.gamma (2 ^ (-53 : ℤ)) n *
              (1 +
                ((n + 1 : ℕ) : ℝ) *
                  ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                    2 ^ (-1075 : ℤ))) +
              ((n + 1 : ℕ) : ℝ) *
                ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                  2 ^ (-1075 : ℤ))) /
              (1 -
                (Rounding.gamma (2 ^ (-53 : ℤ)) n *
                  (1 +
                    ((n + 1 : ℕ) : ℝ) *
                      ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                        2 ^ (-1075 : ℤ))) +
                  ((n + 1 : ℕ) : ℝ) *
                    ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                      2 ^ (-1075 : ℤ))))) +
            ElementaryFnAccuracy.ulpBudget Float ElementaryFn.log * 2 ^ (-53 : ℤ) *
              Real.log (n + 1) +
            2 ^ (-1075 : ℤ)) := by
  have := logSumExp_error_le_of_huge_spread x hd hs hfin Float.unitRoundoff_le_half
    (by rwa [Float.unitRoundoff_eq_two_zpow])
    (by simpa only [LogSumExp.sumRelErrorOfHugeSpread, LogSumExp.termErrorOfHugeSpread,
      Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
      Nat.add_sub_cancel] using hθ)
  simpa only [LogSumExp.sumRelErrorOfHugeSpread, LogSumExp.termErrorOfHugeSpread,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
    Nat.add_sub_cancel] using this

/-- `softmax` on `Float^[n + 1]`, uniform version, with the constants filled in (hypotheses and
`θ`, `ε` as in `Float.logSumExp_err_of_huge_spread`):
`|fl(softmax x i) - pᵢ| ≤ (1 + u) (ε + θ pᵢ)/(1 - θ) + u pᵢ + η`. -/
theorem Float.softmax_err_of_huge_spread [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.isFinite (x[i] - x.maxEntry) = true)
    (hs : ROps.isFinite (sumExpSub x x.maxEntry) = true)
    (i : Fin (n + 1)) (hfin : ROps.isFinite (softmax x)[i] = true)
    (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1)
    (hθ : (Rounding.gamma (2 ^ (-53 : ℤ)) n *
        (1 +
          ((n + 1 : ℕ) : ℝ) *
            ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
              2 ^ (-1075 : ℤ))) +
        ((n + 1 : ℕ) : ℝ) *
          ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
            2 ^ (-1075 : ℤ))) < 1) :
    |toReal (softmax x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])| ≤
      (1 + 2 ^ (-53 : ℤ)) *
        ((((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
          2 ^ (-1075 : ℤ)) +
          (Rounding.gamma (2 ^ (-53 : ℤ)) n *
            (1 +
              ((n + 1 : ℕ) : ℝ) *
                ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                  2 ^ (-1075 : ℤ))) +
            ((n + 1 : ℕ) : ℝ) *
              ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                2 ^ (-1075 : ℤ))) *
            (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j]))) /
          (1 -
            (Rounding.gamma (2 ^ (-53 : ℤ)) n *
              (1 +
                ((n + 1 : ℕ) : ℝ) *
                  ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                    2 ^ (-1075 : ℤ))) +
              ((n + 1 : ℕ) : ℝ) *
                ((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp + 1) * 2 ^ (-53 : ℤ) +
                  2 ^ (-1075 : ℤ))))) +
        2 ^ (-53 : ℤ) * (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) +
        2 ^ (-1075 : ℤ) := by
  have := softmax_error_le_of_huge_spread x hd hs i hfin Float.unitRoundoff_le_half
    (by rwa [Float.unitRoundoff_eq_two_zpow])
    (by simpa only [LogSumExp.sumRelErrorOfHugeSpread, LogSumExp.termErrorOfHugeSpread,
      Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
      Nat.add_sub_cancel] using hθ)
  simpa only [LogSumExp.sumRelErrorOfHugeSpread, LogSumExp.termErrorOfHugeSpread,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
    Nat.add_sub_cancel] using this

/-- `logSumExp` on `Float^[n + 1]`, spread version, with the constants filled in: for
`A ≥ xᵢ - xⱼ` and `θ < 1`, the bound of `Float.logSumExp_err_of_huge_spread` with
`θ = γ_n (1 + ε) + ε + (1 + γ_n) (n+1) η`, `ε = b u (1 + ρ) + ρ` and `ρ = u A e^(u A)`. -/
theorem Float.logSumExp_err [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1]) (A : ℝ)
    (hA0 : 0 ≤ A) (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.isFinite (x[i] - x.maxEntry) = true)
    (hs : ROps.isFinite (sumExpSub x x.maxEntry) = true)
    (hfin : ROps.isFinite (logSumExp x) = true) (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1)
    (hθ : (Rounding.gamma (2 ^ (-53 : ℤ)) n *
        (1 +
          (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
            (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
            2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A))) +
        (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
          (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
          2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
        (1 + Rounding.gamma (2 ^ (-53 : ℤ)) n) * ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ)) < 1) :
    |toReal (logSumExp x) - Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| ≤
      2 ^ (-53 : ℤ) * |Real.log (∑ i : Fin (n + 1), Real.exp (toReal x[i]))| +
        (1 + 2 ^ (-53 : ℤ)) *
          ((1 + ElementaryFnAccuracy.ulpBudget Float ElementaryFn.log * 2 ^ (-53 : ℤ)) *
            ((Rounding.gamma (2 ^ (-53 : ℤ)) n *
              (1 +
                (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                  (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                  2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A))) +
              (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
              (1 + Rounding.gamma (2 ^ (-53 : ℤ)) n) * ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ)) /
              (1 -
                (Rounding.gamma (2 ^ (-53 : ℤ)) n *
                  (1 +
                    (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                      (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                      2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A))) +
                  (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                    (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                    2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                  (1 + Rounding.gamma (2 ^ (-53 : ℤ)) n) * ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ)))) +
            ElementaryFnAccuracy.ulpBudget Float ElementaryFn.log * 2 ^ (-53 : ℤ) *
              Real.log (n + 1) +
            2 ^ (-1075 : ℤ)) := by
  have := logSumExp_error_le x A hA0 hA hd hs hfin (by rwa [Float.unitRoundoff_eq_two_zpow])
    (by simpa only [LogSumExp.sumRelError, LogSumExp.termError, LogSumExp.shiftPerturbation,
      Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
      Nat.add_sub_cancel] using hθ)
  simpa only [LogSumExp.sumRelError, LogSumExp.termError, LogSumExp.shiftPerturbation,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
    Nat.add_sub_cancel] using this

/-- `softmax` on `Float^[n + 1]`, spread version, with the constants filled in (hypotheses and
`θ`, `ε` as in `Float.logSumExp_err`):
`|fl(softmax x i) - pᵢ| ≤ (1 + u) ((ε + θ) pᵢ + η)/(1 - θ) + u pᵢ + η`. -/
theorem Float.softmax_err [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1]) (A : ℝ)
    (hA0 : 0 ≤ A) (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.isFinite (x[i] - x.maxEntry) = true)
    (hs : ROps.isFinite (sumExpSub x x.maxEntry) = true)
    (i : Fin (n + 1)) (hfin : ROps.isFinite (softmax x)[i] = true)
    (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1)
    (hθ : (Rounding.gamma (2 ^ (-53 : ℤ)) n *
        (1 +
          (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
            (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
            2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A))) +
        (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
          (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
          2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
        (1 + Rounding.gamma (2 ^ (-53 : ℤ)) n) * ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ)) < 1) :
    |toReal (softmax x)[i] - Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])| ≤
      (1 + 2 ^ (-53 : ℤ)) *
        ((((ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
          (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
          2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
          (Rounding.gamma (2 ^ (-53 : ℤ)) n *
            (1 +
              (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A))) +
            (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
              (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
              2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
            (1 + Rounding.gamma (2 ^ (-53 : ℤ)) n) * ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ))) *
          (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) +
          2 ^ (-1075 : ℤ)) /
          (1 -
            (Rounding.gamma (2 ^ (-53 : ℤ)) n *
              (1 +
                (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                  (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                  2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A))) +
              (ElementaryFnAccuracy.ulpBudget Float ElementaryFn.exp * 2 ^ (-53 : ℤ) *
                (1 + 2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
                2 ^ (-53 : ℤ) * A * Real.exp (2 ^ (-53 : ℤ) * A)) +
              (1 + Rounding.gamma (2 ^ (-53 : ℤ)) n) * ((n + 1 : ℕ) : ℝ) * 2 ^ (-1075 : ℤ)))) +
        2 ^ (-53 : ℤ) * (Real.exp (toReal x[i]) / ∑ j : Fin (n + 1), Real.exp (toReal x[j])) +
        2 ^ (-1075 : ℤ) := by
  have := softmax_error_le x A hA0 hA hd hs i hfin (by rwa [Float.unitRoundoff_eq_two_zpow])
    (by simpa only [LogSumExp.sumRelError, LogSumExp.termError, LogSumExp.shiftPerturbation,
      Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
      Nat.add_sub_cancel] using hθ)
  simpa only [LogSumExp.sumRelError, LogSumExp.termError, LogSumExp.shiftPerturbation,
    Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow,
    Nat.add_sub_cancel] using this

end NumLean.Tests.LogSumExp
