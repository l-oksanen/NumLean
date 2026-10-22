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

end NumLean.Tests.LogSumExp
