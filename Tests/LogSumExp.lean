module

public import NumLean.Data.Scalars.Float64.TensorRounding
public import NumLean.Data.Tensor.MaxEntry
public import NumLean.Data.Tensor.Notation
public import NumLean.Algorithms.LogSumExp
public meta import NumLean

@[expose] public section

/-!
# Tests of the max reduction `Tensor.maxEntry` and the naive `logsumexp`/`softmax`

The run-time value of `maxEntry` on a `Float^[4]` literal and its three exactness lemmas at
`Float`; `logSumExpNaive` and `softmaxNaive` evaluated on a `Float^[3]`, the `logSumExpNaive` bound
at `Float` with `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵` filled in (one constants-filled test), and the other
bounds applied at `Float` through their named constants (`[ElementaryFnAccuracy Float]` is an
instance argument: core's libm has no accuracy instance).
-/

namespace NumLean.Tests.LogSumExp

open NumLean NumLean.Rounding Tensor

/-- info: 7.500000 -/
#guard_msgs in
#eval (⊞[1.0, -3, 7.5, 2] : Float^[4]).maxEntry

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.maxEntry :=
  isFinite_maxEntry x hx

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i])
    (i : Fin (n + 1)) : toReal x[i] ≤ toReal x.maxEntry :=
  toReal_le_toReal_maxEntry x hx i

example {n : ℕ} (x : Float^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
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
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite (sumExp x))
    (hfin : ROps.IsFinite (logSumExpNaive x))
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
  have := logSumExpNaive_error_le x hx hs hfin (by rwa [Float64.unitRoundoff_eq_two_zpow]) (by
    simpa only [NumLean.LogSumExpNaive.sumRelError, Rounding.loopUnderflow,
      Float64.unitRoundoff_eq_two_zpow, Float64.underflowBound_eq_two_zpow] using hM)
  simpa only [NumLean.LogSumExpNaive.sumRelError, Rounding.loopUnderflow,
    Float64.unitRoundoff_eq_two_zpow, Float64.underflowBound_eq_two_zpow] using this

/-- `softmaxNaive` at `Float`, through the named constants of `softmaxNaive_error_le`
(`NumLean.LogSumExpNaive.sumRelError`, `Rounding.loopUnderflow`). -/
example [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n])
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite (sumExp x))
    (i : Fin n) (hfin : ROps.IsFinite (softmaxNaive x)[i])
    (hn : GammaValid (unitRoundoff Float) (n - 1))
    (hM : 0 < (1 - NumLean.LogSumExpNaive.sumRelError Float n) *
        ∑ j : Fin n, Real.exp (toReal x[j]) -
      Rounding.loopUnderflow (unitRoundoff Float) (underflowBound Float) n) :=
  softmaxNaive_error_le x hx hs i hfin hn hM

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

/-- `unitRoundoff Float ≤ 1/2`, the hypothesis `u ≤ 1/2` of the uniform-spread bounds. -/
theorem Float.unitRoundoff_le_half : unitRoundoff Float ≤ 1 / 2 := by
  rw [Float64.unitRoundoff_eq_two_zpow]; norm_num

/-! The max-shifted bounds at `Float`, through their named constants
(`LogSumExp.sumRelErrorOfHugeSpread`, `LogSumExp.sumRelError`, `LogSumExp.termError`, ...). -/

/-- The shifted sum, uniform version. -/
example [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry)) (hn : GammaValid (unitRoundoff Float) n) :=
  LogSumExp.sumExpSub_error_le_of_huge_spread x hd hs Float.unitRoundoff_le_half hn

/-- The shifted sum, spread version. -/
example [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1]) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ i : Fin (n + 1), toReal x.maxEntry - toReal x[i] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry)) (hn : GammaValid (unitRoundoff Float) n) :=
  LogSumExp.sumExpSub_error_le x hA0 hA hd hs hn

/-- `logSumExp`, uniform version. -/
example [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry)) (hfin : ROps.IsFinite (logSumExp x))
    (hn : GammaValid (unitRoundoff Float) n)
    (hθ : LogSumExp.sumRelErrorOfHugeSpread Float (n + 1) < 1) :=
  logSumExp_error_le_of_huge_spread x hd hs hfin Float.unitRoundoff_le_half hn hθ

/-- `softmax`, uniform version. -/
example [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry)) (i : Fin (n + 1))
    (hfin : ROps.IsFinite (softmax x)[i]) (hn : GammaValid (unitRoundoff Float) n)
    (hθ : LogSumExp.sumRelErrorOfHugeSpread Float (n + 1) < 1) :=
  softmax_error_le_of_huge_spread x hd hs i hfin Float.unitRoundoff_le_half hn hθ

/-- `logSumExp`, spread version. -/
example [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1]) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry)) (hfin : ROps.IsFinite (logSumExp x))
    (hn : GammaValid (unitRoundoff Float) n)
    (hθ : LogSumExp.sumRelError Float (n + 1) A < 1) :=
  logSumExp_error_le x A hA0 hA hd hs hfin hn hθ

/-- `softmax`, spread version. -/
example [ElementaryFnAccuracy Float] {n : ℕ} (x : Float^[n + 1]) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (sumExpSub x x.maxEntry)) (i : Fin (n + 1))
    (hfin : ROps.IsFinite (softmax x)[i]) (hn : GammaValid (unitRoundoff Float) n)
    (hθ : LogSumExp.sumRelError Float (n + 1) A < 1) :=
  softmax_error_le x A hA0 hA hd hs i hfin hn hθ

end NumLean.Tests.LogSumExp
