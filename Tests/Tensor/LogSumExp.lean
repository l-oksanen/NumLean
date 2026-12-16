/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.OperationsLemmas
public import NumLean.Rounding.Instances
public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Rounding.Algorithms
public meta import NumLean
public import NumLean.Kernel.Host.Model
public import NumLean.Kernel.SoftmaxLemmas
public meta import NumLean.Kernel.SoftmaxLemmas
public meta import NumLean.Tensor.OperationsLemmas
public import NumLean.Kernel.Host.Model
public meta import NumLean.Kernel.Host.Model
public import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Float32
public import NumLean.Scalar.Float32.Storage
public meta import NumLean.Scalar.Float32.Storage

@[expose] public section

open NumLean.Tensor.Lemmas
/-!
# Tests of the max reduction `Tensor.maxEntry` and the `logsumexp`/`softmax` algorithms

The run-time value of `maxEntry` on a `Float64^[4]` literal and its three exactness lemmas at
`Float64`; `logSumExpNaive`, `softmaxNaive`, `logSumExp` and `softmax` evaluated on `Float64^[3]`
literals (the naive `logSumExpNaive` overflows where the max-shifted `logSumExp` does not); the
`logSumExpNaive` bound at `Float64` with `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵` filled in (one
constants-filled test); the `softmaxNaive` bound and the max-shifted bounds at `Float64` through
their named constants (`[ElementaryFnAccuracy Float64]` is an instance argument: core's libm has
no accuracy instance).
-/

namespace NumLean.Tests.LogSumExp

open NumLean NumLean.Rounding Tensor

/-- info: 7.500000 -/
#guard_msgs in
#eval (⊞[1.0, -3, 7.5, 2] : Float64^[4]).maxEntry

example {n : ℕ} (x : Float64^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.maxEntry :=
  isFinite_maxEntry x hx

example {n : ℕ} (x : Float64^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i])
    (i : Fin (n + 1)) : toReal x[i] ≤ toReal x.maxEntry :=
  toReal_le_toReal_maxEntry x hx i

example {n : ℕ} (x : Float64^[n + 1]) (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ∃ i : Fin (n + 1), toReal x.maxEntry = toReal x[i] :=
  exists_toReal_maxEntry_eq x hx

/-! `maxEntry` is the `Fin.foldl` of `ROps.max` over the entries, bit for bit, also on `0`, `-0`, `±∞`
and `NaN` entries. -/

def special64 (shift : Float64) : Float64^[100] :=
  Tensor.ofFn fun i =>
    match i.val % 10 with
    | 0 => 0.0 | 1 => -0.0 | 2 => 1.0 / 0.0 | 3 => -1.0 / 0.0 | 4 => 0.0 / 0.0
    | 5 => 1.5 | 6 => -2.25 | 7 => 3.0 | 8 => shift | _ => -0.0

def special32 (shift : Float32) : Float32^[100] :=
  Tensor.ofFn fun i =>
    match i.val % 10 with
    | 0 => 0.0 | 1 => -0.0 | 2 => 1.0 / 0.0 | 3 => -1.0 / 0.0 | 4 => 0.0 / 0.0
    | 5 => 1.5 | 6 => -2.25 | 7 => 3.0 | 8 => shift | _ => -0.0

def Float64.maxEntryFoldl (y : Float64^[100]) : Float64 :=
  Fin.foldl 99 (fun m i => ROps.max m y[i.succ]) y[0]

def Float32.maxEntryFoldl (y : Float32^[100]) : Float32 :=
  Fin.foldl 99 (fun m i => ROps.max m y[i.succ]) y[0]

/-- Finite entries only. -/
def finite64 : Float64^[100] :=
  Tensor.ofFn fun i => Float.sin (i.val.toFloat * 0.37) * 3.0 - 0.0

def finite32 : Float32^[100] :=
  Tensor.ofFn fun i => Float32.sin (i.val.toFloat32 * 0.37) * 3.0 - 0.0

#guard (special64 2.0).maxEntry.toBits == (Float64.maxEntryFoldl (special64 2.0)).toBits
#guard (special64 2.0).maxEntry.isNaN
#guard finite64.maxEntry.toBits == (Float64.maxEntryFoldl finite64).toBits
#guard (special32 2.0).maxEntry.toBits == (Float32.maxEntryFoldl (special32 2.0)).toBits
#guard (special32 2.0).maxEntry.isNaN
#guard finite32.maxEntry.toBits == (Float32.maxEntryFoldl finite32).toBits

/-! `logSumExp` and `softmax` (one `mapMax`, `mapSum` and two `map`s) are bit-equal to the formulas they
replace: the `Fin.foldl` max, the `Fin.foldl` sum of `exp (xᵢ - m)` and `Tensor.ofFn` of the quotient.
`NaN`s are compared by `isNaN`. -/

section Old

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

def oldMax (y : R^[100]) : R := Fin.foldl 99 (fun m i => ROps.max m y[i.succ]) y[0]

def oldSumExpSub (y : R^[100]) (m : R) : R := Fin.foldl 100 (fun s i => s + ROps.exp (y[i] - m)) 0

def oldLogSumExp (y : R^[100]) : R :=
  let m := oldMax y
  m + ROps.log (oldSumExpSub y m)

def oldSoftmax (y : R^[100]) : R^[100] :=
  let m := oldMax y
  let s := oldSumExpSub y m
  Tensor.ofFn fun i => ROps.exp (y[i] - m) / s

end Old

def same64 (a b : Float64) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

def same32 (a b : Float32) : Bool := a.toBits == b.toBits || (a.isNaN && b.isNaN)

def lseSoftmax64 (y : Float64^[100]) : Bool :=
  same64 y.logSumExp (oldLogSumExp y) &&
    (List.finRange 100).all fun i => same64 y.softmax[i] (oldSoftmax y)[i]

def lseSoftmax32 (y : Float32^[100]) : Bool :=
  same32 y.logSumExp (oldLogSumExp y) &&
    (List.finRange 100).all fun i => same32 y.softmax[i] (oldSoftmax y)[i]

#guard lseSoftmax64 finite64
#guard lseSoftmax64 (special64 2.0)
#guard lseSoftmax64 (special64 (-1.0 / 0.0))
#guard lseSoftmax32 finite32
#guard lseSoftmax32 (special32 2.0)
#guard lseSoftmax32 (special32 (-1.0 / 0.0))
-- the guards are not vacuous: the finite input has a finite `logSumExp` and a non-trivial `softmax`
#guard finite64.logSumExp.isFinite && finite64.softmax[(3 : Fin 100)] != finite64.softmax[(4 : Fin 100)]
#guard finite32.logSumExp.isFinite && finite32.softmax[(3 : Fin 100)] != finite32.softmax[(4 : Fin 100)]
#guard (special64 2.0).logSumExp.isNaN
#guard (special32 2.0).logSumExp.isNaN

/-- info: 2.407606 -/
#guard_msgs in
#eval logSumExpNaive (⊞[0.0, 1, 2] : Float64^[3])

/-- info: 0.090031 -/
#guard_msgs in
#eval (softmaxNaive (⊞[0.0, 1, 2] : Float64^[3]))[(0 : Fin 3)]

/-- info: 0.665241 -/
#guard_msgs in
#eval (softmaxNaive (⊞[0.0, 1, 2] : Float64^[3]))[(2 : Fin 3)]

-- `ElementaryFnAccuracy Float64` is the accuracy assumption on `exp`/`log`, not an instance to declare.
set_option linter.concreteInstances false in
/-- `logSumExpNaive` on `Float64^[n]` with the constants filled in: if the entries, the sum of
exponentials and the result are finite, `(n - 1) u < 1` and `M = (1 - θ) S - D > 0`, then
`|fl(lse x) - L| ≤ (1 + b' u) ((θ S + D) / M) + b' u |L| + η`, with `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`,
`θ = γ_{n-1} (1 + b u) + b u`, `D = (1 + γ_{n-1}) n η` and `b`, `b'` the `exp` and `log`
budgets. -/
theorem Float64.logSumExpNaive_err [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n])
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite x.sumExp)
    (hfin : ROps.IsFinite x.logSumExpNaive) :
    let u : ℝ := 2 ^ (-53 : ℤ)
    let η : ℝ := 2 ^ (-1075 : ℤ)
    let b := ElementaryFnAccuracy.ulpBudget Float64 ElementaryFn.exp
    let b' := ElementaryFnAccuracy.ulpBudget Float64 ElementaryFn.log
    let S := ∑ i, Real.exp (toRealVec x i)
    let L := Real.logSumExp (toRealVec x)
    let γ := Rounding.gamma u (n - 1)
    let θ := γ * (1 + b * u) + b * u
    let D := (1 + γ) * n * η
    let M := (1 - θ) * S - D
    ((n - 1 : ℕ) : ℝ) * u < 1 → 0 < M →
      |toReal x.logSumExpNaive - L| ≤ (1 + b' * u) * ((θ * S + D) / M) + b' * u * |L| + η := by
  intro u η b b' S L γ θ D M hn hM
  have h := logSumExpNaive_error_le x hx hs hfin
    (by rwa [GammaValid, Float64.Lemmas.unitRoundoff_eq_two_zpow])
  simp only [NumLean.LogSumExpNaive.sumRelError, Rounding.loopUnderflow,
    Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at h
  exact h hM

/-- `softmaxNaive` at `Float64`, through the named constants of `softmaxNaive_error_le`
(`NumLean.LogSumExpNaive.sumRelError`, `Rounding.loopUnderflow`). -/
example [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n])
    (hx : ∀ i : Fin n, ROps.IsFinite x[i]) (hs : ROps.IsFinite x.sumExp)
    (i : Fin n) (hfin : ROps.IsFinite x.softmaxNaive[i])
    (hn : GammaValid (unitRoundoff Float64) (n - 1)) :
    let u := unitRoundoff Float64
    let η := underflowBound Float64
    let b := ElementaryFnAccuracy.ulpBudget Float64 ElementaryFn.exp
    let S := ∑ j, Real.exp (toRealVec x j)
    let E := Real.exp (toRealVec x i)
    let σ := Real.softmax (toRealVec x) i
    let θ := NumLean.LogSumExpNaive.sumRelError Float64 n
    let D := Rounding.loopUnderflow u η n
    let M := (1 - θ) * S - D
    0 < M →
      |toReal x.softmaxNaive[i] - σ| ≤
        (1 + u) * (((b * u + θ) * E * S + η * S + E * D) / (M * S)) + u * σ + η :=
  softmaxNaive_error_le x hx hs i hfin hn

/-- info: 1000.000000 -/
#guard_msgs in
#eval logSumExp (⊞[1000.0, 0, -5] : Float64^[3])

/-- info: inf -/
#guard_msgs in
#eval logSumExpNaive (⊞[1000.0, 0, -5] : Float64^[3])

/-- info: 1.000000 -/
#guard_msgs in
#eval (softmax (⊞[1000.0, 0, -5] : Float64^[3]))[(0 : Fin 3)]

/-- info: 0.000000 -/
#guard_msgs in
#eval (softmax (⊞[1000.0, 0, -5] : Float64^[3]))[(2 : Fin 3)]

/-- info: 0.665241 -/
#guard_msgs in
#eval (softmax (⊞[0.0, 1, 2] : Float64^[3]))[(2 : Fin 3)]

/-- `unitRoundoff Float64 ≤ 1/2`, the hypothesis `u ≤ 1/2` of the uniform-spread bounds. -/
theorem Float64.unitRoundoff_le_half : unitRoundoff Float64 ≤ 1 / 2 := by
  rw [Float64.Lemmas.unitRoundoff_eq_two_zpow]; norm_num

/-! The max-shifted bounds at `Float64`, through their named constants
(`LogSumExp.sumRelErrorOfHugeSpread`, `LogSumExp.sumRelError`, `LogSumExp.termError`, ...); the
hypothesis `θ < 1` is the last argument. -/

/-- The shifted sum, uniform version. -/
example [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry)) (hn : GammaValid (unitRoundoff Float64) n) :
    let m := x.maxEntry
    let S' := ∑ i, Real.exp (toRealVec x i - toReal m)
    let θ := LogSumExp.sumRelErrorOfHugeSpread Float64 (n + 1)
    1 ≤ S' ∧ |toReal (x.sumExpSub m) - S'| ≤ θ * S' :=
  LogSumExp.sumExpSub_error_le_of_huge_spread x hd hs Float64.unitRoundoff_le_half hn

/-- The shifted sum, spread version. -/
example [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n + 1]) {A : ℝ}
    (hA0 : 0 ≤ A) (hA : ∀ i : Fin (n + 1), toReal x.maxEntry - toReal x[i] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry)) (hn : GammaValid (unitRoundoff Float64) n) :=
  LogSumExp.sumExpSub_error_le x hA0 hA hd hs hn

/-- `logSumExp`, uniform version. -/
example [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry)) (hfin : ROps.IsFinite x.logSumExp)
    (hn : GammaValid (unitRoundoff Float64) n) :
    let u := unitRoundoff Float64
    let η := underflowBound Float64
    let b' := ElementaryFnAccuracy.ulpBudget Float64 ElementaryFn.log
    let L := Real.logSumExp (toRealVec x)
    let θ := LogSumExp.sumRelErrorOfHugeSpread Float64 (n + 1)
    θ < 1 →
      |toReal x.logSumExp - L| ≤
        u * |L| + (1 + u) * ((1 + b' * u) * (θ / (1 - θ)) + b' * u * Real.log (n + 1) + η) :=
  logSumExp_error_le_of_huge_spread x hd hs hfin Float64.unitRoundoff_le_half hn

/-- `softmax`, uniform version. -/
example [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n + 1])
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry)) (i : Fin (n + 1))
    (hfin : ROps.IsFinite x.softmax[i]) (hn : GammaValid (unitRoundoff Float64) n)
    (hθ : LogSumExp.sumRelErrorOfHugeSpread Float64 (n + 1) < 1) :=
  softmax_error_le_of_huge_spread x hd hs i hfin Float64.unitRoundoff_le_half hn hθ

/-- `logSumExp`, spread version. -/
example [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n + 1]) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry)) (hfin : ROps.IsFinite x.logSumExp)
    (hn : GammaValid (unitRoundoff Float64) n)
    (hθ : LogSumExp.sumRelError Float64 (n + 1) A < 1) :=
  logSumExp_error_le x A hA0 hA hd hs hfin hn hθ

/-- `softmax`, spread version. -/
example [ElementaryFnAccuracy Float64] {n : ℕ} (x : Float64^[n + 1]) (A : ℝ) (hA0 : 0 ≤ A)
    (hA : ∀ i j : Fin (n + 1), toReal x[i] - toReal x[j] ≤ A)
    (hd : ∀ i : Fin (n + 1), ROps.IsFinite (x[i] - x.maxEntry))
    (hs : ROps.IsFinite (x.sumExpSub x.maxEntry)) (i : Fin (n + 1))
    (hfin : ROps.IsFinite x.softmax[i]) (hn : GammaValid (unitRoundoff Float64) n) :
    let u := unitRoundoff Float64
    let η := underflowBound Float64
    let p := Real.softmax (toRealVec x) i
    let ε := LogSumExp.termError Float64 A
    let θ := LogSumExp.sumRelError Float64 (n + 1) A
    θ < 1 →
      |toReal x.softmax[i] - p| ≤ (1 + u) * (((ε + θ) * p + η) / (1 - θ)) + u * p + η :=
  softmax_error_le x A hA0 hA hd hs i hfin hn

/-! ## The exact laws at `ℝ` -/

/-- `toReal_sumExpSub`, at the shift of `softmax` and `logSumExp`. -/
example {n : ℕ} (x : ℝ^[n + 1]) :
    toReal (x.sumExpSub x.maxEntry) = ∑ i, Real.exp (toRealVec x i - toReal x.maxEntry) :=
  toReal_sumExpSub x x.maxEntry

/-- The entries of `softmax x` sum to `1`, from `softmax_eq` and `Real.sum_softmax`. -/
example {n : ℕ} (x : ℝ^[n + 1]) : ∑ i : Fin (n + 1), toReal (x.softmax[i]) = 1 := by
  simp only [softmax_eq]
  exact Real.sum_softmax (toRealVec x)

/-- `exp (logSumExp x)` is the sum of the exponentials, from `logSumExp_eq` and
`Real.exp_logSumExp`. -/
example {n : ℕ} (x : ℝ^[n + 1]) :
    Real.exp (toReal x.logSumExp) = ∑ i, Real.exp (toRealVec x i) := by
  rw [logSumExp_eq]
  exact Real.exp_logSumExp (toRealVec x)

end NumLean.Tests.LogSumExp
