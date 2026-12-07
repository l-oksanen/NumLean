/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Rounding.Instances
public import NumLean.Mathlib.Analysis.LinearInterp
public import NumLean.Tensor.Operations
public import NumLean.Rounding.Algorithms
public meta import NumLean

@[expose] public section

open NumLean.Tensor.Lemmas
/-!
# Tests of the piecewise-linear interpolant

The real interpolant at a node, the cell index of a node and inside a cell, and the cell-flip
Lipschitz bound at `n = 3`; the algorithm `linearInterp` evaluated on a `Float64^[4]` table
(inside a cell, at a node, at the last node and out of range, where the clamped cell index keeps
it memory-safe); its error bound at `Float64` with `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵` filled in, and the
cell-flip version through the named constants.
-/

namespace NumLean.Tests.LinearInterp

open NumLean Rounding Tensor

example (f : Fin 4 → ℝ) : Real.linearInterp f 2 = f 2 := by
  simpa using Real.linearInterp_natCast f 2

example : Fin.clamp (3 + 1) 3 = (3 : Fin 4) := by decide

example : Fin.clamp (1 + 1) 3 = (2 : Fin 4) := by decide

example : (Fin.clamp ⌊(5 / 2 : ℝ)⌋₊ 3 : ℕ) = 2 := by
  rw [Real.val_clamp_floor (by norm_num)]
  norm_num [Nat.floor_eq_iff]

/-- The cell-flip bound at `n = 3`: nodes whose consecutive values differ by at most `L` give an
`L`-Lipschitz interpolant on `[0, 3]`, also across the node `1`. -/
example (f : Fin 4 → ℝ) (L : NNReal) (hL : ∀ j : Fin 3, |f j.succ - f j.castSucc| ≤ L) :
    |Real.linearInterp f (11 / 10) - Real.linearInterp f (9 / 10)| ≤ L * (1 / 5) := by
  have := (Real.linearInterp_lipschitzOnWith f hL).dist_le_mul (11 / 10) ⟨by norm_num, by norm_num⟩
    (9 / 10) ⟨by norm_num, by norm_num⟩
  simp only [Real.dist_eq] at this
  norm_num at this ⊢
  exact this

/-- info: 2.500000 -/
#guard_msgs in
#eval linearInterp (⊞[1.0, 3, 2, 8] : Float64^[4]) 1.5

/-- info: 2.000000 -/
#guard_msgs in
#eval linearInterp (⊞[1.0, 3, 2, 8] : Float64^[4]) 2.0

/-- info: 8.000000 -/
#guard_msgs in
#eval linearInterp (⊞[1.0, 3, 2, 8] : Float64^[4]) 3.0

/-- info: 8.000000 -/
#guard_msgs in
#eval linearInterp (⊞[1.0, 3, 2, 8] : Float64^[4]) 10.0

/-- info: 1.000000 -/
#guard_msgs in
#eval linearInterp (⊞[1.0, 3, 2, 8] : Float64^[4]) (-1.0)

/-- info: NaN -/
#guard_msgs in
#eval linearInterp (⊞[1.0, 3, 2, 8] : Float64^[4]) (0.0 / 0.0)

/-- `linearInterp` on `Float64^[n + 1]` with the constants filled in: for a finite coordinate
`s ∈ [0, n]` and a finite result, node values bounded by `M` and consecutive differences by `L`,
`|fl(interp f s) - interp(f, s)| ≤ γ₃ (M + L) + (1 + u) η`, `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`. -/
theorem Float64.linearInterp_err {n : ℕ} (f : Float64^[n + 1]) (s : Float64) {M L : ℝ}
    (hs : ROps.IsFinite s) (h0 : 0 ≤ toReal s) (hsn : toReal s ≤ n)
    (hfin : ROps.IsFinite (linearInterp f s))
    (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    let u : ℝ := 2 ^ (-53 : ℤ)
    let η : ℝ := 2 ^ (-1075 : ℤ)
    let γ := Rounding.gamma u 3
    |toReal (linearInterp f s) - Real.linearInterp (toRealVec f) (toReal s)| ≤
      γ * (M + L) + (1 + u) * η := by
  have := linearInterp_error_le f s hs h0 hsn hfin
    (by norm_num [Rounding.GammaValid, Float64.Lemmas.unitRoundoff_eq_two_zpow]) hM hL hL0
  simp only [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this
  exact this

/-- The cell flip at `Float64`: against the interpolant at any real `σ ∈ [0, n]`, for example the
exact coordinate that the computed `s` approximates, the bound of `linearInterp_error_le` gets the
extra term `L |s - σ|`; stated through its named constants. -/
example {n : ℕ} (f : Float64^[n + 1]) (s : Float64) {M L σ : ℝ}
    (hs : ROps.IsFinite s) (h0 : 0 ≤ toReal s) (hsn : toReal s ≤ n) (hσ0 : 0 ≤ σ)
    (hσn : σ ≤ n) (hfin : ROps.IsFinite (linearInterp f s))
    (hg : GammaValid (unitRoundoff Float64) 3)
    (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :=
  linearInterp_error_le_of_perturb f s hs h0 hsn hσ0 hσn hfin hg hM hL hL0

end NumLean.Tests.LinearInterp
