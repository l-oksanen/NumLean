module

public import NumLean.Rounding.Internal.LinearInterp
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Data.Tensor.Algebra.ToRn
public import NumLean.Algorithms.LinearInterp

@[expose] public section

/-!
# Error bounds of the algorithms

The rounding error of the algorithms of `NumLean/Algorithms/`, for float scalars with
`LawfulRoundingROps`.

`Tensor.linearInterp f s` (`NumLean/Algorithms/LinearInterp.lean`) is exact in the cell index
(`LawfulRoundingROps.cellIndex_eq_clamp_floor`) and in the fractional part (`toReal_sub_floor`), so
for `s ∈ [0, n]` only the three arithmetic operations round. With `|f j| ≤ M` and consecutive
differences at most `L` (`0 ≤ L`):

* `linearInterp_error_le`: `|fl(interp) - interp(s)| ≤ γ₃ (M + L) + (1 + u) η`;
* `linearInterp_error_le_of_perturb`: the same against the interpolant at any real `σ ∈ [0, n]`
  (for example the exact coordinate that the computed `s` approximates), plus `L |s - σ|`. This
  is the cell flip: the computed `s` may sit in the neighbouring cell of `σ`, and the
  interpolant is continuous across the node, so this costs only `L |s - σ|`.

The proofs are in `NumLean/Rounding/Internal/LinearInterp.lean`.
-/

namespace NumLean.Tensor

open NumLean.Rounding

section Bounds

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R]

variable {n : ℕ} (f : R^[n + 1]) (s : R)

/-- **Interpolation error** (the three roundings `b - a`, `t * d`, `a + p`): for `s ∈ [0, n]`,
`|fl(interp f s) - interp(f, s)| ≤ γ₃ (M + L) + (1 + u) η`, `u = unitRoundoff R`,
`η = underflowBound R`, `γ₃ = Rounding.gamma u 3`, for node values bounded by `M` and consecutive
differences by `L`; `interp(f, s) = Real.linearInterp (toRealVec f) s`. The
hypothesis `0 ≤ L` is only needed for `n = 0`, where `hL` is vacuous. -/
theorem linearInterp_error_le {M L : ℝ} (hs : ROps.IsFinite s) (h0 : 0 ≤ toReal s)
    (hsn : toReal s ≤ n) (hfin : ROps.IsFinite (linearInterp f s))
    (hu : GammaValid (unitRoundoff R) 3) (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u 3
    |toReal (linearInterp f s) - Real.linearInterp (toRealVec f) (toReal s)| ≤
      γ * (M + L) + (1 + u) * η :=
  Internal.Tensor.linearInterp_error_le f s hs h0 hsn hfin hu hM hL hL0

/-- **Cell flip** (`linearInterp_error_le` against any real coordinate): for `σ ∈ [0, n]`, for
example the exact coordinate that the computed `s` approximates,
`|fl(interp f s) - interp(f, σ)| ≤ L |s - σ| + γ₃ (M + L) + (1 + u) η`, with `interp(f, σ) =
Real.linearInterp (toRealVec f) σ`. -/
theorem linearInterp_error_le_of_perturb {M L σ : ℝ} (hs : ROps.IsFinite s)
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

end NumLean.Tensor
