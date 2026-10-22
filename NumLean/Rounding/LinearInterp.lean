module

public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Rounding.LinearInterp

@[expose] public section

/-!
# 1-D linear interpolation as an example algorithm

`linearInterp f s` interpolates the nodes `f : R^[n+1]`, at unit spacing `0, …, n`, at the grid
coordinate `s`: with `k = cellIndex s n` (the clamped `⌊s⌋`, so that every `s`, even `NaN` or `±∞`,
indexes safely) and the fractional part `t = s - floor s`, it returns `f[k] + t * (f[k'] - f[k])`
with `k'` the next node. The real counterpart and its Lipschitz bound are the toolkit of
`NumLean/Mathlib/Rounding/LinearInterp.lean`.

For `s ∈ [0, n]` the cell index is `⌊s⌋` (`cellIndex_eq_realCellIndex`) and the fractional part is
exact (`sub_floor_exact`), so only the three arithmetic operations round. With `|f j| ≤ M` and
consecutive differences at most `L` (`0 ≤ L`):

* `linearInterp_error_le`: `|fl(interp) - interp(s)| ≤ γ₃ (M + L) + (1 + u) η`;
* `linearInterp_error_le_of_perturb`: the same against the interpolant at any real `σ ∈ [0, n]`
  (for example the exact coordinate that the computed `s` approximates), plus `L |s - σ|`. This
  is the cell flip: the computed `s` may sit in the neighbouring cell of `σ`, and the
  interpolant is continuous across the node, so this costs only `L |s - σ|`.
-/

namespace NumLean.Rounding

open NumLean.Tensor

section Def

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

/-- Linear interpolation of the nodes `f 0, …, f n` (unit spacing) at the grid coordinate `s`:
`f[k] + t * (f[k'] - f[k])` with `k = cellIndex s n` and `t = s - floor s`. The cell index is
clamped to `[0, n]`, so every `s`, finite or not, is memory-safe. -/
@[inline] def linearInterp {n : ℕ} (f : Tensor R (Fin (n + 1))) (s : R) : R :=
  let k := ROps.cellIndex s n
  let t := s - ROps.floor s
  f[k] + t * (f[nextNode k] - f[k])

end Def

section Bounds

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R]

/-- For finite `s` the computed cell index is the real one. -/
theorem cellIndex_eq_realCellIndex {s : R} {n : ℕ} (hs : ROps.isFinite s = true) :
    ROps.cellIndex s n = realCellIndex (toReal s) n := by
  apply Fin.ext
  have h := LawfulRoundingROps.cellIndex_exact (n := n) hs
  simp only [realCellIndex]
  omega

/-- `(1 + u)³ - 1 ≤ γ₃` for `3 u < 1`. -/
private theorem one_add_pow_three_sub_one_le_gamma {u : ℝ} (hu : 0 ≤ u)
    (h3 : ((3 : ℕ) : ℝ) * u < 1) : (1 + u) ^ 3 - 1 ≤ Rounding.gamma u 3 := by
  push_cast at h3
  unfold Rounding.gamma
  push_cast
  rw [le_div_iff₀ (by linarith)]
  nlinarith [pow_nonneg hu 2, pow_nonneg hu 3, pow_nonneg hu 4]

variable {n : ℕ} (f : Tensor R (Fin (n + 1))) (s : R)

/-- **Interpolation error** (the three roundings `b - a`, `t * d`, `a + p`): for `s ∈ [0, n]`,
`|fl(interp f s) - interp(f, s)| ≤ γ₃ (M + L) + (1 + u) η`, `u = unitRoundoff R`,
`η = underflowBound R`, for node values bounded by `M` and consecutive differences by `L`. The
hypothesis `0 ≤ L` is only needed for `n = 0`, where `hL` is vacuous. -/
theorem linearInterp_error_le {M L : ℝ} (hs : ROps.isFinite s = true) (h0 : 0 ≤ toReal s)
    (hsn : toReal s ≤ n) (hfin : ROps.isFinite (linearInterp f s) = true)
    (hu : 3 * unitRoundoff R < 1) (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    |toReal (linearInterp f s) - realLinearInterp (fun j : Fin (n + 1) => toReal f[j]) (toReal s)| ≤
      Rounding.gamma (unitRoundoff R) 3 * (M + L) + (1 + unitRoundoff R) * underflowBound R := by
  have hu0 := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hu3 : ((3 : ℕ) : ℝ) * unitRoundoff R < 1 := by simpa using hu
  have hγ3 := one_add_pow_three_sub_one_le_gamma hu0 hu3
  set k := ROps.cellIndex s n with hk
  have hkr : k = realCellIndex (toReal s) n := cellIndex_eq_realCellIndex hs
  set a := f[k] with ha
  set b := f[nextNode k] with hb
  set t := s - ROps.floor s with ht
  change ROps.isFinite (a + t * (b - a)) = true at hfin
  obtain ⟨-, hp⟩ := LawfulRoundingROps.isFinite_add hfin
  obtain ⟨htf, hdf⟩ := LawfulRoundingROps.isFinite_mul hp
  obtain ⟨haf, -⟩ := LawfulRoundingROps.isFinite_sub hdf
  -- the exact fractional part
  have hτ : toReal t = toReal s - ((k : ℕ) : ℝ) := by
    rw [ht, LawfulRoundingROps.sub_floor_exact hs h0, hkr,
      realCellIndex_cast_eq_floor h0 hsn]
  have hτ0 : 0 ≤ toReal t := by
    rw [hτ, hkr]; linarith [realCellIndex_le h0 hsn]
  have hτ1 : toReal t ≤ 1 := by
    rw [hτ, hkr]; linarith [sub_realCellIndex_le_one h0 hsn]
  -- the three roundings
  have e1 := LawfulRoundingROps.sub_error_le hdf
  have e2 := LawfulRoundingROps.mul_error_le hp
  have e3 := LawfulRoundingROps.add_error_le hfin
  set A := toReal a
  set Δ := toReal b - toReal a
  set τ := toReal t
  set d := toReal (b - a)
  set p := toReal (t * (b - a))
  set r := toReal (a + t * (b - a))
  have hd : |d| ≤ (1 + unitRoundoff R) * |Δ| := by
    have := abs_sub_abs_le_abs_sub d Δ
    nlinarith [abs_nonneg Δ]
  have hp' : |p| ≤ (1 + unitRoundoff R) * (τ * |d|) + underflowBound R := by
    have := abs_sub_abs_le_abs_sub p (τ * d)
    rw [abs_mul, abs_of_nonneg hτ0] at e2 this
    nlinarith [abs_nonneg d, abs_nonneg (τ * d)]
  have hE : |r - (A + τ * Δ)| ≤ (|A| * unitRoundoff R) +
      ((1 + unitRoundoff R) ^ 3 - 1) * (τ * |Δ|) + (1 + unitRoundoff R) * underflowBound R := by
    have hsplit : r - (A + τ * Δ) = (r - (A + p)) + (p - τ * d) + τ * (d - Δ) := by ring
    have hτd : τ * |d| ≤ τ * ((1 + unitRoundoff R) * |Δ|) := mul_le_mul_of_nonneg_left hd hτ0
    have h1 : |r - (A + p)| ≤ unitRoundoff R * (|A| + |p|) :=
      e3.trans (mul_le_mul_of_nonneg_left (abs_add_le A p) hu0)
    have h2 : |τ * (d - Δ)| ≤ τ * (unitRoundoff R * |Δ|) := by
      rw [abs_mul, abs_of_nonneg hτ0]
      exact mul_le_mul_of_nonneg_left e1 hτ0
    have h3 : |p - τ * d| ≤ unitRoundoff R * (τ * |d|) + underflowBound R := by
      rw [abs_mul, abs_of_nonneg hτ0] at e2; exact e2
    rw [hsplit]
    refine (abs_add_three _ _ _).trans ?_
    have hu1 := mul_le_mul_of_nonneg_left hp' hu0
    have hu2 := mul_le_mul_of_nonneg_left hτd hu0
    have hu4 := mul_le_mul_of_nonneg_left hτd (mul_nonneg hu0 hu0)
    nlinarith [mul_nonneg hτ0 (abs_nonneg Δ), mul_nonneg hu0 hη, abs_nonneg A,
      mul_nonneg (mul_nonneg hτ0 (abs_nonneg Δ)) hu0, mul_nonneg hu0 (abs_nonneg A)]
  -- the size of the exact terms
  have hsz := abs_realLinearInterp_le_of_le (fun j : Fin (n + 1) => toReal f[j]) hL hL0 hM h0 hsn
  have hint : realLinearInterp (fun j : Fin (n + 1) => toReal f[j]) (toReal s) = A + τ * Δ := by
    simp only [realLinearInterp]
    rw [hτ, ← hkr]
  have hsz' : |A| + τ * |Δ| ≤ M + L := by
    have := hsz
    simp only [← hkr] at this
    rw [hτ]
    exact this
  rw [hint]
  have hfin3 : (1 + unitRoundoff R) ^ 3 - 1 ≤ Rounding.gamma (unitRoundoff R) 3 := hγ3
  have hu_le : unitRoundoff R ≤ Rounding.gamma (unitRoundoff R) 3 := by
    nlinarith [pow_nonneg hu0 2, pow_nonneg hu0 3]
  have hγ0 : 0 ≤ Rounding.gamma (unitRoundoff R) 3 := hu0.trans hu_le
  refine hE.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hu_le (abs_nonneg A),
    mul_le_mul_of_nonneg_right hfin3 (mul_nonneg hτ0 (abs_nonneg Δ)),
    mul_le_mul_of_nonneg_left hsz' hγ0, mul_nonneg hτ0 (abs_nonneg Δ), abs_nonneg A]

/-- **Cell flip** (`linearInterp_error_le` against any real coordinate): for `σ ∈ [0, n]`, for
example the exact coordinate that the computed `s` approximates,
`|fl(interp f s) - interp(f, σ)| ≤ L |s - σ| + γ₃ (M + L) + (1 + u) η`. -/
theorem linearInterp_error_le_of_perturb {M L σ : ℝ} (hs : ROps.isFinite s = true)
    (h0 : 0 ≤ toReal s) (hsn : toReal s ≤ n) (hσ0 : 0 ≤ σ) (hσn : σ ≤ n)
    (hfin : ROps.isFinite (linearInterp f s) = true) (hu : 3 * unitRoundoff R < 1)
    (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    |toReal (linearInterp f s) - realLinearInterp (fun j : Fin (n + 1) => toReal f[j]) σ| ≤
      L * |toReal s - σ| + Rounding.gamma (unitRoundoff R) 3 * (M + L) +
        (1 + unitRoundoff R) * underflowBound R := by
  have h1 := linearInterp_error_le f s hs h0 hsn hfin hu hM hL hL0
  have h2 := abs_realLinearInterp_sub_le (fun j : Fin (n + 1) => toReal f[j]) hL h0 hsn hσ0 hσn
  have := abs_sub_le (toReal (linearInterp f s))
    (realLinearInterp (fun j : Fin (n + 1) => toReal f[j]) (toReal s))
    (realLinearInterp (fun j : Fin (n + 1) => toReal f[j]) σ)
  linarith

end Bounds

end NumLean.Rounding
