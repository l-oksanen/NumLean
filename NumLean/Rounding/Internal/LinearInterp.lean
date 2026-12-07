/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Operations
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Mathlib.Analysis.LinearInterp

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
# The proof of the linear-interpolation error bounds

The proofs of `Tensor.Lemmas.linearInterp_error_le` and `Tensor.Lemmas.linearInterp_error_le_of_perturb`
(`NumLean/Rounding/Algorithms.lean`), as the theorems of the same names in `NumLean.Internal.Tensor`.
The cell index is `⌊s⌋` (`LawfulRoundingROps.cellIndex_eq_clamp_floor`) and the fractional part is
exact (`toReal_sub_floor`), so only the three arithmetic operations of
`f[k] + t * (f[k'] - f[k])` round; the exact interpolant and its Lipschitz bound are the toolkit of
`NumLean/Mathlib/Analysis/LinearInterp.lean`.
-/

namespace NumLean.Internal.Tensor

open NumLean.Tensor NumLean.Rounding

section Bounds

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R]

variable {n : ℕ} (f : R^[n + 1]) (s : R)

/-- The proof of `Tensor.Lemmas.linearInterp_error_le` (`Rounding/Algorithms.lean`). -/
theorem linearInterp_error_le {M L : ℝ} (hs : ROps.IsFinite s) (h0 : 0 ≤ toReal s)
    (hsn : toReal s ≤ n) (hfin : ROps.IsFinite (linearInterp f s))
    (hu : GammaValid (unitRoundoff R) 3) (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u 3
    |toReal (linearInterp f s) - Real.linearInterp (toRealVec f) (toReal s)| ≤
      γ * (M + L) + (1 + u) * η := by
  dsimp only
  have hu0 := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hγ3 := Rounding.one_add_pow_sub_one_le_gamma hu0 hu
  set k := ROps.cellIndex s n with hk
  have hkr : k = Fin.clamp ⌊toReal s⌋₊ n := LawfulRoundingROps.cellIndex_eq_clamp_floor hs
  set a := f[k] with ha
  set b := f[Fin.clamp (k + 1) n] with hb
  set t := s - ROps.floor s with ht
  change ROps.IsFinite (a + t * (b - a)) at hfin
  obtain ⟨-, hp⟩ := LawfulRoundingROps.isFinite_add hfin
  obtain ⟨htf, hdf⟩ := LawfulRoundingROps.isFinite_mul hp
  obtain ⟨haf, -⟩ := LawfulRoundingROps.isFinite_sub hdf
  -- the exact fractional part
  have hτ : toReal t = toReal s - ((k : ℕ) : ℝ) := by
    rw [ht, LawfulRoundingROps.toReal_sub_floor hs h0, hkr, Real.val_clamp_floor hsn,
      natCast_floor_eq_intCast_floor h0]
  have hτ0 : 0 ≤ toReal t := by
    rw [hτ, hkr]; linarith [Real.val_clamp_floor_le h0 hsn]
  have hτ1 : toReal t ≤ 1 := by
    rw [hτ, hkr]; linarith [Real.sub_val_clamp_floor_le_one hsn]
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
  have hsz := Real.abs_linearInterp_le_of_le (toRealVec f) hL hL0 hM h0 hsn
  have hint : Real.linearInterp (toRealVec f) (toReal s) = A + τ * Δ := by
    simp only [Real.linearInterp, toRealVec_apply]
    rw [hτ, ← hkr]
  have hsz' : |A| + τ * |Δ| ≤ M + L := by
    have := hsz
    simp only [← hkr] at this
    rw [hτ]
    exact this
  rw [hint]
  have hfin3 : (1 + unitRoundoff R) ^ 3 - 1 ≤ Rounding.gamma (unitRoundoff R) 3 := hγ3
  have hu_le : unitRoundoff R ≤ Rounding.gamma (unitRoundoff R) 3 :=
    Rounding.le_gamma hu0 (by norm_num) hu
  have hγ0 : 0 ≤ Rounding.gamma (unitRoundoff R) 3 := hu0.trans hu_le
  refine hE.trans ?_
  nlinarith [mul_le_mul_of_nonneg_right hu_le (abs_nonneg A),
    mul_le_mul_of_nonneg_right hfin3 (mul_nonneg hτ0 (abs_nonneg Δ)),
    mul_le_mul_of_nonneg_left hsz' hγ0, mul_nonneg hτ0 (abs_nonneg Δ), abs_nonneg A]

/-- The proof of `Tensor.Lemmas.linearInterp_error_le_of_perturb` (`Rounding/Algorithms.lean`). -/
theorem linearInterp_error_le_of_perturb {M L σ : ℝ} (hs : ROps.IsFinite s)
    (h0 : 0 ≤ toReal s) (hsn : toReal s ≤ n) (hσ0 : 0 ≤ σ) (hσn : σ ≤ n)
    (hfin : ROps.IsFinite (linearInterp f s)) (hu : GammaValid (unitRoundoff R) 3)
    (hM : ∀ j : Fin (n + 1), |toReal f[j]| ≤ M)
    (hL : ∀ j : Fin n, |toReal f[j.succ] - toReal f[j.castSucc]| ≤ L) (hL0 : 0 ≤ L) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u 3
    |toReal (linearInterp f s) - Real.linearInterp (toRealVec f) σ| ≤
      L * |toReal s - σ| + γ * (M + L) + (1 + u) * η := by
  dsimp only
  have h1 := linearInterp_error_le f s hs h0 hsn hfin hu hM hL hL0
  dsimp only at h1
  have h2 := (Real.linearInterp_lipschitzOnWith (toRealVec f)
    (L := L.toNNReal) (fun j => by simpa [Real.coe_toNNReal _ hL0] using hL j)).dist_le_mul
    (toReal s) ⟨h0, hsn⟩ σ ⟨hσ0, hσn⟩
  simp only [Real.dist_eq, Real.coe_toNNReal _ hL0] at h2
  have := abs_sub_le (toReal (linearInterp f s))
    (Real.linearInterp (toRealVec f) (toReal s))
    (Real.linearInterp (toRealVec f) σ)
  linarith

end Bounds

end NumLean.Internal.Tensor
