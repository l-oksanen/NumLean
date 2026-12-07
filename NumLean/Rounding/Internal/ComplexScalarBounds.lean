/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.ScalarLemmas
public import NumLean.Mathlib.Rounding.Approx
public import NumLean.Mathlib.Analysis.Normed.AbsBounds

@[expose] public section

/-!
# Norm-form error bounds of complex scalar products and sums

They serve `Rounding/ComplexInterface.lean` and the host proofs.

From the componentwise laws of `LawfulRoundingRCOps K` (`re_mul_error_le`, `im_mul_error_le`,
`re_add`, `im_add`) and the real model, the facts the complex kernel bounds are built from, in the
norm of `RCOps.toComplex`. Notation: `⌜z⌝ := RCOps.toComplex z`, `u := unitRoundoff R`,
`μ := cmulRelErr R = √2 γ 2`, `κ := cmulAbsErr R = √2 (2 (1 + u) η)`. A value is finite
(`RCOps.IsFinite`) when its real and imaginary parts are.

* `norm_mul_error_le` (Higham Lemma 3.5): `‖⌜z * w⌝ - ⌜z⌝ * ⌜w⌝‖ ≤ μ ‖⌜z⌝‖ ‖⌜w⌝‖ + κ`;
* `norm_add_error_le_of_approx_right`, `norm_add_error_le_of_approx`: addition with approximate operands;
* `norm_mul_error_le_of_approx`, `norm_mul_error_le_of_approx_right`: multiplication with an
  approximate operand;
* `norm_add_mul_error_le` (`axpy`, `y + a * x`) and `norm_add_mul_mul_error_le` (`ger`,
  `A + α * x * y`): the kernel entries, the counterparts of `IsRoundingModel.add_mul_error_le` and
  `add_mul_mul_error_le` on the real side.

The bounds hold with or without FMA (they come from the bounds-only multiplication laws).
-/

namespace NumLean.LawfulRoundingRCOps

open Rounding

universe u v

variable {R : Type u} {K : Type v} [ROps R] [ToReal R] [RCOps R K] [LawfulRoundingROps R]
  [LawfulRoundingRCOps K]

/-- `⌜z⌝` is the complex value `RCOps.toComplex z` of a scalar `z`. -/
local notation:max "⌜" z "⌝" => RCOps.toComplex z

/-- **Complex multiply**: `‖⌜z * w⌝ - ⌜z⌝ * ⌜w⌝‖ ≤ μ ‖⌜z⌝‖ ‖⌜w⌝‖ + κ`
when `z * w` is finite and `2 u < 1`. -/
theorem norm_mul_error_le (z w : K) (hfin : RCOps.IsFinite (z * w))
    (hu2 : GammaValid (unitRoundoff R) 2) :
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    ‖⌜z * w⌝ - ⌜z⌝ * ⌜w⌝‖ ≤
      μ * ‖⌜z⌝‖ * ‖⌜w⌝‖ + κ := by
  dsimp only
  unfold cmulRelErr cmulAbsErr
  obtain ⟨hre, him⟩ := hfin
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hγ := gamma_nonneg hu (n := 2) (by simpa using hu2)
  have hre' := LawfulRoundingRCOps.re_mul_error_le z w hre
  have him' := LawfulRoundingRCOps.im_mul_error_le z w him
  set a := toReal (RCOps.re z); set b := toReal (RCOps.im z)
  set c := toReal (RCOps.re w); set d := toReal (RCOps.im w)
  have hK : 0 ≤ 2 * (1 + unitRoundoff R) * underflowBound R := by positivity
  have hb := Complex.norm_le_norm_add_norm_of_abs_le
    (⌜z * w⌝ - ⌜z⌝ * ⌜w⌝)
    (gamma (unitRoundoff R) 2 * (|a * c| + |b * d|))
    (gamma (unitRoundoff R) 2 * (|a * d| + |b * c|)) _ _ (by positivity) (by positivity) hK hK
    (by simp only [Complex.sub_re, Complex.mul_re, RCOps.toComplex_re, RCOps.toComplex_im]; exact hre')
    (by simp only [Complex.sub_im, Complex.mul_im, RCOps.toComplex_re, RCOps.toComplex_im]; exact him')
  refine hb.trans ?_
  rw [Complex.norm_mk_self hK]
  gcongr
  have hzw : ‖⌜z⌝‖ * ‖⌜w⌝‖ =
      Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
    rw [Complex.norm_eq_sqrt_sq_add_sq, Complex.norm_eq_sqrt_sq_add_sq,
      ← Real.sqrt_mul (by positivity)]
    rfl
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  dsimp only
  rw [mul_assoc (Real.sqrt 2 * _), hzw, mul_comm (Real.sqrt 2) _, mul_assoc,
    ← Real.sqrt_mul (by norm_num)]
  rw [show (gamma (unitRoundoff R) 2 * (|a * c| + |b * d|)) ^ 2 +
      (gamma (unitRoundoff R) 2 * (|a * d| + |b * c|)) ^ 2
    = gamma (unitRoundoff R) 2 ^ 2 * ((|a * c| + |b * d|) ^ 2 + (|a * d| + |b * c|) ^ 2) by ring,
    Real.sqrt_mul (by positivity), Real.sqrt_sq hγ]
  gcongr
  rw [abs_mul, abs_mul, abs_mul, abs_mul]
  nlinarith [sq_nonneg (|a| * |b| - |c| * |d|), sq_nonneg (|a| * |d| - |b| * |c|),
    sq_nonneg (|a| * |c| - |b| * |d|), abs_nonneg a, abs_nonneg b, abs_nonneg c, abs_nonneg d,
    sq_abs a, sq_abs b, sq_abs c, sq_abs d, mul_nonneg (abs_nonneg a) (abs_nonneg b),
    mul_nonneg (abs_nonneg c) (abs_nonneg d)]

/-- Addition with an approximate right operand: `‖⌜a + b⌝ - (⌜a⌝ + c)‖ ≤ (1 + u) ‖⌜b⌝ - c‖ + u ‖⌜a⌝ + c‖`
when `a + b` is finite. -/
theorem norm_add_error_le_of_approx_right (a b : K) (c : ℂ) (hfin : RCOps.IsFinite (a + b)) :
    let u := unitRoundoff R
    ‖⌜a + b⌝ - (⌜a⌝ + c)‖ ≤
      (1 + u) * ‖⌜b⌝ - c‖ + u * ‖⌜a⌝ + c‖ := by
  dsimp only
  obtain ⟨hre, him⟩ := hfin
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  rw [LawfulRoundingRCOps.re_add] at hre
  rw [LawfulRoundingRCOps.im_add] at him
  have e1 := add_error_le_of_approx_right hR (a := RCOps.re b) (b := RCOps.re a) (x := c.re)
    (E := |toReal (RCOps.re b) - c.re|) le_rfl hre
  have e2 := add_error_le_of_approx_right hR (a := RCOps.im b) (b := RCOps.im a) (x := c.im)
    (E := |toReal (RCOps.im b) - c.im|) le_rfl him
  rw [← LawfulRoundingRCOps.re_add] at e1
  rw [← LawfulRoundingRCOps.im_add] at e2
  have hk := Complex.norm_le_norm_add_norm_of_abs_le
    (⌜a + b⌝ - (⌜a⌝ + c))
    ((1 + unitRoundoff R) * |(⌜b⌝ - c).re|)
    ((1 + unitRoundoff R) * |(⌜b⌝ - c).im|)
    (unitRoundoff R * |(⌜a⌝ + c).re|)
    (unitRoundoff R * |(⌜a⌝ + c).im|)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by simpa [RCOps.toComplex_re, RCOps.toComplex_im] using e1)
    (by simpa [RCOps.toComplex_re, RCOps.toComplex_im] using e2)
  rwa [Complex.norm_mk_mul_abs _ (by positivity), Complex.norm_mk_mul_abs _ hu] at hk

/-- Addition with two approximate operands:
`‖⌜a + b⌝ - (c + d)‖ ≤ (1 + u) (‖⌜a⌝ - c‖ + ‖⌜b⌝ - d‖) + u ‖c + d‖` when `a + b` is finite. -/
theorem norm_add_error_le_of_approx (a b : K) (c d : ℂ) (hfin : RCOps.IsFinite (a + b)) :
    let u := unitRoundoff R
    ‖⌜a + b⌝ - (c + d)‖ ≤
      (1 + u) * (‖⌜a⌝ - c‖ + ‖⌜b⌝ - d‖) + u * ‖c + d‖ := by
  dsimp only
  obtain ⟨hre, him⟩ := hfin
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hR := LawfulRoundingROps.isRoundingModel (R := R)
  have e1 : |toReal (RCOps.re (a + b)) - (c.re + d.re)| ≤
      (1 + unitRoundoff R) * |toReal (RCOps.re a) - c.re| +
        (1 + unitRoundoff R) * |toReal (RCOps.re b) - d.re| + unitRoundoff R * |c.re + d.re| := by
    have := add_error_le_of_approx_both hR (a := RCOps.re a) (b := RCOps.re b) (x := c.re)
      (y := d.re) (E := |toReal (RCOps.re a) - c.re|) (F := |toReal (RCOps.re b) - d.re|)
      le_rfl le_rfl
      (by rwa [LawfulRoundingRCOps.re_add] at hre)
    rw [← LawfulRoundingRCOps.re_add] at this
    linarith
  have e2 : |toReal (RCOps.im (a + b)) - (c.im + d.im)| ≤
      (1 + unitRoundoff R) * |toReal (RCOps.im a) - c.im| +
        (1 + unitRoundoff R) * |toReal (RCOps.im b) - d.im| + unitRoundoff R * |c.im + d.im| := by
    have := add_error_le_of_approx_both hR (a := RCOps.im a) (b := RCOps.im b) (x := c.im)
      (y := d.im) (E := |toReal (RCOps.im a) - c.im|) (F := |toReal (RCOps.im b) - d.im|)
      le_rfl le_rfl
      (by rwa [LawfulRoundingRCOps.im_add] at him)
    rw [← LawfulRoundingRCOps.im_add] at this
    linarith
  have hk := Complex.norm_le_norm_add_norm_of_abs_le
    (⌜a + b⌝ - (c + d))
    ((1 + unitRoundoff R) * |(⌜a⌝ - c).re| +
      (1 + unitRoundoff R) * |(⌜b⌝ - d).re|)
    ((1 + unitRoundoff R) * |(⌜a⌝ - c).im| +
      (1 + unitRoundoff R) * |(⌜b⌝ - d).im|)
    (unitRoundoff R * |(c + d).re|) (unitRoundoff R * |(c + d).im|)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by simpa [RCOps.toComplex_re, RCOps.toComplex_im] using e1)
    (by simpa [RCOps.toComplex_re, RCOps.toComplex_im] using e2)
  have hk2 := Complex.norm_le_norm_add_norm_of_abs_le
    (⟨(1 + unitRoundoff R) * |(⌜a⌝ - c).re| +
      (1 + unitRoundoff R) * |(⌜b⌝ - d).re|,
      (1 + unitRoundoff R) * |(⌜a⌝ - c).im| +
      (1 + unitRoundoff R) * |(⌜b⌝ - d).im|⟩ : ℂ)
    ((1 + unitRoundoff R) * |(⌜a⌝ - c).re|)
    ((1 + unitRoundoff R) * |(⌜a⌝ - c).im|)
    ((1 + unitRoundoff R) * |(⌜b⌝ - d).re|)
    ((1 + unitRoundoff R) * |(⌜b⌝ - d).im|)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [abs_of_nonneg (by positivity)]) (by rw [abs_of_nonneg (by positivity)])
  rw [Complex.norm_mk_mul_abs _ (by positivity), Complex.norm_mk_mul_abs _ (by positivity)] at hk2
  rw [Complex.norm_mk_mul_abs _ hu] at hk
  linarith

/-- Multiplication with an approximate left operand, `‖⌜a⌝ - c‖ ≤ E`:
`‖⌜a * b⌝ - c * ⌜b⌝‖ ≤ μ (‖c‖ + E) ‖⌜b⌝‖ + κ + E ‖⌜b⌝‖` when `a * b` is finite and `2 u < 1`. -/
theorem norm_mul_error_le_of_approx (a b : K) (c : ℂ) {E : ℝ}
    (ha : ‖⌜a⌝ - c‖ ≤ E) (hfin : RCOps.IsFinite (a * b))
    (hu2 : GammaValid (unitRoundoff R) 2) :
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    ‖⌜a * b⌝ - c * ⌜b⌝‖ ≤
      μ * (‖c‖ + E) * ‖⌜b⌝‖ + κ + E * ‖⌜b⌝‖ := by
  intro μ κ
  have hμ : 0 ≤ μ := cmulRelErr_nonneg hu2
  have h1 : ‖⌜a * b⌝ - ⌜a⌝ * ⌜b⌝‖ ≤
      μ * ‖⌜a⌝‖ * ‖⌜b⌝‖ + κ := norm_mul_error_le a b hfin hu2
  have h2 : ‖⌜a⌝ * ⌜b⌝ - c * ⌜b⌝‖ ≤
      E * ‖⌜b⌝‖ := by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h3 : ‖⌜a⌝‖ ≤ ‖c‖ + E := by
    have := norm_le_insert' (⌜a⌝) c
    linarith
  have h4 : μ * ‖⌜a⌝‖ * ‖⌜b⌝‖ ≤
      μ * (‖c‖ + E) * ‖⌜b⌝‖ := by
    gcongr
  calc ‖⌜a * b⌝ - c * ⌜b⌝‖
      ≤ ‖⌜a * b⌝ - ⌜a⌝ * ⌜b⌝‖ +
        ‖⌜a⌝ * ⌜b⌝ - c * ⌜b⌝‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- Multiplication with an approximate right operand, `‖⌜a⌝ - c‖ ≤ E`:
`‖⌜b * a⌝ - ⌜b⌝ * c‖ ≤ μ ‖⌜b⌝‖ (‖c‖ + E) + κ + ‖⌜b⌝‖ E` when `b * a` is finite and `2 u < 1`. -/
theorem norm_mul_error_le_of_approx_right (a b : K) (c : ℂ) {E : ℝ}
    (ha : ‖⌜a⌝ - c‖ ≤ E) (hfin : RCOps.IsFinite (b * a))
    (hu2 : GammaValid (unitRoundoff R) 2) :
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    ‖⌜b * a⌝ - ⌜b⌝ * c‖ ≤
      μ * ‖⌜b⌝‖ * (‖c‖ + E) + κ + ‖⌜b⌝‖ * E := by
  intro μ κ
  have hμ : 0 ≤ μ := cmulRelErr_nonneg hu2
  have h1 : ‖⌜b * a⌝ - ⌜b⌝ * ⌜a⌝‖ ≤
      μ * ‖⌜b⌝‖ * ‖⌜a⌝‖ + κ := norm_mul_error_le b a hfin hu2
  have h2 : ‖⌜b⌝ * ⌜a⌝ - ⌜b⌝ * c‖ ≤
      ‖⌜b⌝‖ * E := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  have h3 : ‖⌜a⌝‖ ≤ ‖c‖ + E := by
    have := norm_le_insert' (⌜a⌝) c
    linarith
  have h4 : μ * ‖⌜b⌝‖ * ‖⌜a⌝‖ ≤
      μ * ‖⌜b⌝‖ * (‖c‖ + E) := by
    gcongr
  calc ‖⌜b * a⌝ - ⌜b⌝ * c‖
      ≤ ‖⌜b * a⌝ - ⌜b⌝ * ⌜a⌝‖ +
        ‖⌜b⌝ * ⌜a⌝ - ⌜b⌝ * c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- The `axpy` entry `y + a * x`: one complex product and one addition (the complex counterpart of
`IsRoundingModel.add_mul_error_le`). -/
theorem norm_add_mul_error_le {a x y : K} (hfin : RCOps.IsFinite (y + a * x))
    (hu2 : GammaValid (unitRoundoff R) 2) :
    let u := unitRoundoff R
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    ‖⌜y + a * x⌝ -
        (⌜y⌝ + ⌜a⌝ * ⌜x⌝)‖ ≤
      ((1 + u) * (1 + μ) - 1) * ‖⌜a⌝‖ * ‖⌜x⌝‖ +
        u * ‖⌜y⌝‖ + (1 + u) * κ := by
  intro u μ κ
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg
  have hμ : 0 ≤ μ := cmulRelErr_nonneg hu2
  have hre := hfin.1
  have him := hfin.2
  rw [LawfulRoundingRCOps.re_add] at hre
  rw [LawfulRoundingRCOps.im_add] at him
  have h1 : ‖⌜a * x⌝ - ⌜a⌝ * ⌜x⌝‖ ≤
      μ * ‖⌜a⌝‖ * ‖⌜x⌝‖ + κ :=
    norm_mul_error_le _ _
      ⟨(LawfulRoundingROps.isFinite_add hre).2, (LawfulRoundingROps.isFinite_add him).2⟩ hu2
  have h2 : ‖⌜y + a * x⌝ -
        (⌜y⌝ + ⌜a⌝ * ⌜x⌝)‖ ≤
      (1 + u) * ‖⌜a * x⌝ - ⌜a⌝ * ⌜x⌝‖ +
        u * ‖⌜y⌝ + ⌜a⌝ * ⌜x⌝‖ :=
    norm_add_error_le_of_approx_right _ _ _ hfin
  have h3 : ‖⌜y⌝ + ⌜a⌝ * ⌜x⌝‖ ≤
      ‖⌜y⌝‖ + ‖⌜a⌝‖ * ‖⌜x⌝‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left h1 (by linarith : (0 : ℝ) ≤ 1 + u),
    mul_le_mul_of_nonneg_left h3 hu]
/-- The `ger` entry `A + α * x * y`: two complex products and one addition (the complex counterpart
of `IsRoundingModel.add_mul_mul_error_le`). -/
theorem norm_add_mul_mul_error_le {al x y a : K} (hfin : RCOps.IsFinite (a + al * x * y))
    (hu2 : GammaValid (unitRoundoff R) 2) :
    let u := unitRoundoff R
    let μ := cmulRelErr R
    let κ := cmulAbsErr R
    ‖⌜a + al * x * y⌝ -
        (⌜a⌝ + ⌜al⌝ * ⌜x⌝ * ⌜y⌝)‖ ≤
      ((1 + u) * (1 + μ) ^ 2 - 1) * ‖⌜al⌝‖ * ‖⌜x⌝‖ *
          ‖⌜y⌝‖ + u * ‖⌜a⌝‖ +
        (1 + u) * ((1 + μ) * ‖⌜y⌝‖ + 1) * κ := by
  intro u μ κ
  have hu : 0 ≤ u := LawfulRoundingROps.unitRoundoff_nonneg
  have hμ : 0 ≤ μ := cmulRelErr_nonneg hu2
  have hre := hfin.1
  have him := hfin.2
  rw [LawfulRoundingRCOps.re_add] at hre
  rw [LawfulRoundingRCOps.im_add] at him
  have hfin2 : RCOps.IsFinite (al * x * y) :=
    ⟨(LawfulRoundingROps.isFinite_add hre).2, (LawfulRoundingROps.isFinite_add him).2⟩
  have hfin1 := (isFinite_of_isFinite_re_mul _ _ hfin2.1).1
  have h1 : ‖⌜al * x⌝ - ⌜al⌝ * ⌜x⌝‖ ≤
      μ * ‖⌜al⌝‖ * ‖⌜x⌝‖ + κ :=
    norm_mul_error_le al x hfin1 hu2
  have h2 : ‖⌜al * x * y⌝ -
        ⌜al⌝ * ⌜x⌝ * ⌜y⌝‖ ≤
      μ * (‖⌜al⌝ * ⌜x⌝‖ +
          (μ * ‖⌜al⌝‖ * ‖⌜x⌝‖ + κ)) * ‖⌜y⌝‖ + κ +
        (μ * ‖⌜al⌝‖ * ‖⌜x⌝‖ + κ) * ‖⌜y⌝‖ :=
    norm_mul_error_le_of_approx _ _ _ h1 hfin2 hu2
  have h3 : ‖⌜a + al * x * y⌝ -
        (⌜a⌝ + ⌜al⌝ * ⌜x⌝ * ⌜y⌝)‖ ≤
      (1 + u) * ‖⌜al * x * y⌝ -
          ⌜al⌝ * ⌜x⌝ * ⌜y⌝‖ +
        u * ‖⌜a⌝ + ⌜al⌝ * ⌜x⌝ * ⌜y⌝‖ :=
    norm_add_error_le_of_approx_right _ _ _ hfin
  rw [norm_mul] at h2
  have h5 : ‖⌜a⌝ + ⌜al⌝ * ⌜x⌝ * ⌜y⌝‖ ≤
      ‖⌜a⌝‖ + ‖⌜al⌝‖ * ‖⌜x⌝‖ *
        ‖⌜y⌝‖ := by
    refine (norm_add_le _ _).trans ?_
    rw [norm_mul, norm_mul]
  nlinarith [mul_le_mul_of_nonneg_left h2 (by linarith : (0 : ℝ) ≤ 1 + u),
    mul_le_mul_of_nonneg_left h5 hu]

end NumLean.LawfulRoundingRCOps
