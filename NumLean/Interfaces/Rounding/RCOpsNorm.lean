module

public import NumLean.Interfaces.Rounding.RCOps
public import NumLean.Mathlib.Rounding.Approx
public import NumLean.Mathlib.Rounding.Norm

@[expose] public section

/-!
# Norm bounds of complex scalar operations

From the componentwise laws of `LawfulRoundingRCOps K` (`re_mul_error_le`, `im_mul_error_le`,
`re_add`, `im_add`) and the real model, the facts the complex kernel bounds are built from, in the
norm of `RCOps.toComplex`. Notation: `z̃ := RCOps.toComplex z`, `u := unitRoundoff R`,
`η := underflowBound R`, `μ := √2 * γ 2`, `κ := √2 * (2 * (1 + u) * η)`. A value is finite when
its real and imaginary parts are.

* `norm_mul_error_le` (prototype `Cx.mul_err`, Higham Lemma 3.5): `‖(z * w)~ - z̃ * w̃‖ ≤ μ ‖z̃‖ ‖w̃‖ + κ`;
* `norm_add_error_le_of_approx_right`, `norm_add_error_le_of_approx`: addition with approximate operands;
* `norm_mul_error_le_of_approx`, `norm_mul_error_le_of_approx_right`: multiplication with an
  approximate operand.

The bounds hold with or without FMA (they come from the bounds-only multiplication laws).
-/

namespace NumLean.LawfulRoundingRCOps

open Rounding

universe u v

variable {R : Type u} {K : Type v} [ROps R] [ToReal R] [RCOps R K] [LawfulRoundingROps R]
  [LawfulRoundingRCOps K]

omit [ROps R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
private theorem toComplex_re (z : K) : (RCOps.toComplex z).re = toReal (RCOps.re z) := rfl
omit [ROps R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
private theorem toComplex_im (z : K) : (RCOps.toComplex z).im = toReal (RCOps.im z) := rfl

omit [ROps R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
private theorem norm_toComplex (z : K) :
    ‖RCOps.toComplex z‖ = Real.sqrt (toReal (RCOps.re z) ^ 2 + toReal (RCOps.im z) ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_apply, toComplex_re, toComplex_im]; congr 1; ring

/-- **Complex multiply** (prototype `Cx.mul_err`): `‖(z * w)~ - z̃ * w̃‖ ≤ √2 γ₂ ‖z̃‖ ‖w̃‖ + √2 (2 (1 + u) η)`
when `z * w` is finite and `2 u < 1`. -/
theorem norm_mul_error_le (z w : K)
    (hre : ROps.isFinite (RCOps.re (z * w)) = true) (him : ROps.isFinite (RCOps.im (z * w)) = true)
    (hu2 : (2 : ℝ) * unitRoundoff R < 1) :
    ‖RCOps.toComplex (z * w) - RCOps.toComplex z * RCOps.toComplex w‖ ≤
      Real.sqrt 2 * gamma (unitRoundoff R) 2 * ‖RCOps.toComplex z‖ * ‖RCOps.toComplex w‖ +
        Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R) := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hγ := gamma_nonneg hu (n := 2) (by simpa using hu2)
  have hre' := LawfulRoundingRCOps.re_mul_error_le z w hre
  have him' := LawfulRoundingRCOps.im_mul_error_le z w him
  set a := toReal (RCOps.re z); set b := toReal (RCOps.im z)
  set c := toReal (RCOps.re w); set d := toReal (RCOps.im w)
  have hK : 0 ≤ 2 * (1 + unitRoundoff R) * underflowBound R := by positivity
  have hb := cnorm_le (RCOps.toComplex (z * w) - RCOps.toComplex z * RCOps.toComplex w)
    (gamma (unitRoundoff R) 2 * (|a * c| + |b * d|))
    (gamma (unitRoundoff R) 2 * (|a * d| + |b * c|)) _ (by positivity) (by positivity) hK
    (by simp only [Complex.sub_re, Complex.mul_re, toComplex_re, toComplex_im]; exact hre')
    (by simp only [Complex.sub_im, Complex.mul_im, toComplex_re, toComplex_im]; exact him')
  refine hb.trans ?_
  gcongr
  have hzw : ‖RCOps.toComplex z‖ * ‖RCOps.toComplex w‖ =
      Real.sqrt ((a ^ 2 + b ^ 2) * (c ^ 2 + d ^ 2)) := by
    rw [norm_toComplex, norm_toComplex, ← Real.sqrt_mul (by positivity)]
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

/-- Addition with an approximate right operand: `‖(a + b)~ - (ã + c)‖ ≤ (1 + u) ‖b̃ - c‖ + u ‖ã + c‖`
when `a + b` is finite. -/
theorem norm_add_error_le_of_approx_right (a b : K) (c : ℂ)
    (hre : ROps.isFinite (RCOps.re (a + b)) = true) (him : ROps.isFinite (RCOps.im (a + b)) = true) :
    ‖RCOps.toComplex (a + b) - (RCOps.toComplex a + c)‖ ≤
      (1 + unitRoundoff R) * ‖RCOps.toComplex b - c‖ + unitRoundoff R * ‖RCOps.toComplex a + c‖ := by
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
  have hk := Rounding.norm_le_norm_add_norm_of_abs_le
    (RCOps.toComplex (a + b) - (RCOps.toComplex a + c))
    ((1 + unitRoundoff R) * |(RCOps.toComplex b - c).re|)
    ((1 + unitRoundoff R) * |(RCOps.toComplex b - c).im|)
    (unitRoundoff R * |(RCOps.toComplex a + c).re|)
    (unitRoundoff R * |(RCOps.toComplex a + c).im|)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by simpa [toComplex_re, toComplex_im] using e1)
    (by simpa [toComplex_re, toComplex_im] using e2)
  rwa [Rounding.norm_mk_mul_abs _ (by positivity), Rounding.norm_mk_mul_abs _ hu] at hk

omit [RCOps R K] [LawfulRoundingROps R] [LawfulRoundingRCOps K] in
private theorem abs_sub_add_le {u fl p q c d : ℝ} (hu : 0 ≤ u) (h : |fl - (p + q)| ≤ u * |p + q|) :
    |fl - (c + d)| ≤ (1 + u) * |p - c| + (1 + u) * |q - d| + u * |c + d| := by
  have h1 : |p + q| ≤ |c + d| + |p - c| + |q - d| := by
    have := abs_add_le (p - c + (q - d)) (c + d)
    have h2 := abs_add_le (p - c) (q - d)
    rw [show p - c + (q - d) + (c + d) = p + q by ring] at this
    linarith
  have h3 : |fl - (c + d)| ≤ |fl - (p + q)| + |p - c| + |q - d| := by
    have := abs_add_le (fl - (p + q)) (p - c + (q - d))
    have h2 := abs_add_le (p - c) (q - d)
    rw [show fl - (p + q) + (p - c + (q - d)) = fl - (c + d) by ring] at this
    linarith
  nlinarith [mul_le_mul_of_nonneg_left h1 hu, abs_nonneg (p - c), abs_nonneg (q - d)]

/-- Addition with two approximate operands:
`‖(a + b)~ - (c + d)‖ ≤ (1 + u) (‖ã - c‖ + ‖b̃ - d‖) + u ‖c + d‖` when `a + b` is finite. -/
theorem norm_add_error_le_of_approx (a b : K) (c d : ℂ)
    (hre : ROps.isFinite (RCOps.re (a + b)) = true) (him : ROps.isFinite (RCOps.im (a + b)) = true) :
    ‖RCOps.toComplex (a + b) - (c + d)‖ ≤
      (1 + unitRoundoff R) * (‖RCOps.toComplex a - c‖ + ‖RCOps.toComplex b - d‖) +
        unitRoundoff R * ‖c + d‖ := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have e1 := abs_sub_add_le (c := c.re) (d := d.re) hu
    (by
      have := LawfulRoundingROps.add_error_le (a := RCOps.re a) (b := RCOps.re b)
        (by rwa [LawfulRoundingRCOps.re_add] at hre)
      rwa [← LawfulRoundingRCOps.re_add] at this)
  have e2 := abs_sub_add_le (c := c.im) (d := d.im) hu
    (by
      have := LawfulRoundingROps.add_error_le (a := RCOps.im a) (b := RCOps.im b)
        (by rwa [LawfulRoundingRCOps.im_add] at him)
      rwa [← LawfulRoundingRCOps.im_add] at this)
  have hk := Rounding.norm_le_norm_add_norm_of_abs_le
    (RCOps.toComplex (a + b) - (c + d))
    ((1 + unitRoundoff R) * |(RCOps.toComplex a - c).re| +
      (1 + unitRoundoff R) * |(RCOps.toComplex b - d).re|)
    ((1 + unitRoundoff R) * |(RCOps.toComplex a - c).im| +
      (1 + unitRoundoff R) * |(RCOps.toComplex b - d).im|)
    (unitRoundoff R * |(c + d).re|) (unitRoundoff R * |(c + d).im|)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by simpa [toComplex_re, toComplex_im] using e1)
    (by simpa [toComplex_re, toComplex_im] using e2)
  have hk2 := Rounding.norm_le_norm_add_norm_of_abs_le
    (⟨(1 + unitRoundoff R) * |(RCOps.toComplex a - c).re| +
      (1 + unitRoundoff R) * |(RCOps.toComplex b - d).re|,
      (1 + unitRoundoff R) * |(RCOps.toComplex a - c).im| +
      (1 + unitRoundoff R) * |(RCOps.toComplex b - d).im|⟩ : ℂ)
    ((1 + unitRoundoff R) * |(RCOps.toComplex a - c).re|)
    ((1 + unitRoundoff R) * |(RCOps.toComplex a - c).im|)
    ((1 + unitRoundoff R) * |(RCOps.toComplex b - d).re|)
    ((1 + unitRoundoff R) * |(RCOps.toComplex b - d).im|)
    (by positivity) (by positivity) (by positivity) (by positivity)
    (by rw [abs_of_nonneg (by positivity)]) (by rw [abs_of_nonneg (by positivity)])
  rw [Rounding.norm_mk_mul_abs _ (by positivity), Rounding.norm_mk_mul_abs _ (by positivity)] at hk2
  rw [Rounding.norm_mk_mul_abs _ hu] at hk
  linarith

/-- Multiplication with an approximate left operand, `‖ã - c‖ ≤ E`:
`‖(a * b)~ - c * b̃‖ ≤ μ (‖c‖ + E) ‖b̃‖ + κ + E ‖b̃‖` when `a * b` is finite and `2 u < 1`. -/
theorem norm_mul_error_le_of_approx (a b : K) (c : ℂ) {E : ℝ}
    (ha : ‖RCOps.toComplex a - c‖ ≤ E)
    (hre : ROps.isFinite (RCOps.re (a * b)) = true) (him : ROps.isFinite (RCOps.im (a * b)) = true)
    (hu2 : (2 : ℝ) * unitRoundoff R < 1) :
    ‖RCOps.toComplex (a * b) - c * RCOps.toComplex b‖ ≤
      Real.sqrt 2 * gamma (unitRoundoff R) 2 * (‖c‖ + E) * ‖RCOps.toComplex b‖ +
        Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R) + E * ‖RCOps.toComplex b‖ := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hγ := gamma_nonneg hu (n := 2) (by simpa using hu2)
  have h1 := norm_mul_error_le a b hre him hu2
  have h2 : ‖RCOps.toComplex a * RCOps.toComplex b - c * RCOps.toComplex b‖ ≤
      E * ‖RCOps.toComplex b‖ := by
    rw [← sub_mul, norm_mul]
    exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have h3 : ‖RCOps.toComplex a‖ ≤ ‖c‖ + E := by
    have := norm_le_insert' (RCOps.toComplex a) c
    linarith
  have h4 : Real.sqrt 2 * gamma (unitRoundoff R) 2 * ‖RCOps.toComplex a‖ * ‖RCOps.toComplex b‖ ≤
      Real.sqrt 2 * gamma (unitRoundoff R) 2 * (‖c‖ + E) * ‖RCOps.toComplex b‖ := by
    have : 0 ≤ Real.sqrt 2 * gamma (unitRoundoff R) 2 := by positivity
    gcongr
  calc ‖RCOps.toComplex (a * b) - c * RCOps.toComplex b‖
      ≤ ‖RCOps.toComplex (a * b) - RCOps.toComplex a * RCOps.toComplex b‖ +
        ‖RCOps.toComplex a * RCOps.toComplex b - c * RCOps.toComplex b‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

/-- Multiplication with an approximate right operand, `‖ã - c‖ ≤ E`:
`‖(b * a)~ - b̃ * c‖ ≤ μ ‖b̃‖ (‖c‖ + E) + κ + ‖b̃‖ E` when `b * a` is finite and `2 u < 1`. -/
theorem norm_mul_error_le_of_approx_right (a b : K) (c : ℂ) {E : ℝ}
    (ha : ‖RCOps.toComplex a - c‖ ≤ E)
    (hre : ROps.isFinite (RCOps.re (b * a)) = true) (him : ROps.isFinite (RCOps.im (b * a)) = true)
    (hu2 : (2 : ℝ) * unitRoundoff R < 1) :
    ‖RCOps.toComplex (b * a) - RCOps.toComplex b * c‖ ≤
      Real.sqrt 2 * gamma (unitRoundoff R) 2 * ‖RCOps.toComplex b‖ * (‖c‖ + E) +
        Real.sqrt 2 * (2 * (1 + unitRoundoff R) * underflowBound R) + ‖RCOps.toComplex b‖ * E := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hγ := gamma_nonneg hu (n := 2) (by simpa using hu2)
  have h1 := norm_mul_error_le b a hre him hu2
  have h2 : ‖RCOps.toComplex b * RCOps.toComplex a - RCOps.toComplex b * c‖ ≤
      ‖RCOps.toComplex b‖ * E := by
    rw [← mul_sub, norm_mul]
    exact mul_le_mul_of_nonneg_left ha (norm_nonneg _)
  have h3 : ‖RCOps.toComplex a‖ ≤ ‖c‖ + E := by
    have := norm_le_insert' (RCOps.toComplex a) c
    linarith
  have h4 : Real.sqrt 2 * gamma (unitRoundoff R) 2 * ‖RCOps.toComplex b‖ * ‖RCOps.toComplex a‖ ≤
      Real.sqrt 2 * gamma (unitRoundoff R) 2 * ‖RCOps.toComplex b‖ * (‖c‖ + E) := by
    have : 0 ≤ Real.sqrt 2 * gamma (unitRoundoff R) 2 * ‖RCOps.toComplex b‖ := by positivity
    gcongr
  calc ‖RCOps.toComplex (b * a) - RCOps.toComplex b * c‖
      ≤ ‖RCOps.toComplex (b * a) - RCOps.toComplex b * RCOps.toComplex a‖ +
        ‖RCOps.toComplex b * RCOps.toComplex a - RCOps.toComplex b * c‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ _ := by linarith

end NumLean.LawfulRoundingRCOps
