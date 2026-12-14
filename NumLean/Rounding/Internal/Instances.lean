/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.Float64
public import NumLean.Rounding.Internal.Float32
public import NumLean.Rounding.Internal.IEEE.Constants
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Real
public import NumLean.Mathlib.Rounding.Approx

@[expose] public section

/-!
# The proofs behind the complex rounding instances

The rounding laws of complex multiplication for `Complex64`, `Complex32` and `ℂ`, stated as the
theorems that `NumLean/Rounding/Instances.lean` names as instances. `Complex64` and `Complex32` are
pairs of `Float64` and `Float32`, and `+`, `-`, negation, `star` and `make` act componentwise, so the
componentwise laws of `LawfulRoundingRCOps` hold by `rfl`; the bounds of multiplication are the
toolkit's `mul_sub_mul_error_le` and `mul_add_mul_error_le`, with `2 u < 1`
(`IEEEBinary.gammaValid_two`). `ℂ` is exact, so the bounds hold with `gamma 0 2 = 0`.
-/

namespace NumLean.Internal

theorem instLawfulRoundingRCOpsFloat64Complex64 (_ : LawfulRoundingROps Float64) : LawfulRoundingRCOps (R := Float64) Complex64 where
  npow_two _ := rfl
  npow_three _ := rfl
  isFinite_of_isFinite_re_mul z w h := by
    change ROps.IsFinite (z.re * w.re - z.im * w.im) at h
    obtain ⟨h1, h2⟩ := LawfulRoundingROps.isFinite_sub h
    obtain ⟨hzr, hwr⟩ := LawfulRoundingROps.isFinite_mul h1
    obtain ⟨hzi, hwi⟩ := LawfulRoundingROps.isFinite_mul h2
    exact ⟨⟨hzr, hzi⟩, hwr, hwi⟩
  isFinite_of_isFinite_im_mul z w h := by
    change ROps.IsFinite (z.re * w.im + z.im * w.re) at h
    obtain ⟨h1, h2⟩ := LawfulRoundingROps.isFinite_add h
    obtain ⟨hzr, hwi⟩ := LawfulRoundingROps.isFinite_mul h1
    obtain ⟨hzi, hwr⟩ := LawfulRoundingROps.isFinite_mul h2
    exact ⟨⟨hzr, hzi⟩, hwr, hwi⟩
  re_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float64)).mul_sub_mul_error_le
      (p := z.re) (q := w.re) (r := z.im) (s := w.im) h IEEEBinary.gammaValid_two
  im_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float64)).mul_add_mul_error_le
      (p := z.re) (q := w.im) (r := z.im) (s := w.re) h IEEEBinary.gammaValid_two

theorem instLawfulRoundingRCOpsFloat32Complex32 (_ : LawfulRoundingROps Float32) : LawfulRoundingRCOps (R := Float32) Complex32 where
  npow_two _ := rfl
  npow_three _ := rfl
  isFinite_of_isFinite_re_mul z w h := by
    change ROps.IsFinite (z.re * w.re - z.im * w.im) at h
    obtain ⟨h1, h2⟩ := LawfulRoundingROps.isFinite_sub h
    obtain ⟨hzr, hwr⟩ := LawfulRoundingROps.isFinite_mul h1
    obtain ⟨hzi, hwi⟩ := LawfulRoundingROps.isFinite_mul h2
    exact ⟨⟨hzr, hzi⟩, hwr, hwi⟩
  isFinite_of_isFinite_im_mul z w h := by
    change ROps.IsFinite (z.re * w.im + z.im * w.re) at h
    obtain ⟨h1, h2⟩ := LawfulRoundingROps.isFinite_add h
    obtain ⟨hzr, hwi⟩ := LawfulRoundingROps.isFinite_mul h1
    obtain ⟨hzi, hwr⟩ := LawfulRoundingROps.isFinite_mul h2
    exact ⟨⟨hzr, hzi⟩, hwr, hwi⟩
  re_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float32)).mul_sub_mul_error_le
      (p := z.re) (q := w.re) (r := z.im) (s := w.im) h IEEEBinary.gammaValid_two
  im_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float32)).mul_add_mul_error_le
      (p := z.re) (q := w.im) (r := z.im) (s := w.re) h IEEEBinary.gammaValid_two

theorem instLawfulRoundingRCOpsRealComplex : LawfulRoundingRCOps (R := ℝ) ℂ where
  npow_two z := pow_two z
  npow_three z := pow_three' z
  isFinite_of_isFinite_re_mul _ _ _ := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  isFinite_of_isFinite_im_mul _ _ _ := ⟨⟨rfl, rfl⟩, rfl, rfl⟩
  re_mul_error_le z w _ := by
    simp only [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero, Rounding.gamma_zero_left, zero_mul, mul_zero,
      add_zero, abs_nonpos_iff, sub_eq_zero]
    exact Complex.mul_re z w
  im_mul_error_le z w _ := by
    simp only [LawfulROps.unitRoundoff_eq_zero, LawfulROps.underflowBound_eq_zero, Rounding.gamma_zero_left, zero_mul, mul_zero,
      add_zero, abs_nonpos_iff, sub_eq_zero]
    exact Complex.mul_im z w

end NumLean.Internal
