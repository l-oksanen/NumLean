module

public import NumLean.Data.Scalars.Complex32.Algebra
public import NumLean.Data.Scalars.Float32.Rounding
public import NumLean.Mathlib.Rounding.Approx
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# `Complex32` and the standard model

`Complex32` is a pair of `Float32`s, and `+`, `-`, negation, `star` and `make` act componentwise, so the
componentwise laws (fields of `RCOps` and `ComplexPairOps`) hold by `rfl`. Multiplication is NumLean's formula
`⟨a * c - b * d, a * d + b * c⟩`; its bounds are the toolkit's `mul_sub_mul_error_le` and
`mul_add_mul_error_le` at `Float32`, with `2 u < 1` for `u = unitRoundoff Float32`.
-/

namespace NumLean

namespace Complex32

private theorem two_mul_unitRoundoff_lt_one : Rounding.GammaValid (unitRoundoff Float32) 2 := by
  norm_num [Rounding.GammaValid, Float32.unitRoundoff_eq_two_zpow]

end Complex32

instance : LawfulRoundingRCOps (R := Float32) Complex32 where
  isFinite_of_isFinite_re_mul z w h := by
    change ROps.IsFinite (z.re * w.re - z.im * w.im) at h
    obtain ⟨h1, h2⟩ := Float32.isFinite_sub h
    obtain ⟨hzr, hwr⟩ := Float32.isFinite_mul h1
    obtain ⟨hzi, hwi⟩ := Float32.isFinite_mul h2
    exact ⟨⟨hzr, hzi⟩, hwr, hwi⟩
  isFinite_of_isFinite_im_mul z w h := by
    change ROps.IsFinite (z.re * w.im + z.im * w.re) at h
    obtain ⟨h1, h2⟩ := Float32.isFinite_add h
    obtain ⟨hzr, hwi⟩ := Float32.isFinite_mul h1
    obtain ⟨hzi, hwr⟩ := Float32.isFinite_mul h2
    exact ⟨⟨hzr, hzi⟩, hwr, hwi⟩
  re_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float32)).mul_sub_mul_error_le
      (p := z.re) (q := w.re) (r := z.im) (s := w.im) h Complex32.two_mul_unitRoundoff_lt_one
  im_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float32)).mul_add_mul_error_le
      (p := z.re) (q := w.im) (r := z.im) (s := w.re) h Complex32.two_mul_unitRoundoff_lt_one

end NumLean
