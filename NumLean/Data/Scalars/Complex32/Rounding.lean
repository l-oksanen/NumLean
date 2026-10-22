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
`mul_add_mul_error_le` at `Float32`, with `2 u < 1` (`IEEEBinary.gammaValid_two`).
-/

namespace NumLean

instance : LawfulRoundingRCOps (R := Float32) Complex32 where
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

end NumLean
