module

public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Scalars.Float64.Rounding
public import NumLean.Mathlib.Rounding.Approx
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# `Complex64` and the standard model

`Complex64` is a pair of `Float`s, and `+`, `-`, negation, `star` and `make` act componentwise, so the
componentwise laws of `LawfulRoundingRCOps` hold by `rfl`. Multiplication is NumLean's formula
`⟨a * c - b * d, a * d + b * c⟩`; its bounds are the toolkit's `mul_sub_mul_error_le` and
`mul_add_mul_error_le` at `Float`, with `2 u < 1` for `u = unitRoundoff Float`.
-/

namespace NumLean

namespace Complex64

private theorem two_mul_unitRoundoff_lt_one : (2 : ℝ) * unitRoundoff Float < 1 := by
  rw [Float.unitRoundoff_eq_two_zpow]
  norm_num

end Complex64

instance : LawfulRoundingRCOps (R := Float) Complex64 where
  re_zero := rfl
  im_zero := rfl
  re_make _ _ := rfl
  im_make _ _ := rfl
  re_add _ _ := rfl
  im_add _ _ := rfl
  re_sub _ _ := rfl
  im_sub _ _ := rfl
  re_neg _ := rfl
  im_neg _ := rfl
  re_star _ := rfl
  im_star _ := rfl
  isFinite_of_isFinite_re_mul z w h := by
    change ROps.isFinite (z.re * w.re - z.im * w.im) = true at h
    obtain ⟨h1, h2⟩ := Float.isFinite_sub h
    obtain ⟨hzr, hwr⟩ := Float.isFinite_mul h1
    obtain ⟨hzi, hwi⟩ := Float.isFinite_mul h2
    exact ⟨hzr, hzi, hwr, hwi⟩
  isFinite_of_isFinite_im_mul z w h := by
    change ROps.isFinite (z.re * w.im + z.im * w.re) = true at h
    obtain ⟨h1, h2⟩ := Float.isFinite_add h
    obtain ⟨hzr, hwi⟩ := Float.isFinite_mul h1
    obtain ⟨hzi, hwr⟩ := Float.isFinite_mul h2
    exact ⟨hzr, hzi, hwr, hwi⟩
  re_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float)).mul_sub_mul_error_le
      (p := z.re) (q := w.re) (r := z.im) (s := w.im) h Complex64.two_mul_unitRoundoff_lt_one
  im_mul_error_le z w h :=
    (LawfulRoundingROps.isRoundingModel (R := Float)).mul_add_mul_error_le
      (p := z.re) (q := w.im) (r := z.im) (s := w.re) h Complex64.two_mul_unitRoundoff_lt_one

end NumLean
