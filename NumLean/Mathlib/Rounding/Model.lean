/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Standard model of floating-point arithmetic

`IsRoundingModel toReal IsFinite u η` says that the arithmetic of `R` rounds like floating point in
the sense of Higham, *Accuracy and Stability of Numerical Algorithms*, §2.2: each basic operation
returns the exact result up to a relative error `u` (unit roundoff), plus an absolute error `η` for
multiplication and division (underflow). Addition and subtraction are exact in the underflow range,
so they have no `η` term; adding to `0` is exact too (`toReal_zero_add`), which makes a loop that
starts from `0` a summation tree of depth `N - 1`.

The structure is a `Prop` of hypotheses: no data and no class. The field `isRoundingModel` of
`LawfulRoundingROps` (`NumLean/Rounding/Scalar.lean`) is an instance of it.

All laws are conditional on the result being finite. Non-finite values propagate through `+`, `-`
and `*` (`isFinite_add`, …), so for expressions built from these it is enough to assume that the
final result is finite.
-/

namespace NumLean.Rounding

/-- The standard model of floating-point arithmetic (Higham §2.2) with unit roundoff `u` and
underflow constant `η`, for the interpretation `toReal` of `R` (meaningful for finite values) and
the finiteness predicate `IsFinite`. -/
structure IsRoundingModel {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
    (toReal : R → ℝ) (IsFinite : R → Prop) (u η : ℝ) : Prop where
  u_nonneg : 0 ≤ u
  η_nonneg : 0 ≤ η
  isFinite_add {a b : R} : IsFinite (a + b) → IsFinite a ∧ IsFinite b
  isFinite_sub {a b : R} : IsFinite (a - b) → IsFinite a ∧ IsFinite b
  isFinite_mul {a b : R} : IsFinite (a * b) → IsFinite a ∧ IsFinite b
  add_error_le {a b : R} : IsFinite (a + b) →
    |toReal (a + b) - (toReal a + toReal b)| ≤ u * |toReal a + toReal b|
  sub_error_le {a b : R} : IsFinite (a - b) →
    |toReal (a - b) - (toReal a - toReal b)| ≤ u * |toReal a - toReal b|
  mul_error_le {a b : R} : IsFinite (a * b) →
    |toReal (a * b) - toReal a * toReal b| ≤ u * |toReal a * toReal b| + η
  div_error_le {a b : R} : IsFinite a → IsFinite b → IsFinite (a / b) →
    |toReal (a / b) - toReal a / toReal b| ≤ u * |toReal a / toReal b| + η
  /-- `0` is interpreted as `0`. -/
  toReal_zero : toReal 0 = 0
  /-- Adding to `0` is exact: the first addition of a loop `acc := 0; acc := acc + h a` is. -/
  toReal_zero_add {a : R} : IsFinite (0 + a) → toReal (0 + a) = toReal a

/-- Relative-error form of an error bound (Higham's `fl(x op y) = (x op y)(1 + δ)`). -/
theorem exists_eq_mul_one_add_of_abs_sub_le {x y u : ℝ} (hu : 0 ≤ u) (h : |x - y| ≤ u * |y|) :
    ∃ δ, |δ| ≤ u ∧ x = y * (1 + δ) := by
  rcases eq_or_ne y 0 with rfl | hy
  · refine ⟨0, by simpa using hu, ?_⟩
    simpa using h
  · refine ⟨(x - y) / y, ?_, by field_simp; ring⟩
    rw [abs_div, div_le_iff₀ (abs_pos.mpr hy)]
    exact h

variable {R : Type*} [Add R] [Sub R] [Mul R] [Div R] [Zero R]
  {toReal : R → ℝ} {IsFinite : R → Prop} {u η : ℝ}

theorem IsRoundingModel.toReal_add_eq_mul_one_add (hm : IsRoundingModel toReal IsFinite u η)
    {a b : R} (h : IsFinite (a + b)) :
    ∃ δ, |δ| ≤ u ∧ toReal (a + b) = (toReal a + toReal b) * (1 + δ) :=
  exists_eq_mul_one_add_of_abs_sub_le hm.u_nonneg (hm.add_error_le h)

theorem IsRoundingModel.toReal_sub_eq_mul_one_add (hm : IsRoundingModel toReal IsFinite u η)
    {a b : R} (h : IsFinite (a - b)) :
    ∃ δ, |δ| ≤ u ∧ toReal (a - b) = (toReal a - toReal b) * (1 + δ) :=
  exists_eq_mul_one_add_of_abs_sub_le hm.u_nonneg (hm.sub_error_le h)

end NumLean.Rounding
