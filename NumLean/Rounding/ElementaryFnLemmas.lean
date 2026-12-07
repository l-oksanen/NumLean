/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.ElementaryFn
public import NumLean.Scalar.ROpsLemmas

@[expose] public section

/-!
# Lemmas on the elementary functions

`LawfulROps.eval_eq_ofReal` collects the `*_eq_ofReal` laws of `LawfulROps` through
`ElementaryFn.eval`/`evalReal`, with the `toReal` forms, and `ElementaryFnAccuracy.*_error_le` state
`ElementaryFnAccuracy.error_le` for the individual functions `exp`, `log`, `sin`, `cos`, `pow`.

It serves `Rounding/ElementaryFn.lean`.
-/

namespace NumLean

universe u

namespace LawfulROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulROps R]

/-- The 18 unary `*_eq_ofReal` laws of `LawfulROps` in one: `evalReal` and the laws cannot drift
apart without this theorem failing to compile. -/
theorem eval_eq_ofReal (f : ElementaryFn) (x : R) :
    f.eval x = ToReal.ofReal (f.evalReal (toReal x)) := by
  cases f
  all_goals first
    | exact exp_eq_ofReal x | exact exp2_eq_ofReal x | exact log_eq_ofReal x
    | exact log2_eq_ofReal x | exact log10_eq_ofReal x | exact sin_eq_ofReal x
    | exact cos_eq_ofReal x | exact tan_eq_ofReal x | exact asin_eq_ofReal x
    | exact acos_eq_ofReal x | exact atan_eq_ofReal x | exact sinh_eq_ofReal x
    | exact cosh_eq_ofReal x | exact tanh_eq_ofReal x | exact asinh_eq_ofReal x
    | exact acosh_eq_ofReal x | exact atanh_eq_ofReal x | exact cbrt_eq_ofReal x

/-- The binary elementary functions: `pow` (rpow) and `atan2` (`realAtan2`, `y` first). -/
theorem eval₂_eq_ofReal (f : ElementaryFn₂) (x y : R) :
    f.eval x y = ToReal.ofReal (f.evalReal (toReal x) (toReal y)) := by
  cases f
  · exact pow_eq_ofReal x y
  · exact atan2_eq_ofReal x y

theorem toReal_eval (f : ElementaryFn) (x : R) : toReal (f.eval x) = f.evalReal (toReal x) := by
  rw [eval_eq_ofReal, toReal_ofReal]

theorem toReal_eval₂ (f : ElementaryFn₂) (x y : R) :
    toReal (f.eval x y) = f.evalReal (toReal x) (toReal y) := by
  rw [eval₂_eq_ofReal, toReal_ofReal]

end LawfulROps

namespace ElementaryFnAccuracy

variable {R : Type u} [ROps R] [ToReal R] [ElementaryFnAccuracy R]

theorem exp_error_le {x : R} (hx : ROps.IsFinite x) (h : ROps.IsFinite (ROps.exp x)) :
    |toReal (ROps.exp x) - Real.exp (toReal x)| ≤
      ulpBudget R ElementaryFn.exp * unitRoundoff R * |Real.exp (toReal x)| + underflowBound R :=
  error_le ElementaryFn.exp hx h

theorem log_error_le {x : R} (hx : ROps.IsFinite x) (h : ROps.IsFinite (ROps.log x)) :
    |toReal (ROps.log x) - Real.log (toReal x)| ≤
      ulpBudget R ElementaryFn.log * unitRoundoff R * |Real.log (toReal x)| + underflowBound R :=
  error_le ElementaryFn.log hx h

theorem sin_error_le {x : R} (hx : ROps.IsFinite x) (h : ROps.IsFinite (ROps.sin x)) :
    |toReal (ROps.sin x) - Real.sin (toReal x)| ≤
      ulpBudget R ElementaryFn.sin * unitRoundoff R * |Real.sin (toReal x)| + underflowBound R :=
  error_le ElementaryFn.sin hx h

theorem cos_error_le {x : R} (hx : ROps.IsFinite x) (h : ROps.IsFinite (ROps.cos x)) :
    |toReal (ROps.cos x) - Real.cos (toReal x)| ≤
      ulpBudget R ElementaryFn.cos * unitRoundoff R * |Real.cos (toReal x)| + underflowBound R :=
  error_le ElementaryFn.cos hx h

theorem pow_error_le {x y : R} (hx : ROps.IsFinite x) (hy : ROps.IsFinite y)
    (h : ROps.IsFinite (ROps.pow x y)) :
    |toReal (ROps.pow x y) - toReal x ^ toReal y| ≤
      ulpBudget₂ R ElementaryFn₂.pow * unitRoundoff R * |toReal x ^ toReal y| + underflowBound R :=
  error_le₂ ElementaryFn₂.pow hx hy h

end ElementaryFnAccuracy

end NumLean
