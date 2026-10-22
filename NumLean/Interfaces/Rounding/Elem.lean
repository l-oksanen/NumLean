module

public import NumLean.Interfaces.Rounding.ROps

@[expose] public section

/-!
# Accuracy of the elementary functions (tier 3)

`ElementaryFnAccuracy R` is an **assumption** on the libm of `R`: each elementary function `f`
returns its exact value up to `ulpBudget f` units of the unit roundoff `u`, relative, plus the
underflow bound `η`, whenever argument and result are finite. It carries data (the budgets), so it
has no `Lawful` prefix, and it has no `Float` instance: core makes these functions opaque libm
calls, so theorems take `[ElementaryFnAccuracy Float]` as a hypothesis. A `k`-ulp libm gives
`ulpBudget = 2k`, since one ulp is `2u` relative.

`ElementaryFn` and `ElementaryFn₂` enumerate the unary and binary functions, with `eval` (the
`ROps` fields) and `evalReal` (the Mathlib functions of the `LawfulROps.*_eq_ofReal` laws, collected
in `LawfulROps.eval_eq_ofReal`).
-/

namespace NumLean

universe u

/-- The unary elementary functions of `ROps`. -/
inductive ElementaryFn
  | exp | exp2 | log | log2 | log10 | sin | cos | tan | asin | acos | atan
  | sinh | cosh | tanh | asinh | acosh | atanh | cbrt
  deriving DecidableEq

/-- The binary elementary functions of `ROps`. -/
inductive ElementaryFn₂
  | pow | atan2
  deriving DecidableEq

/-- The `ROps` field of an elementary function. -/
def ElementaryFn.eval {R : Type u} [ROps R] : ElementaryFn → R → R
  | .exp => ROps.exp
  | .exp2 => ROps.exp2
  | .log => ROps.log
  | .log2 => ROps.log2
  | .log10 => ROps.log10
  | .sin => ROps.sin
  | .cos => ROps.cos
  | .tan => ROps.tan
  | .asin => ROps.asin
  | .acos => ROps.acos
  | .atan => ROps.atan
  | .sinh => ROps.sinh
  | .cosh => ROps.cosh
  | .tanh => ROps.tanh
  | .asinh => ROps.asinh
  | .acosh => ROps.acosh
  | .atanh => ROps.atanh
  | .cbrt => ROps.cbrt

/-- The real function that an elementary function stands for (see `LawfulROps.*_eq_ofReal`). -/
noncomputable def ElementaryFn.evalReal : ElementaryFn → ℝ → ℝ
  | .exp => Real.exp
  | .exp2 => fun x => (2 : ℝ) ^ x
  | .log => Real.log
  | .log2 => Real.logb 2
  | .log10 => Real.logb 10
  | .sin => Real.sin
  | .cos => Real.cos
  | .tan => Real.tan
  | .asin => Real.arcsin
  | .acos => Real.arccos
  | .atan => Real.arctan
  | .sinh => Real.sinh
  | .cosh => Real.cosh
  | .tanh => Real.tanh
  | .asinh => Real.arsinh
  | .acosh => Real.arcosh
  | .atanh => Real.artanh
  | .cbrt => realCbrt

/-- The `ROps` field of a binary elementary function (`atan2 y x` with `y` first). -/
def ElementaryFn₂.eval {R : Type u} [ROps R] : ElementaryFn₂ → R → R → R
  | .pow => ROps.pow
  | .atan2 => ROps.atan2

/-- The real function of a binary elementary function: `x ^ y` (rpow) and `realAtan2 y x`. -/
noncomputable def ElementaryFn₂.evalReal : ElementaryFn₂ → ℝ → ℝ → ℝ
  | .pow => fun x y => x ^ y
  | .atan2 => realAtan2

namespace LawfulROps

variable {R : Type u} [ROps R] [ToReal R] [LawfulROps R]

/-- The 16 unary `*_eq_ofReal` laws of `LawfulROps` in one: `evalReal` and the laws cannot drift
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

/-- Accuracy assumption on the elementary functions of `R`: relative error at most
`ulpBudget f * u` plus the underflow bound `η` when argument and result are finite. Core makes
these functions opaque libm calls, so theorems take `[ElementaryFnAccuracy Float]` as a
hypothesis; a `k`-ulp libm gives `ulpBudget = 2k`. -/
@[hierarchy_graph algebra_lawful]
class ElementaryFnAccuracy (R : Type u) [ROps R] [ToReal R] where
  ulpBudget : ElementaryFn → ℝ
  ulpBudget₂ : ElementaryFn₂ → ℝ
  ulpBudget_nonneg : ∀ f, 0 ≤ ulpBudget f
  ulpBudget₂_nonneg : ∀ f, 0 ≤ ulpBudget₂ f
  error_le (f : ElementaryFn) {x : R} : ROps.isFinite x = true →
    ROps.isFinite (f.eval x) = true →
    |toReal (f.eval x) - f.evalReal (toReal x)| ≤
      ulpBudget f * unitRoundoff R * |f.evalReal (toReal x)| + underflowBound R
  error_le₂ (f : ElementaryFn₂) {x y : R} : ROps.isFinite x = true → ROps.isFinite y = true →
    ROps.isFinite (f.eval x y) = true →
    |toReal (f.eval x y) - f.evalReal (toReal x) (toReal y)| ≤
      ulpBudget₂ f * unitRoundoff R * |f.evalReal (toReal x) (toReal y)| + underflowBound R

namespace ElementaryFnAccuracy

variable {R : Type u} [ROps R] [ToReal R] [ElementaryFnAccuracy R]

theorem exp_error_le {x : R} (hx : ROps.isFinite x = true) (h : ROps.isFinite (ROps.exp x) = true) :
    |toReal (ROps.exp x) - Real.exp (toReal x)| ≤
      ulpBudget R ElementaryFn.exp * unitRoundoff R * |Real.exp (toReal x)| + underflowBound R :=
  error_le ElementaryFn.exp hx h

theorem log_error_le {x : R} (hx : ROps.isFinite x = true) (h : ROps.isFinite (ROps.log x) = true) :
    |toReal (ROps.log x) - Real.log (toReal x)| ≤
      ulpBudget R ElementaryFn.log * unitRoundoff R * |Real.log (toReal x)| + underflowBound R :=
  error_le ElementaryFn.log hx h

theorem sin_error_le {x : R} (hx : ROps.isFinite x = true) (h : ROps.isFinite (ROps.sin x) = true) :
    |toReal (ROps.sin x) - Real.sin (toReal x)| ≤
      ulpBudget R ElementaryFn.sin * unitRoundoff R * |Real.sin (toReal x)| + underflowBound R :=
  error_le ElementaryFn.sin hx h

theorem cos_error_le {x : R} (hx : ROps.isFinite x = true) (h : ROps.isFinite (ROps.cos x) = true) :
    |toReal (ROps.cos x) - Real.cos (toReal x)| ≤
      ulpBudget R ElementaryFn.cos * unitRoundoff R * |Real.cos (toReal x)| + underflowBound R :=
  error_le ElementaryFn.cos hx h

theorem pow_error_le {x y : R} (hx : ROps.isFinite x = true) (hy : ROps.isFinite y = true)
    (h : ROps.isFinite (ROps.pow x y) = true) :
    |toReal (ROps.pow x y) - toReal x ^ toReal y| ≤
      ulpBudget₂ R ElementaryFn₂.pow * unitRoundoff R * |toReal x ^ toReal y| + underflowBound R :=
  error_le₂ ElementaryFn₂.pow hx hy h

end ElementaryFnAccuracy

end NumLean
