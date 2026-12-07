/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Scalar

@[expose] public section

/-!
# Elementary functions and their accuracy assumption

`ElementaryFnAccuracy R` is an **assumption** on the libm of `R`: each elementary function `f`
returns its exact value up to `ulpBudget f` units of the unit roundoff `u`, relative, plus the
underflow bound `η`, whenever argument and result are finite. It carries data (the budgets), so it
has no `Lawful` prefix, and it has no `Float64` instance: core makes these functions opaque libm
calls, so theorems take `[ElementaryFnAccuracy Float64]` as a hypothesis. A `k`-ulp libm gives
`ulpBudget = 2k`, since one ulp is `2u` relative.

`ElementaryFn` and `ElementaryFn₂` enumerate the unary and binary functions, with `eval` (the
`ROps` fields) and `evalReal` (the Mathlib functions of the `LawfulROps.*_eq_ofReal` laws, collected
in `LawfulROps.eval_eq_ofReal`). The derived theorems are in `NumLean.Rounding.ElementaryFnLemmas`.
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

/-- Accuracy assumption on the elementary functions of `R`: relative error at most
`ulpBudget f * u` plus the underflow bound `η` when argument and result are finite. Core makes
these functions opaque libm calls, so theorems take `[ElementaryFnAccuracy Float64]` as a
hypothesis; a `k`-ulp libm gives `ulpBudget = 2k`. -/
@[hierarchy_graph algebra_lawful]
class ElementaryFnAccuracy (R : Type u) [ROps R] [ToReal R] where
  ulpBudget : ElementaryFn → ℝ
  ulpBudget₂ : ElementaryFn₂ → ℝ
  ulpBudget_nonneg : ∀ f, 0 ≤ ulpBudget f
  ulpBudget₂_nonneg : ∀ f, 0 ≤ ulpBudget₂ f
  error_le (f : ElementaryFn) {x : R} : ROps.IsFinite x →
    ROps.IsFinite (f.eval x) →
    |toReal (f.eval x) - f.evalReal (toReal x)| ≤
      ulpBudget f * unitRoundoff R * |f.evalReal (toReal x)| + underflowBound R
  error_le₂ (f : ElementaryFn₂) {x y : R} : ROps.IsFinite x → ROps.IsFinite y →
    ROps.IsFinite (f.eval x y) →
    |toReal (f.eval x y) - f.evalReal (toReal x) (toReal y)| ≤
      ulpBudget₂ f * unitRoundoff R * |f.evalReal (toReal x) (toReal y)| + underflowBound R

end NumLean
