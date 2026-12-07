/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding

/-!
# Inequalities with the float rounding constants

Since Mathlib v4.36 the operations of `ℝ` are not irreducible, so elaborating or linting an
inequality such as `(k : ℝ) * unitRoundoff Float < 1` unfolds `<` and, if `unitRoundoff` could
unfold too, evaluates the constant through the float model until the recursion depth runs out.
`unitRoundoff` and `underflowBound` are irreducible to prevent this; these statements check that
they elaborate and pass the linters.
-/

namespace NumLean.Tests.ConstantsIrreducible

theorem gammaValid_float (k : ℕ) (h : (k : ℝ) * unitRoundoff Float < 1) :
    Rounding.GammaValid (unitRoundoff Float) k := h

theorem underflowBound_float (h : (3 : ℝ) * underflowBound Float < 1) :
    (3 : ℝ) * underflowBound Float < 1 := h

theorem unitRoundoff_float32 (h : (3 : ℝ) * unitRoundoff Float32 < 1) :
    (3 : ℝ) * unitRoundoff Float32 < 1 := h

end NumLean.Tests.ConstantsIrreducible
