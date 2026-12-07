/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
@[expose] public section

/-!
# Absolute value of an integer cast to `ℝ`
-/

namespace Int

/-- An integer strictly between `-N - 1` and `N + 1` has absolute value at most `N`. -/
theorem abs_intCast_le_natCast (k : ℤ) (N : ℕ) (h1 : (k : ℝ) < N + 1) (h2 : -(N : ℝ) - 1 < k) :
    |(k : ℝ)| ≤ N := by
  have h1' : k < N + 1 := by exact_mod_cast h1
  have h2' : -(N : ℤ) - 1 < k := by exact_mod_cast h2
  rw [abs_le]
  constructor
  · have : -(N : ℤ) ≤ k := by omega
    exact_mod_cast this
  · have : k ≤ (N : ℤ) := by omega
    exact_mod_cast this

end Int
