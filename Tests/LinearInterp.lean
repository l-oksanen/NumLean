module

public import NumLean.Mathlib.Rounding.LinearInterp

@[expose] public section

/-!
# Tests of the real piecewise-linear interpolant

The interpolant at a node, the cell index of a node and inside a cell, and the cell-flip
Lipschitz bound at `n = 3`.
-/

namespace NumLean.Tests.LinearInterp

open NumLean Rounding

example (f : Fin 4 → ℝ) : realLinearInterp f 2 = f 2 := by
  simpa using realLinearInterp_natCast f 2

example : nextNode (3 : Fin 4) = 3 := rfl

example : nextNode (1 : Fin 4) = 2 := rfl

example : ((realCellIndex (5 / 2) 3 : ℕ) : ℤ) = 2 := by
  rw [realCellIndex_eq_floor (by norm_num) (by norm_num)]
  norm_num [Int.floor_eq_iff]

/-- The cell-flip bound at `n = 3`: nodes whose consecutive values differ by at most `L` give an
`L`-Lipschitz interpolant on `[0, 3]`, also across the node `1`. -/
example (f : Fin 4 → ℝ) (L : ℝ) (hL : ∀ j : Fin 3, |f j.succ - f j.castSucc| ≤ L) :
    |realLinearInterp f (11 / 10) - realLinearInterp f (9 / 10)| ≤ L * (1 / 5) := by
  have := abs_realLinearInterp_sub_le f hL (s := 11 / 10) (σ := 9 / 10)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  norm_num at this ⊢
  exact this

end NumLean.Tests.LinearInterp
