/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Matrix.Basic
public import Mathlib.Basic.Real.Basic

@[expose] public section

/-!
# The entrywise order on real matrices

Mathlib has no entrywise lattice order on `Matrix` (only the Loewner order, scoped in
`MatrixOrder`), so `Matrix.EntrywiseOrder.instLattice` is scoped: `open scoped
Matrix.EntrywiseOrder`. With it `|A|` is the entrywise absolute value (`Matrix.abs_apply`).
-/

namespace Matrix

namespace EntrywiseOrder

/-- The entrywise lattice order on real matrices (so that `|A|` is the entrywise absolute value).
Mathlib has none on `Matrix` (only the Loewner order, scoped in `MatrixOrder`), so this instance
is scoped: `open scoped Matrix.EntrywiseOrder`. -/
scoped instance instLattice {m n : Type*} : Lattice (Matrix m n ℝ) :=
  inferInstanceAs (Lattice (m → n → ℝ))

end EntrywiseOrder

open scoped EntrywiseOrder in
/-- The entries of `|A|` are the absolute values of the entries of `A`. -/
@[simp]
theorem abs_apply {m n : Type*} (A : Matrix m n ℝ) (i : m) (j : n) : |A| i j = |A i j| := rfl

end Matrix
