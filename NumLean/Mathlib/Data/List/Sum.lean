/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Order.Group.Abs
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Algebra.BigOperators.Group.List.Basic
@[expose] public section

/-!
# The triangle inequality for `List.sum`

The `List` forms of Mathlib's `Finset.abs_sum_le_sum_abs` and `norm_sum_le` (Mathlib has none):

* `List.abs_sum_map_le`: `|(l.map f).sum| ≤ (l.map fun i => |f i|).sum`.
* `List.norm_sum_map_le`: `‖(l.map f).sum‖ ≤ (l.map fun i => ‖f i‖).sum`.
-/

namespace List

/-- The triangle inequality for the sum of a mapped list. -/
theorem abs_sum_map_le {ι G : Type*} [AddCommGroup G] [LinearOrder G] [IsOrderedAddMonoid G]
    (l : List ι) (f : ι → G) : |(l.map f).sum| ≤ (l.map fun i => |f i|).sum := by
  simpa [List.map_map, Function.comp_def] using
    List.le_sum_of_subadditive (abs : G → G) (abs_zero (α := G)).le abs_add_le (l.map f)

/-- The triangle inequality for the sum of a mapped list, in a seminormed group. -/
theorem norm_sum_map_le {ι E : Type*} [SeminormedAddCommGroup E]
    (l : List ι) (f : ι → E) : ‖(l.map f).sum‖ ≤ (l.map fun i => ‖f i‖).sum := by
  simpa [List.map_map, Function.comp_def] using
    List.le_sum_of_subadditive (norm : E → ℝ) norm_zero.le norm_add_le (l.map f)

end List
