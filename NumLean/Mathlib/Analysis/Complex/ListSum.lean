/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Analysis.Complex.Basic

@[expose] public section

/-!
# Real and imaginary parts of a list sum

Mathlib has `Complex.re_sum`/`Complex.im_sum` for `Finset` sums but none for `List.sum`.
-/

namespace Complex

theorem re_list_sum {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).sum.re = (l.map fun a => (f a).re).sum := by
  simpa [List.map_map, Function.comp_def] using map_list_sum Complex.reAddGroupHom (l.map f)

theorem im_list_sum {α : Type*} (l : List α) (f : α → ℂ) :
    (l.map f).sum.im = (l.map fun a => (f a).im).sum := by
  simpa [List.map_map, Function.comp_def] using map_list_sum Complex.imAddGroupHom (l.map f)

end Complex
