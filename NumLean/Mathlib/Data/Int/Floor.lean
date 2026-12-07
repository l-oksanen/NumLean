/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Rat.Floor
@[expose] public section

/-!
# Floors of shifted integers

* `Int.floor_intCast_add_half`: `⌊n + 1/2⌋ = n`.
-/

namespace Int

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

theorem floor_intCast_add_half (n : ℤ) : ⌊(n : α) + 1 / 2⌋ = n := by
  rw [Int.floor_eq_iff]; constructor <;> norm_num

end Int
