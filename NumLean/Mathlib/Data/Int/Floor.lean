module

public import Mathlib.Data.Rat.Floor
@[expose] public section

/-!
# Floors of integer quotients and shifted integers

* `Int.floor_intCast_div_natCast`: `⌊z / d⌋ = z / d` (Euclidean division) in any floor ring; Mathlib
  has it for `ℚ` only (`Rat.floor_intCast_div_natCast`).
* `Int.floor_intCast_add_half`: `⌊n + 1/2⌋ = n`.
-/

namespace Int

variable {α : Type*} [Field α] [LinearOrder α] [IsStrictOrderedRing α] [FloorRing α]

/-- `⌊z / d⌋ = z / d` (Euclidean division) for any floor ring. -/
theorem floor_intCast_div_natCast (z : ℤ) (d : ℕ) : ⌊(z : α) / d⌋ = z / (d : ℤ) := by
  rw [← Rat.floor_intCast_div_natCast, ← Rat.floor_cast (α := α)]
  push_cast; rfl

theorem floor_intCast_add_half (n : ℤ) : ⌊(n : α) + 1 / 2⌋ = n := by
  rw [Int.floor_eq_iff]; constructor <;> norm_num

end Int
