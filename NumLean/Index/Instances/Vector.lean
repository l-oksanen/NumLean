module

public import NumLean.Index.Order
public import Init.Data.Vector.Basic

/-!
# Orders on `Vector α n`

The orders on `Vector α n` are the explicit ones on the wrappers of `NumLean/Index/Order.lean`,
as for products (`NumLean/Index/Instances/Prod.lean`):
* elementwise `<ₑ`/`≤ₑ` (`ElementwiseOrder (Vector α n)`: every entry; the `≤ₑ` is a `Preorder`),
* lexicographic `<ˡ`/`≤ˡ` (`LexOrder (Vector α n)`, first entry first),
* colexicographic `<ᶜ`/`≤ᶜ` (`ColexOrder (Vector α n)`, last entry first).
-/

@[expose] public section

namespace Vector

variable {α : Type u} {n : Nat}

/-- Elementwise strict order on vectors. -/
instance [LT α] : LT (NumLean.ElementwiseOrder (Vector α n)) where
  lt x y := ∀ i : Fin n, x.val[i] < y.val[i]

/-- Elementwise non-strict order on vectors. -/
instance [LE α] : LE (NumLean.ElementwiseOrder (Vector α n)) where
  le x y := ∀ i : Fin n, x.val[i] ≤ y.val[i]

/-- The elementwise `≤` on vectors is a preorder. Its `<` (`x ≤ y ∧ ¬ y ≤ x`) is not the strict
elementwise `<` of the instance above, which requires every entry to be strictly smaller; `<ₑ` keeps
resolving to that instance. -/
instance [Preorder α] : Preorder (NumLean.ElementwiseOrder (Vector α n)) where
  le x y := ∀ i : Fin n, x.val[i] ≤ y.val[i]
  lt x y := (∀ i : Fin n, x.val[i] ≤ y.val[i]) ∧ ¬ ∀ i : Fin n, y.val[i] ≤ x.val[i]
  le_refl _ _ := le_rfl
  le_trans _ _ _ hxy hyz i := le_trans (hxy i) (hyz i)
  lt_iff_le_not_ge _ _ := Iff.rfl

/-- Lexicographic strict order on vectors. -/
instance [LT α] : LT (NumLean.LexOrder (Vector α n)) where
  lt x y := ∃ i : Fin n, x.val[i] < y.val[i] ∧
    ∀ j : Fin n, j.1 < i.1 → x.val[j] = y.val[j]

/-- Lexicographic non-strict order on vectors. -/
instance [LT α] : LE (NumLean.LexOrder (Vector α n)) where
  le x y := x.val = y.val ∨ x.val <ˡ y.val

/-- Colexicographic strict order on vectors. -/
instance [LT α] : LT (NumLean.ColexOrder (Vector α n)) where
  lt x y := ∃ i : Fin n, x.val[i] < y.val[i] ∧
    ∀ j : Fin n, i.1 < j.1 → x.val[j] = y.val[j]

/-- Colexicographic non-strict order on vectors. -/
instance [LT α] : LE (NumLean.ColexOrder (Vector α n)) where
  le x y := x.val = y.val ∨ x.val <ᶜ y.val

end Vector
