/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.IndexType
public import NumLean.Mathlib.Data.Nat.Block

/-!
# Lemmas of the `IndexType` instances

The theorems about the instances of `Index/IndexType.lean` that its definitions do not need.
-/

@[expose] public section

namespace NumLean

open Function

namespace IndexType

----------------------------------------------------------------------------------------------------
-- Instances ---------------------------------------------------------------------------------------
----------------------------------------------------------------------------------------------------

section Instances

/-- At `Fin n` the flat index is the index itself. Not `@[simp]`: it would rewrite every `toFin` at
`Fin n` in statements that are about the generic `I`. -/
theorem toFin_fin (i : Fin n) : (toFin i : Fin n) = i := rfl

/-- At `Fin n` the index of a flat index is the flat index itself. Not `@[simp]`, as `toFin_fin`. -/
theorem fromFin_fin (i : Fin n) : (fromFin i : Fin n) = i := rfl

theorem fromFin_bool (i : Fin 2) : (fromFin i : Bool) = finTwoEquiv i := by
  revert i; decide

/-- The flat position of `(a, l)` of an index type `A × L` is `toFin a * nL + toFin l`. -/
theorem toFin_pair {A L : Type _} {nA nL : Nat} [IndexType A nA] [IndexType L nL]
    (a : A) (l : L) :
    (toFin (a, l) : Fin (nA * nL)) =
      ⟨(toFin a).1 * nL + (toFin l).1,
        Nat.mul_add_lt_mul_of_lt_of_lt_right (toFin a).2 (toFin l).2⟩ := by
  apply Fin.ext
  simp only [IndexType.toFin_prod, finProdFinEquiv_apply_val]
  have := Nat.mul_comm nL (toFin a).1
  omega

/-- The value of `toFin_pair`. -/
theorem val_toFin_pair {A L : Type _} {nA nL : Nat} [IndexType A nA] [IndexType L nL]
    (a : A) (l : L) : (toFin (a, l) : Fin (nA * nL)).1 = (toFin a).1 * nL + (toFin l).1 :=
  congrArg Fin.val (toFin_pair a l)

end Instances

end IndexType

end NumLean
