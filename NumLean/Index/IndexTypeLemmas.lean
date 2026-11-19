module

public import NumLean.Index.IndexType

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

end Instances

end IndexType

end NumLean
