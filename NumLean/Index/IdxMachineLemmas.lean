module

public import NumLean.Index.IdxMachine

/-!
# Lemmas about `IdxOf`, `Idx64` and `Idx32`

`IdxOf.toIdx_injective` (from `UntypedIndex.ofRaw_injective`), `IdxOf.val_injective` and `IdxOf.val_ofVal`
for every raw type; at `Int64` and `Int32` the value bounds `IdxOf.lo_le_int64`, `IdxOf.lt_hi_int64`,
`IdxOf.lo_le_int32`, `IdxOf.lt_hi_int32`, and the value of the index named by `i`,
`((i.toIdx : Idx lo hi) : Int) = i.val.toInt` (`IdxOf.val_toIdx_int64`, `IdxOf.val_toIdx_int32`, simp, `rfl`).
The definitions are in `NumLean/Index/IdxMachine.lean`.
-/

@[expose] public section

namespace NumLean

namespace IdxOf

section Generic

variable {α : Type} {lo hi : Int} {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom]

theorem val_injective : Function.Injective (IdxOf.val : IdxOf α lo hi → α) :=
  fun _ _ h => IdxOf.ext h

/-- Distinct raw values name distinct indices of `Idx lo hi`. -/
theorem toIdx_injective : Function.Injective (IdxOf.toIdx : IdxOf α lo hi → Idx lo hi) :=
  fun i j h => IdxOf.ext (UntypedIndex.ofRaw_injective i.mem j.mem h)

@[simp]
theorem toIdx_inj {i j : IdxOf α lo hi} : i.toIdx = j.toIdx ↔ i = j :=
  toIdx_injective.eq_iff

@[simp]
theorem val_ofVal (k : α) (h : dom k) : (IdxOf.ofVal k h : IdxOf α lo hi).val = k := rfl

end Generic

variable {lo hi : Int}

/-! ### `Idx64` -/

/-- The value of an `Idx64 lo hi` is at least `lo`. -/
theorem lo_le_int64 (i : Idx64 lo hi) : lo ≤ i.val.toInt := i.mem.1

/-- The value of an `Idx64 lo hi` is below `hi`. -/
theorem lt_hi_int64 (i : Idx64 lo hi) : i.val.toInt < hi := i.mem.2

/-- The index of `Idx lo hi` named by an `Idx64 lo hi` has its value. -/
@[simp]
theorem val_toIdx_int64 (i : Idx64 lo hi) : ((i.toIdx : Idx lo hi) : Int) = i.val.toInt := rfl

/-! ### `Idx32` -/

/-- The value of an `Idx32 lo hi` is at least `lo`. -/
theorem lo_le_int32 (i : Idx32 lo hi) : lo ≤ i.val.toInt := i.mem.1

/-- The value of an `Idx32 lo hi` is below `hi`. -/
theorem lt_hi_int32 (i : Idx32 lo hi) : i.val.toInt < hi := i.mem.2

/-- The index of `Idx lo hi` named by an `Idx32 lo hi` has its value. -/
@[simp]
theorem val_toIdx_int32 (i : Idx32 lo hi) : ((i.toIdx : Idx lo hi) : Int) = i.val.toInt := rfl

end IdxOf

end NumLean
