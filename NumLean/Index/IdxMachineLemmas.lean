module

public import NumLean.Index.IdxMachine

/-!
# Lemmas about `IdxOf`, `Idx64` and `Idx32`

`IdxOf.toIdx_injective` (from `UntypedIndex.ofRaw_injective`), `IdxOf.val_injective` and `IdxOf.val_ofVal`
for every raw type; at `Int64` and `Int32` the value bounds `IdxOf.lo_le_int64`, `IdxOf.lt_hi_int64`,
`IdxOf.lo_le_int32`, `IdxOf.lt_hi_int32`, and the value of the index named by `i`,
`((i.toIdx : Idx lo hi) : Int) = i.val.toInt` (`IdxOf.val_toIdx_int64`, `IdxOf.val_toIdx_int32`, simp, `rfl`).
The simp lemmas of the raw arithmetic `i + k`, `i - k` (`IdxOf.hAdd_val`, `hAdd_nat_int64`, ...), and the
values of the typed shifts with their commutation with `toIdx` (`IdxOf.toIdx_addInt64`, `toIdx_subInt64`,
`toIdx_rev64` and the `Int32` ones). The definitions are in `NumLean/Index/IdxMachine.lean`.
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

/-! ### Arithmetic

The raw arithmetic `i + k` and `i - k` of `IdxMachine.lean` unfolds to arithmetic on `i.val`. The left sides are
written with `HAdd.hAdd`, as for `Idx` (`Idx.hAdd_nat`): with `+`, `binop%` would coerce `i` and the statement
would not mention the instance. They are in the simp set of `idx_bounds`. -/

section Arithmetic

variable {α : Type} {lo hi : Int} {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom]

@[simp]
theorem hAdd_val [Add α] (i : IdxOf α lo hi) (k : α) : (HAdd.hAdd i k : α) = i.val + k := rfl

@[simp]
theorem hSub_val [Sub α] (i : IdxOf α lo hi) (k : α) : (HSub.hSub i k : α) = i.val - k := rfl

@[simp]
theorem hAdd_nat_int64 (i : Idx64 lo hi) (k : Nat) : (HAdd.hAdd i k : Int64) = i.val + k.toInt64 := rfl

@[simp]
theorem hSub_nat_int64 (i : Idx64 lo hi) (k : Nat) : (HSub.hSub i k : Int64) = i.val - k.toInt64 := rfl

@[simp]
theorem hAdd_nat_int32 (i : Idx32 lo hi) (k : Nat) : (HAdd.hAdd i k : Int32) = i.val + k.toInt32 := rfl

@[simp]
theorem hSub_nat_int32 (i : Idx32 lo hi) (k : Nat) : (HSub.hSub i k : Int32) = i.val - k.toInt32 := rfl

end Arithmetic

section Shifts

variable {lo hi : Int}

/-! ### Typed shifts at `Idx64`

The value of a shift, and the commutation with `toIdx`: the shift of the machine index names the shift of the
index `toIdx`. -/

@[simp]
theorem val_addInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^63) :
    (i.addInt64 k h).val = i.val + k := rfl

@[simp]
theorem val_subInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^63) :
    (i.subInt64 k h).val = i.val - k := rfl

@[simp]
theorem val_rev64 (i : Idx64 lo hi) (h : -2^63 ≤ lo ∧ hi ≤ 2^63) :
    (i.rev64 h).val = Int64.ofInt (lo + hi - 1) - i.val := rfl

/-- `(i.addInt64 k).toIdx = i.toIdx.addInt k.toInt`. -/
theorem toIdx_addInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^63) :
    (i.addInt64 k h).toIdx = i.toIdx.addInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val + k).toInt = i.val.toInt + k.toInt
  exact toInt_add_int64 _ _ (by omega) (by omega)

/-- `(i.subInt64 k).toIdx = i.toIdx.subInt k.toInt`. -/
theorem toIdx_subInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^63) :
    (i.subInt64 k h).toIdx = i.toIdx.subInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val - k).toInt = i.val.toInt - k.toInt
  exact toInt_sub_int64 _ _ (by omega) (by omega)

/-- `i.rev64.toIdx = i.toIdx.rev`. -/
theorem toIdx_rev64 (i : Idx64 lo hi) (h : -2^63 ≤ lo ∧ hi ≤ 2^63) : (i.rev64 h).toIdx = i.toIdx.rev := by
  apply Idx.ext
  have := i.mem
  show (Int64.ofInt (lo + hi - 1) - i.val).toInt = lo + hi - 1 - i.val.toInt
  exact toInt_ofInt_sub_int64 _ _ (by omega) (by omega)

/-! ### Typed shifts at `Idx32`

The value of a shift, and the commutation with `toIdx`: the shift of the machine index names the shift of the
index `toIdx`. -/

@[simp]
theorem val_addInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^31) :
    (i.addInt32 k h).val = i.val + k := rfl

@[simp]
theorem val_subInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^31) :
    (i.subInt32 k h).val = i.val - k := rfl

@[simp]
theorem val_rev32 (i : Idx32 lo hi) (h : -2^31 ≤ lo ∧ hi ≤ 2^31) :
    (i.rev32 h).val = Int32.ofInt (lo + hi - 1) - i.val := rfl

/-- `(i.addInt32 k).toIdx = i.toIdx.addInt k.toInt`. -/
theorem toIdx_addInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^31) :
    (i.addInt32 k h).toIdx = i.toIdx.addInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val + k).toInt = i.val.toInt + k.toInt
  exact toInt_add_int32 _ _ (by omega) (by omega)

/-- `(i.subInt32 k).toIdx = i.toIdx.subInt k.toInt`. -/
theorem toIdx_subInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^31) :
    (i.subInt32 k h).toIdx = i.toIdx.subInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val - k).toInt = i.val.toInt - k.toInt
  exact toInt_sub_int32 _ _ (by omega) (by omega)

/-- `i.rev32.toIdx = i.toIdx.rev`. -/
theorem toIdx_rev32 (i : Idx32 lo hi) (h : -2^31 ≤ lo ∧ hi ≤ 2^31) : (i.rev32 h).toIdx = i.toIdx.rev := by
  apply Idx.ext
  have := i.mem
  show (Int32.ofInt (lo + hi - 1) - i.val).toInt = lo + hi - 1 - i.val.toInt
  exact toInt_ofInt_sub_int32 _ _ (by omega) (by omega)

end Shifts

end IdxOf

end NumLean
