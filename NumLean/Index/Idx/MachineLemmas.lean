/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Idx.Machine

/-!
# Lemmas about `IdxOf`, `Idx64` and `Idx32`

`IdxOf.Lemmas.toIdx_injective` (from `UntypedIndex.ofRaw_injective`), `IdxOf.Lemmas.val_injective` and `IdxOf.Lemmas.val_ofVal`
for every raw type; at `Int64` and `Int32` the value bounds `IdxOf.Lemmas.lo_le_int64`, `IdxOf.Lemmas.lt_hi_int64`,
`IdxOf.Lemmas.lo_le_int32`, `IdxOf.Lemmas.lt_hi_int32`, and the value of the index named by `i`,
`((i.toIdx : Idx lo hi) : Int) = i.val.toInt` (`IdxOf.Lemmas.val_toIdx_int64`, `IdxOf.Lemmas.val_toIdx_int32`, simp, `rfl`).
The simp lemmas of the raw arithmetic `i + k`, `i - k` (`IdxOf.Lemmas.hAdd_val`, `hAdd_nat_int64`, ...), and the
values of the typed shifts with their commutation with `toIdx` (`IdxOf.Lemmas.toIdx_addInt64`, `toIdx_subInt64`,
`toIdx_rev64` and the `Int32` ones). The definitions are in `NumLean/Index/Idx/Machine.lean`.
-/

@[expose] public section

namespace NumLean

namespace IdxOf

section Generic

variable {α : Type} {lo hi : Int} {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom]

theorem Lemmas.val_injective : Function.Injective (IdxOf.val : IdxOf α lo hi → α) :=
  fun _ _ h => IdxOf.ext h

open NumLean.IdxOf.Lemmas

/-- Distinct raw values name distinct indices of `Idx lo hi`. -/
theorem Lemmas.toIdx_injective : Function.Injective (IdxOf.toIdx : IdxOf α lo hi → Idx lo hi) :=
  fun i j h => IdxOf.ext (UntypedIndex.ofRaw_injective i.mem j.mem h)

@[simp]
theorem Lemmas.toIdx_inj {i j : IdxOf α lo hi} : i.toIdx = j.toIdx ↔ i = j :=
  toIdx_injective.eq_iff

@[simp]
theorem Lemmas.val_ofVal (k : α) (h : dom k) : (IdxOf.ofVal k h : IdxOf α lo hi).val = k := rfl

end Generic

variable {lo hi : Int}

/-! ### `Idx64` -/

/-- The value of an `Idx64 lo hi` is at least `lo`. -/
theorem Lemmas.lo_le_int64 (i : Idx64 lo hi) : lo ≤ i.val.toInt := i.mem.1

/-- The value of an `Idx64 lo hi` is below `hi`. -/
theorem Lemmas.lt_hi_int64 (i : Idx64 lo hi) : i.val.toInt < hi := i.mem.2

/-- The index of `Idx lo hi` named by an `Idx64 lo hi` has its value. -/
@[simp]
theorem Lemmas.val_toIdx_int64 (i : Idx64 lo hi) : ((i.toIdx : Idx lo hi) : Int) = i.val.toInt := rfl

/-! ### `Idx32` -/

/-- The value of an `Idx32 lo hi` is at least `lo`. -/
theorem Lemmas.lo_le_int32 (i : Idx32 lo hi) : lo ≤ i.val.toInt := i.mem.1

/-- The value of an `Idx32 lo hi` is below `hi`. -/
theorem Lemmas.lt_hi_int32 (i : Idx32 lo hi) : i.val.toInt < hi := i.mem.2

/-- The index of `Idx lo hi` named by an `Idx32 lo hi` has its value. -/
@[simp]
theorem Lemmas.val_toIdx_int32 (i : Idx32 lo hi) : ((i.toIdx : Idx lo hi) : Int) = i.val.toInt := rfl

/-! ### Arithmetic

The raw arithmetic `i + k` and `i - k` of `Idx/Machine.lean` unfolds to arithmetic on `i.val`. The left sides are
written with `HAdd.hAdd`, as for `Idx` (`Idx.Lemmas.hAdd_nat`): with `+`, `binop%` would coerce `i` and the statement
would not mention the instance. They are in the simp set of `idx_bounds`. -/

section Arithmetic

variable {α : Type} {lo hi : Int} {dom : α → Prop} [UntypedIndex (Idx lo hi) α dom]

@[simp]
theorem Lemmas.hAdd_val [Add α] (i : IdxOf α lo hi) (k : α) : (HAdd.hAdd i k : α) = i.val + k := rfl

@[simp]
theorem Lemmas.hSub_val [Sub α] (i : IdxOf α lo hi) (k : α) : (HSub.hSub i k : α) = i.val - k := rfl

@[simp]
theorem Lemmas.hAdd_nat_int64 (i : Idx64 lo hi) (k : Nat) : (HAdd.hAdd i k : Int64) = i.val + k.toInt64 := rfl

@[simp]
theorem Lemmas.hSub_nat_int64 (i : Idx64 lo hi) (k : Nat) : (HSub.hSub i k : Int64) = i.val - k.toInt64 := rfl

@[simp]
theorem Lemmas.hAdd_nat_int32 (i : Idx32 lo hi) (k : Nat) : (HAdd.hAdd i k : Int32) = i.val + k.toInt32 := rfl

@[simp]
theorem Lemmas.hSub_nat_int32 (i : Idx32 lo hi) (k : Nat) : (HSub.hSub i k : Int32) = i.val - k.toInt32 := rfl

end Arithmetic

section Shifts

variable {lo hi : Int}

/-! ### Typed shifts at `Idx64`

The value of a shift, and the commutation with `toIdx`: the shift of the machine index names the shift of the
index `toIdx`. -/

@[simp]
theorem Lemmas.val_addInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^63) :
    (i.addInt64 k h).val = i.val + k := rfl

@[simp]
theorem Lemmas.val_subInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^63) :
    (i.subInt64 k h).val = i.val - k := rfl

@[simp]
theorem Lemmas.val_rev64 (i : Idx64 lo hi) (h : -2^63 ≤ lo ∧ hi ≤ 2^63) :
    (i.rev64 h).val = Int64.ofInt (lo + hi - 1) - i.val := rfl

/-- `(i.addInt64 k).toIdx = i.toIdx.addInt k.toInt`. -/
theorem Lemmas.toIdx_addInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^63) :
    (i.addInt64 k h).toIdx = i.toIdx.addInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val + k).toInt = i.val.toInt + k.toInt
  exact toInt_add_int64 _ _ (by omega) (by omega)

/-- `(i.subInt64 k).toIdx = i.toIdx.subInt k.toInt`. -/
theorem Lemmas.toIdx_subInt64 (i : Idx64 lo hi) (k : Int64) (h : -2^63 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^63) :
    (i.subInt64 k h).toIdx = i.toIdx.subInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val - k).toInt = i.val.toInt - k.toInt
  exact toInt_sub_int64 _ _ (by omega) (by omega)

/-- `i.rev64.toIdx = i.toIdx.rev`. -/
theorem Lemmas.toIdx_rev64 (i : Idx64 lo hi) (h : -2^63 ≤ lo ∧ hi ≤ 2^63) : (i.rev64 h).toIdx = i.toIdx.rev := by
  apply Idx.ext
  have := i.mem
  show (Int64.ofInt (lo + hi - 1) - i.val).toInt = lo + hi - 1 - i.val.toInt
  exact toInt_ofInt_sub_int64 _ _ (by omega) (by omega)

/-! ### Typed shifts at `Idx32`

The value of a shift, and the commutation with `toIdx`: the shift of the machine index names the shift of the
index `toIdx`. -/

@[simp]
theorem Lemmas.val_addInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^31) :
    (i.addInt32 k h).val = i.val + k := rfl

@[simp]
theorem Lemmas.val_subInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^31) :
    (i.subInt32 k h).val = i.val - k := rfl

@[simp]
theorem Lemmas.val_rev32 (i : Idx32 lo hi) (h : -2^31 ≤ lo ∧ hi ≤ 2^31) :
    (i.rev32 h).val = Int32.ofInt (lo + hi - 1) - i.val := rfl

/-- `(i.addInt32 k).toIdx = i.toIdx.addInt k.toInt`. -/
theorem Lemmas.toIdx_addInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo + k.toInt ∧ hi + k.toInt ≤ 2^31) :
    (i.addInt32 k h).toIdx = i.toIdx.addInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val + k).toInt = i.val.toInt + k.toInt
  exact toInt_add_int32 _ _ (by omega) (by omega)

/-- `(i.subInt32 k).toIdx = i.toIdx.subInt k.toInt`. -/
theorem Lemmas.toIdx_subInt32 (i : Idx32 lo hi) (k : Int32) (h : -2^31 ≤ lo - k.toInt ∧ hi - k.toInt ≤ 2^31) :
    (i.subInt32 k h).toIdx = i.toIdx.subInt k.toInt := by
  apply Idx.ext
  have := i.mem
  show (i.val - k).toInt = i.val.toInt - k.toInt
  exact toInt_sub_int32 _ _ (by omega) (by omega)

/-- `i.rev32.toIdx = i.toIdx.rev`. -/
theorem Lemmas.toIdx_rev32 (i : Idx32 lo hi) (h : -2^31 ≤ lo ∧ hi ≤ 2^31) : (i.rev32 h).toIdx = i.toIdx.rev := by
  apply Idx.ext
  have := i.mem
  show (Int32.ofInt (lo + hi - 1) - i.val).toInt = lo + hi - 1 - i.val.toInt
  exact toInt_ofInt_sub_int32 _ _ (by omega) (by omega)

end Shifts

end IdxOf

end NumLean
