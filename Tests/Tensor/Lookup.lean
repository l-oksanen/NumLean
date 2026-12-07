/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.LookupLemmas
import Mathlib.Tactic

@[expose] public section

open NumLean.Tensor.Lemmas

open NumLean NumLean.Tensor

namespace NumLean.Tests.Lookup

/-- A table of 32-bit words (`IndexArray.ofArray` chooses the storage from the largest entry). -/
def validTable : IndexArray 3 := IndexArray.ofArray #[4, 0, 3]

/-- The same entries as a table of 64-bit words (`IndexArray.ofBuffer`, no copy). -/
def validTable64 : IndexArray 3 := IndexArray.ofBuffer (Buffer.ofArray #[4, 0, 3] : Buffer UInt64) (by simp)

/-- A table with an entry that is not below `3`. -/
def outOfRangeTable : IndexArray 2 := IndexArray.ofArray #[0, 3]

@[simp] theorem validTable_get (i : Nat) (hi : i < 3) : validTable[i] = #[4, 0, 3][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[4, 0, 3] ⟨i, hi⟩

@[simp] theorem validTable_get_fin (i : Fin 3) : validTable[i] = #[4, 0, 3][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[4, 0, 3] i

@[simp] theorem validTable64_get_fin (i : Fin 3) : validTable64[i] = #[4, 0, 3][i.1]'i.2 := by
  fin_cases i <;> simp [validTable64]

@[simp] theorem outOfRangeTable_get (i : Nat) (hi : i < 2) :
    outOfRangeTable[i] = #[0, 3][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 3] ⟨i, hi⟩

@[simp] theorem outOfRangeTable_get_fin (i : Fin 2) :
    outOfRangeTable[i] = #[0, 3][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[0, 3] i

theorem validTable_bounded : validTable.Bounded 5 := fun i => by
  fin_cases i <;> simp

theorem validTable64_bounded : validTable64.Bounded 5 := fun i => by
  fin_cases i <;> simp

example : LookupMap.mk? 5 validTable = some ⟨validTable, validTable_bounded⟩ :=
  LookupMap.mk?_eq_some _ _

example : LookupMap.mk? 5 validTable64 = some ⟨validTable64, validTable64_bounded⟩ :=
  LookupMap.mk?_eq_some _ _

/-- A table of 32-bit words is a lookup map into any `n` above its entries, and not into `4`, where the
entry `4` is out of range. -/
example : LookupMap.mk? 4 validTable = none := by
  apply LookupMap.mk?_eq_none
  intro h
  have := h 0
  simp at this

example : LookupMap.mk? 3 outOfRangeTable = none := by
  apply LookupMap.mk?_eq_none
  intro h
  have := h 1
  simp at this

example : (⟨validTable, validTable_bounded⟩ : LookupMap 3 5).get 0 = ⟨4, by omega⟩ := by simp [Fin.ext_iff]
example : (⟨validTable64, validTable64_bounded⟩ : LookupMap 3 5).get 2 = ⟨3, by omega⟩ := by simp [Fin.ext_iff]

example : (LookupMap.identity 3).get 2 = 2 := by simp

/-- A non-identity map: `get_ofFn` by `simp`. -/
example : (LookupMap.ofFn (m := 4) (n := 3) (fun i => ⟨(2 * i.1) % 3, by omega⟩)).get 2 = ⟨1, by omega⟩ := by
  simp

example (f : Fin 4 → Fin 3) (i : Fin 4) : (LookupMap.ofFn f).get i = f i := by simp

example (outer : LookupMap 4 3) (inner : LookupMap 2 4) (i : Fin 2) :
    (outer.comp inner).get i = outer.get (inner.get i) := by simp [LookupMap.get_comp]

/-- The composition of `ofFn` maps, by `simp`. -/
example : ((LookupMap.ofFn (m := 3) (n := 3) fun i => ⟨(i.1 + 1) % 3, by omega⟩).comp
    (LookupMap.ofFn (m := 3) (n := 3) fun i => ⟨(i.1 + 1) % 3, by omega⟩)).get 0 = 2 := by
  simp [LookupMap.get_comp]

def checkedMapPasses : Bool :=
  (LookupMap.mk? 5 validTable).isSome &&
    (LookupMap.mk? 5 validTable64).isSome &&
    !(LookupMap.mk? 4 validTable).isSome &&
    !(LookupMap.mk? 3 outOfRangeTable).isSome &&
    ((LookupMap.identity 3).get 2).1 == 2 &&
    (match LookupMap.mk? 5 validTable64 with
      | some map => (map.get 0).1 == 4 && (map.get 2).1 == 3
      | none => false) &&
    (let swap := LookupMap.ofFn (m := 3) (n := 3) fun i => ⟨(i.1 + 1) % 3, by omega⟩
     ((swap.comp swap).get 0).1 == 2 && ((swap.comp swap).get 2).1 == 1)

/-! ### Offsets -/

/-- Three segments of five values: `[0, 2) [2, 2) [2, 5)`. -/
def goodOffsets : IndexArray (2 + 1) := IndexArray.ofArray #[0, 2, 5]

/-- A decreasing table. -/
def decreasingOffsets : IndexArray (3 + 1) := IndexArray.ofArray #[0, 3, 2, 5]

/-- A valid table whose last entry is not `nValues = 5`. -/
def shortOffsets : IndexArray (2 + 1) := IndexArray.ofArray #[0, 2, 4]

/-- The entries of the three tables, read at a `Nat` index (`IndexArray.Lemmas.getElem_ofArray`). -/
@[simp] theorem goodOffsets_get (i : Nat) (hi : i < 3) : goodOffsets[i] = #[0, 2, 5][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 2, 5] ⟨i, hi⟩

@[simp] theorem goodOffsets_get_fin (i : Fin 3) : goodOffsets[i] = #[0, 2, 5][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[0, 2, 5] i

@[simp] theorem decreasingOffsets_get (i : Nat) (hi : i < 4) :
    decreasingOffsets[i] = #[0, 3, 2, 5][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 3, 2, 5] ⟨i, hi⟩

@[simp] theorem shortOffsets_get (i : Nat) (hi : i < 3) : shortOffsets[i] = #[0, 2, 4][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 2, 4] ⟨i, hi⟩

theorem goodOffsets_valid : goodOffsets.OffsetsValid 5 where
  size_pos := by omega
  getElem_zero := by simp
  getElem_le_getElem_succ i hi := by
    have : i = 0 ∨ i = 1 := by omega
    rcases this with rfl | rfl <;> simp
  getElem_le i := by
    fin_cases i <;> simp

theorem goodOffsets_last : goodOffsets[2] = 5 := by simp

example : Offsets.mk? 5 goodOffsets = some ⟨goodOffsets, goodOffsets_valid, goodOffsets_last⟩ :=
  Offsets.mk?_eq_some _ _ _

example : Offsets.mk? 5 decreasingOffsets = none := by
  apply Offsets.mk?_eq_none
  rintro ⟨h, -⟩
  have := h.getElem_le_getElem_succ 1 (by omega)
  simp at this

example : Offsets.mk? 5 shortOffsets = none := by
  apply Offsets.mk?_eq_none
  rintro ⟨-, h⟩
  simp at h

/-- `start` and `finish` of the accepted offsets, by `simp`. -/
example : (⟨goodOffsets, goodOffsets_valid, goodOffsets_last⟩ : Offsets 2 5).start 1 = 2 := by
  simp

example : (⟨goodOffsets, goodOffsets_valid, goodOffsets_last⟩ : Offsets 2 5).finish 1 = 5 := by
  simp

example : (⟨goodOffsets, goodOffsets_valid, goodOffsets_last⟩ : Offsets 2 5).start 0 = 0 := by
  simp

example (o : Offsets 2 5) (i : Fin 2) : o.start i ≤ o.finish i ∧ o.finish i ≤ 5 :=
  ⟨Offsets.start_le_finish o i, Offsets.finish_le o i⟩

def checkedOffsetsPass : Bool :=
  (Offsets.mk? 5 goodOffsets).isSome &&
    !(Offsets.mk? 5 decreasingOffsets).isSome &&
    !(Offsets.mk? 5 shortOffsets).isSome &&
    match Offsets.mk? 5 goodOffsets with
    | some o => o.start 1 == 2 && o.finish 1 == 5
    | none => false

def run : IO Unit := do
  unless checkedMapPasses do
    throw <| IO.userError "packed LookupMap test failed"
  unless checkedOffsetsPass do
    throw <| IO.userError "checked Offsets test failed"

end NumLean.Tests.Lookup
