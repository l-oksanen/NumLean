module

public import NumLean.Tensor.LookupLemmas
import Mathlib.Tactic

@[expose] public section

open NumLean.Tensor.Lemmas

open NumLean NumLean.Tensor

namespace NumLean.Tests.Lookup

def validTable : Buffer UInt64 := Buffer.ofArray #[4, 0, 3]

theorem three_lt_two_pow_64 : 3 < 2 ^ 64 := by norm_num

example : LookupMap.Valid 3 5 validTable := by
  refine ⟨by simp [validTable], fun i => ?_⟩
  fin_cases i <;> simp [validTable]

example : LookupMap.mk? 2 3 (Buffer.ofArray #[0]) = none := by
  apply LookupMap.mk?_eq_none
  intro h
  have hsize : (1 : Nat) = 2 := by
    simpa using h.size_eq
  omega

example : LookupMap.mk? 2 2 (Buffer.ofArray #[0, 2]) = none := by
  apply LookupMap.mk?_eq_none
  rw [LookupMap.valid_iff]
  simp

example : (LookupMap.identity 3 three_lt_two_pow_64).get 2 = 2 := by simp
example : (LookupMap.identity 3 three_lt_two_pow_64).table.size = 3 := by simp

/-- A non-identity map: `get_ofFn` by `simp`. -/
example : (LookupMap.ofFn 4 3 (fun i => ⟨(2 * i.1) % 3, by omega⟩) (by norm_num)).get 2 = ⟨1, by omega⟩ := by
  simp

example (f : Fin 4 → Fin 3) (i : Fin 4) : (LookupMap.ofFn 4 3 f (by norm_num)).get i = f i := by simp

def checkedMapPasses : Bool :=
  (LookupMap.mk? 3 5 validTable).isSome &&
    !(LookupMap.mk? 2 3 (Buffer.ofArray #[0])).isSome &&
    !(LookupMap.mk? 2 2 (Buffer.ofArray #[0, 2])).isSome &&
    ((LookupMap.identity 3 three_lt_two_pow_64).get 2).1 == 2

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
