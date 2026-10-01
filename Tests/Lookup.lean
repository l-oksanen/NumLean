module

public import NumLean.Data.Tensor.Lookup
import Mathlib.Tactic

@[expose] public section

open NumLean NumLean.Tensor

namespace NumLean.Tests.Lookup

def validTable : USizeArray := USizeArray.mk #[4, 0, 3]

theorem three_fits_usize_array : USizeArray.FitsByteCapacity 3 := by
  unfold USizeArray.FitsByteCapacity
  rcases System.Platform.numBits_eq with h | h <;> simp [USize.size, h]

example : LookupMap.Valid 3 5 validTable := by
  constructor
  · rfl
  · intro i
    fin_cases i <;> simp [validTable, USizeArray.get!]

example : LookupMap.mk? 2 3 (USizeArray.mk #[0]) = none := by
  apply LookupMap.mk?_eq_none
  intro h
  have hsize : (1 : Nat) = 2 := by
    simpa [LookupMap.Valid, USizeArray.size] using h.1
  omega

example : LookupMap.mk? 2 2 (USizeArray.mk #[0, 2]) = none := by
  apply LookupMap.mk?_eq_none
  simp [LookupMap.Valid, USizeArray.get!]

example : (LookupMap.identity 3 three_fits_usize_array).get 2 = 2 := by simp
example : (LookupMap.identity 3 three_fits_usize_array).table.size = 3 := by simp

def checkedMapPasses : Bool :=
  (LookupMap.mk? 3 5 validTable).isSome &&
    !(LookupMap.mk? 2 3 (USizeArray.mk #[0])).isSome &&
    !(LookupMap.mk? 2 2 (USizeArray.mk #[0, 2])).isSome &&
    ((LookupMap.identity 3 three_fits_usize_array).get 2).1 == 2

def run : IO Unit := do
  unless checkedMapPasses do
    throw <| IO.userError "packed LookupMap test failed"

end NumLean.Tests.Lookup
