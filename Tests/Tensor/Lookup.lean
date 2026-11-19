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

def run : IO Unit := do
  unless checkedMapPasses do
    throw <| IO.userError "packed LookupMap test failed"

end NumLean.Tests.Lookup
