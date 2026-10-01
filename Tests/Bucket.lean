module

public import NumLean.Data.Tensor.Bucket
import Mathlib.Tactic

@[expose] public section

open NumLean NumLean.Tensor

namespace NumLean.Tests.Bucket

def keys : USizeArray := USizeArray.mk #[1, 0, 1, 2, 1]
def permutation : USizeArray := USizeArray.mk #[1, 0, 2, 4, 3]
def inverse : USizeArray := USizeArray.mk #[1, 0, 2, 4, 3]
def offsets : USizeArray := USizeArray.mk #[0, 1, 4, 5]

/-- Three buckets with repeated key one, whose source order is `0, 2, 4`. -/
theorem validCertificate : Bucketed.Certificate 3 5 keys permutation inverse offsets := by
  refine ⟨rfl, rfl, rfl, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [keys, USizeArray.get!]
  · intro i
    fin_cases i <;> simp [permutation, USizeArray.get!]
  · intro i
    fin_cases i <;> simp [inverse, USizeArray.get!]
  · intro i
    fin_cases i <;> simp [permutation, inverse, USizeArray.get!]
  · intro i
    fin_cases i <;> simp [permutation, inverse, USizeArray.get!]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [keys, permutation, USizeArray.get!] at hij ⊢
  · intro i j hij hkey
    fin_cases i <;> fin_cases j <;>
      simp [keys, permutation, USizeArray.get!] at hij hkey ⊢
  · simp [offsets, USizeArray.get!]
  · simp [offsets, USizeArray.get!]
  · intro i
    fin_cases i <;> simp [offsets, USizeArray.get!]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [offsets, USizeArray.get!] at hij ⊢
  · intro bucket position
    fin_cases bucket <;> fin_cases position <;>
      simp [keys, permutation, offsets, USizeArray.get!]

def valid : Bucketed 3 5 where
  keys := keys
  permutation := permutation
  inverse := inverse
  offsets := offsets
  certificate := validCertificate

example : (Bucketed.mk? 3 5 keys permutation inverse offsets).isSome := by
  simp [Bucketed.mk?, validCertificate]

example : (valid.sourceMap.get (3 : Fin 5)).1 = 4 := by
  simp [valid, Bucketed.sourceMap, permutation, LookupMap.get, USizeArray.get!]

example : (valid.inverse.get! (valid.permutation.get! (3 : Fin 5).1).toNat).toNat = 3 := by
  exact valid.inverse_permutation 3

example : (valid.permutation.get! (1 : Fin 5).1).toNat <
    (valid.permutation.get! (3 : Fin 5).1).toNat := by
  apply valid.stability 1 3
  · decide
  · simp [valid, keys, permutation, USizeArray.get!]

example : ((valid.offsets.get! (1 : Fin 3).1).toNat ≤ (2 : Fin 5).1 ∧
    (2 : Fin 5).1 < (valid.offsets.get! ((1 : Fin 3).1 + 1)).toNat) ↔
    (valid.keys.get! (valid.permutation.get! (2 : Fin 5).1).toNat).toNat = 1 := by
  exact valid.offset_span_iff 1 2

def malformedOffsets : USizeArray := USizeArray.mk #[0, 1, 4]

example : Bucketed.mk? 3 5 keys permutation inverse malformedOffsets = none := by
  apply Bucketed.mk?_eq_none
  intro h
  have hsize := Bucketed.Certificate.offsets_size h
  simp [malformedOffsets, USizeArray.size] at hsize

def checkedBucketPasses : Bool :=
  (Bucketed.mk? 3 5 keys permutation inverse offsets).isSome &&
    !(Bucketed.mk? 3 5 keys permutation inverse malformedOffsets).isSome

def run : IO Unit := do
  unless checkedBucketPasses do
    throw <| IO.userError "packed Bucketed validator test failed"

end NumLean.Tests.Bucket
