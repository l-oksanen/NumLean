module

public import NumLean.Data.Tensor.Bucket
public import NumLean.Interfaces.HasFlatRepr.Prod
import Mathlib.Tactic

@[expose] public section

open NumLean NumLean.Tensor

namespace NumLean.Tests.Bucket

instance : HasDefaultFlatRepr Nat (Array Nat) where

def keys : Buffer UInt64 := Buffer.ofArray #[1, 0, 1, 2, 1]
def permutation : Buffer UInt64 := Buffer.ofArray #[1, 0, 2, 4, 3]
def inverse : Buffer UInt64 := Buffer.ofArray #[1, 0, 2, 4, 3]
def offsets : Buffer UInt64 := Buffer.ofArray #[0, 1, 4, 5]

/-- Three buckets with repeated key one, whose source order is `0, 2, 4`. -/
theorem validCertificate : Bucketed.Certificate 3 5 keys permutation inverse offsets := by
  refine ⟨by simp [keys], by simp [permutation], by simp [inverse], ?_, ?_, ?_, ?_, ?_, ?_, ?_,
    by simp [offsets], ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> simp [keys]
  · intro i
    fin_cases i <;> simp [permutation]
  · intro i
    fin_cases i <;> simp [inverse]
  · intro i
    fin_cases i <;> simp [permutation, inverse]
  · intro i
    fin_cases i <;> simp [permutation, inverse]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [keys, permutation] at hij ⊢
  · intro i j hij hkey
    fin_cases i <;> fin_cases j <;>
      simp [keys, permutation] at hij hkey ⊢
  · simp [offsets]
  · simp [offsets]
  · intro i
    fin_cases i <;> simp [offsets]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [offsets] at hij ⊢
  · intro bucket position
    fin_cases bucket <;> fin_cases position <;>
      simp [keys, permutation, offsets]

def valid : Bucketed 3 5 where
  keys := keys
  permutation := permutation
  inverse := inverse
  offsets := offsets
  certificate := validCertificate

def values : Tensor Nat (Fin 5) := Tensor.ofVector #v[10, 20, 30, 40, 50]

example : (valid.gather values)[(0 : Fin 5)] = values[valid.sourceMap.get 0] := by
  exact valid.gather_access values 0

example : (valid.toRagged values).offsets = valid.offsets := rfl

example : (Bucketed.mk? 3 5 keys permutation inverse offsets).isSome := by
  simp [Bucketed.mk?, validCertificate]

example : (valid.sourceMap.get (3 : Fin 5)).1 = 4 := by
  simp [valid, Bucketed.sourceMap, permutation, LookupMap.get]

example : (valid.inverse.get! (valid.permutation.get! (3 : Fin 5).1).toNat).toNat = 3 := by
  exact valid.inverse_permutation 3

example : (valid.permutation.get! (1 : Fin 5).1).toNat <
    (valid.permutation.get! (3 : Fin 5).1).toNat := by
  apply valid.stability 1 3
  · decide
  · simp [valid, keys, permutation]

example : ((valid.offsets.get! (1 : Fin 3).1).toNat ≤ (2 : Fin 5).1 ∧
    (2 : Fin 5).1 < (valid.offsets.get! ((1 : Fin 3).1 + 1)).toNat) ↔
    (valid.keys.get! (valid.permutation.get! (2 : Fin 5).1).toNat).toNat = 1 := by
  exact valid.offset_span_iff 1 2

def malformedOffsets : Buffer UInt64 := Buffer.ofArray #[0, 1, 4]

example : Bucketed.mk? 3 5 keys permutation inverse malformedOffsets = none := by
  apply Bucketed.mk?_eq_none
  intro h
  have hsize := Bucketed.Certificate.offsets_size h
  simp [malformedOffsets] at hsize

def checkedBucketPasses : Bool :=
  (Bucketed.mk? 3 5 keys permutation inverse offsets).isSome &&
    !(Bucketed.mk? 3 5 keys permutation inverse malformedOffsets).isSome

def repeatedKeys : Buffer UInt64 := Buffer.ofArray #[1, 0, 1, 0]
def emptyBucketKeys : Buffer UInt64 := Buffer.ofArray #[1, 1]
def emptyKeys : Buffer UInt64 := Buffer.ofArray (#[] : Array UInt64)
def invalidKeys : Buffer UInt64 := Buffer.ofArray #[0, 2]
def repeatedValues : Tensor Nat (Fin 4) := Tensor.ofVector #v[10, 20, 30, 40]

def stableBucketChecks : Bool :=
  match Tensor.bucket? 2 repeatedKeys with
  | some bucketed =>
    bucketed.permutation.size == 4 &&
      bucketed.permutation.get! 0 == 1 && bucketed.permutation.get! 1 == 3 &&
      bucketed.permutation.get! 2 == 0 && bucketed.permutation.get! 3 == 2 &&
      bucketed.inverse.size == 4 &&
      bucketed.inverse.get! 0 == 2 && bucketed.inverse.get! 1 == 0 &&
      bucketed.inverse.get! 2 == 3 && bucketed.inverse.get! 3 == 1 &&
      bucketed.offsets.size == 3 &&
      bucketed.offsets.get! 0 == 0 && bucketed.offsets.get! 1 == 2 &&
      bucketed.offsets.get! 2 == 4
  | none => false

def emptyBucketChecks : Bool :=
  match Tensor.bucket? 4 emptyBucketKeys with
  | some bucketed =>
    bucketed.permutation.size == 2 &&
      bucketed.permutation.get! 0 == 0 && bucketed.permutation.get! 1 == 1 &&
      bucketed.inverse.size == 2 &&
      bucketed.inverse.get! 0 == 0 && bucketed.inverse.get! 1 == 1 &&
      bucketed.offsets.size == 5 &&
      bucketed.offsets.get! 0 == 0 && bucketed.offsets.get! 1 == 0 &&
      bucketed.offsets.get! 2 == 2 && bucketed.offsets.get! 3 == 2 &&
      bucketed.offsets.get! 4 == 2
  | none => false

def emptyInputChecks : Bool :=
  match Tensor.bucket? 3 emptyKeys with
  | some bucketed =>
    bucketed.permutation.size == 0 && bucketed.inverse.size == 0 &&
      bucketed.offsets.size == 4 &&
      bucketed.offsets.get! 0 == 0 && bucketed.offsets.get! 1 == 0 &&
      bucketed.offsets.get! 2 == 0 && bucketed.offsets.get! 3 == 0
  | none => false

example : Tensor.bucket? 2 invalidKeys = none := by
  apply Tensor.bucket?_eq_none_of_key_out_of_range 2 invalidKeys ⟨1, by
    simp [invalidKeys]⟩
  simp [invalidKeys]

def bucketKernelChecks : Bool :=
  stableBucketChecks && emptyBucketChecks && emptyInputChecks &&
    !(Tensor.bucket? 2 invalidKeys).isSome

/-- A million packed keys exercises the tail-recursive runtime certificate checks used by
`bucket?`.  The periodic distribution also leaves the final CSR boundary easy to verify. -/
def largeKeyCount : Nat := 1000000
def largeBucketCount : Nat := 4096

def largeKeys : Buffer UInt64 :=
  Buffer.ofFn largeKeyCount fun i => (i.1 % largeBucketCount).toUInt64

def largeBucketChecks : Bool :=
  match Tensor.bucket? largeBucketCount largeKeys with
  | some bucketed =>
    bucketed.permutation.size == largeKeyCount &&
      bucketed.inverse.size == largeKeyCount &&
      bucketed.offsets.size == largeBucketCount + 1 &&
      bucketed.offsets.get! 0 == 0 &&
      bucketed.offsets.get! largeBucketCount == largeKeyCount.toUInt64
  | none => false

theorem repeatedKeys_size : repeatedKeys.size = 4 := by simp [repeatedKeys]

def gatheredChecks (bucketed : Bucketed 2 4) : Bool :=
  let gathered := bucketed.gather repeatedValues
  let ragged := bucketed.toRagged repeatedValues
  gathered[(0 : Fin 4)] == 20 && gathered[(1 : Fin 4)] == 40 &&
    gathered[(2 : Fin 4)] == 10 && gathered[(3 : Fin 4)] == 30 &&
    ragged.start (bucketed.raggedBucket repeatedValues 0) == 0 &&
    ragged.finish (bucketed.raggedBucket repeatedValues 0) == 2 &&
    ragged.start (bucketed.raggedBucket repeatedValues 1) == 2 &&
    ragged.finish (bucketed.raggedBucket repeatedValues 1) == 4 &&
    (bucketed.keys.get! (bucketed.permutation.get! 0).toNat).toNat == 0 &&
    (bucketed.keys.get! (bucketed.permutation.get! 1).toNat).toNat == 0 &&
    (bucketed.keys.get! (bucketed.permutation.get! 2).toNat).toNat == 1 &&
    (bucketed.keys.get! (bucketed.permutation.get! 3).toNat).toNat == 1

/-- `Buffer.size` of a literal does not reduce by `rfl`, so the size `4` is transported along
`repeatedKeys_size`. -/
def gatheredBucketChecks : Bool :=
  match Tensor.bucket? 2 repeatedKeys with
  | some bucketed => gatheredChecks (repeatedKeys_size ▸ bucketed)
  | none => false

def run : IO Unit := do
  unless checkedBucketPasses do
    throw <| IO.userError "packed Bucketed validator test failed"
  unless stableBucketChecks do
    throw <| IO.userError "packed stable repeated-key bucketing test failed"
  unless emptyBucketChecks do
    throw <| IO.userError "packed empty-bucket bucketing test failed"
  unless emptyInputChecks do
    throw <| IO.userError "packed empty-input bucketing test failed"
  unless !(Tensor.bucket? 2 invalidKeys).isSome do
    throw <| IO.userError "packed invalid-key bucketing test failed"
  unless largeBucketChecks do
    throw <| IO.userError "large packed bucket stack-safety test failed"
  unless gatheredBucketChecks do
    throw <| IO.userError "packed bucket gather and CSR segment test failed"

end NumLean.Tests.Bucket
