module

public import NumLean.Tensor.IndirectLemmas
public import NumLean.Storage.Internal.HasFlatReprProd
import Mathlib.Tactic

@[expose] public section

open NumLean.Tensor.Lemmas

open NumLean NumLean.Tensor

namespace NumLean.Tests.Bucket

instance : HasDefaultFlatRepr Nat (Array Nat) where

def keys : Buffer UInt64 := Buffer.ofArray #[1, 0, 1, 2, 1]
def permutation : Buffer UInt64 := Buffer.ofArray #[1, 0, 2, 4, 3]
def inverse : Buffer UInt64 := Buffer.ofArray #[1, 0, 2, 4, 3]
def offsets : Buffer UInt64 := Buffer.ofArray #[0, 1, 4, 5]

/-- Three buckets with repeated key one, whose source order is `0, 2, 4`. -/
theorem validCertificate : Bucketed.Certificate 3 5 keys permutation inverse offsets where
  keys_size := by simp [keys]
  permutation_size := by simp [permutation]
  inverse_size := by simp [inverse]
  key_lt i := by fin_cases i <;> simp [keys]
  permutation_lt p := by fin_cases p <;> simp [Bucketed.sourceAt, permutation]
  inverse_lt i := by fin_cases i <;> simp [inverse]
  inverse_permutation p := by fin_cases p <;> simp [Bucketed.sourceAt, permutation, inverse]
  permutation_inverse i := by fin_cases i <;> simp [Bucketed.sourceAt, permutation, inverse]
  sorted p q hpq := by
    fin_cases p <;> fin_cases q <;>
      simp [Bucketed.keyAt, Bucketed.sourceAt, keys, permutation] at hpq ⊢
  stable p q hpq hkey := by
    fin_cases p <;> fin_cases q <;>
      simp [Bucketed.keyAt, Bucketed.sourceAt, keys, permutation] at hpq hkey ⊢
  offsets_size := by simp [offsets]
  offsets_zero := by simp [offsets]
  offsets_last := by simp [offsets]
  offsets_le b := by fin_cases b <;> simp [offsets]
  offsets_mono b c hbc := by fin_cases b <;> fin_cases c <;> simp [offsets] at hbc ⊢
  offset_span_iff b p := by
    fin_cases b <;> fin_cases p <;>
      simp [Bucketed.keyAt, Bucketed.sourceAt, keys, permutation, offsets]

def valid : Bucketed 3 5 where
  keys := keys
  permutation := permutation
  inverse := inverse
  offsets := offsets
  valid := validCertificate

def values : Tensor Nat (Fin 5) := Tensor.ofVector #v[10, 20, 30, 40, 50]

example : (valid.gather values)[(0 : Fin 5)] = values[valid.sourceMap.get 0] := by
  exact (Tensor.Lemmas.Bucketed.getElem_gather valid) values 0

example : (valid.toRagged values).offsets = valid.offsets := rfl

example : (Bucketed.mk? 3 5 keys permutation inverse offsets).isSome := by
  simp [Bucketed.mk?, validCertificate]

example : (valid.sourceMap.get (3 : Fin 5)).1 = 4 := by
  simp [valid, Bucketed.sourceMap, permutation, LookupMap.get]

example : valid.inverse.getNat! (Bucketed.sourceAt valid.permutation 3) = 3 :=
  valid.valid.inverse_permutation 3

example : Bucketed.sourceAt valid.permutation 1 < Bucketed.sourceAt valid.permutation 3 := by
  apply valid.valid.stable 1 3
  · decide
  · simp [valid, Bucketed.keyAt, Bucketed.sourceAt, keys, permutation]

example : (valid.offsets.getNat! 1 ≤ 2 ∧ 2 < valid.offsets.getNat! (1 + 1)) ↔
    Bucketed.keyAt valid.keys valid.permutation 2 = 1 :=
  valid.valid.offset_span_iff 1 2

def malformedOffsets : Buffer UInt64 := Buffer.ofArray #[0, 1, 4]

example : Bucketed.mk? 3 5 keys permutation inverse malformedOffsets = none := by
  apply Bucketed.mk?_eq_none
  intro h
  have hsize := h.offsets_size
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
  apply Tensor.Lemmas.bucket?_eq_none_of_key_out_of_range 2 invalidKeys ⟨1, by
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
    Bucketed.keyAt bucketed.keys bucketed.permutation 0 == 0 &&
    Bucketed.keyAt bucketed.keys bucketed.permutation 1 == 0 &&
    Bucketed.keyAt bucketed.keys bucketed.permutation 2 == 1 &&
    Bucketed.keyAt bucketed.keys bucketed.permutation 3 == 1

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
