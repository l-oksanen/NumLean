/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.IndirectLemmas
public import NumLean.Storage.HasFlatRepr.Instances
public import Tests.Storage.IndexArrayRun
import Mathlib.Tactic

@[expose] public section

open NumLean.Tensor.Lemmas

open NumLean NumLean.Tensor

namespace NumLean.Tests.Bucket

instance : HasDefaultFlatRepr Nat (Array Nat) where

/-! ### A hand-made certificate

The tables are `IndexArray`s built with `IndexArray.ofArray`; the certificate is proved through its fields. Three
buckets over five keys, with the repeated key one, whose source order is `0, 2, 4`. -/

def keys : IndexArray 5 := IndexArray.ofArray #[1, 0, 1, 2, 1]
def permutation : IndexArray 5 := IndexArray.ofArray #[1, 0, 2, 4, 3]
def inverse : IndexArray 5 := IndexArray.ofArray #[1, 0, 2, 4, 3]
def offsetsArray : IndexArray 4 := IndexArray.ofArray #[0, 1, 4, 5]

@[simp] theorem keys_get (i : Fin 5) : keys[i] = #[1, 0, 1, 2, 1][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[1, 0, 1, 2, 1] i
@[simp] theorem keys_get_nat (i : Nat) (hi : i < 5) : keys[i] = #[1, 0, 1, 2, 1][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[1, 0, 1, 2, 1] ⟨i, hi⟩
@[simp] theorem permutation_get (i : Fin 5) : permutation[i] = #[1, 0, 2, 4, 3][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[1, 0, 2, 4, 3] i
@[simp] theorem permutation_get_nat (i : Nat) (hi : i < 5) : permutation[i] = #[1, 0, 2, 4, 3][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[1, 0, 2, 4, 3] ⟨i, hi⟩
@[simp] theorem inverse_get (i : Fin 5) : inverse[i] = #[1, 0, 2, 4, 3][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[1, 0, 2, 4, 3] i
@[simp] theorem inverse_get_nat (i : Nat) (hi : i < 5) : inverse[i] = #[1, 0, 2, 4, 3][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[1, 0, 2, 4, 3] ⟨i, hi⟩
@[simp] theorem offsetsArray_get (i : Fin 4) : offsetsArray[i] = #[0, 1, 4, 5][i.1]'i.2 :=
  IndexArray.Lemmas.getElem_ofArray #[0, 1, 4, 5] i
@[simp] theorem offsetsArray_get_nat (i : Nat) (hi : i < 4) : offsetsArray[i] = #[0, 1, 4, 5][i]'hi :=
  IndexArray.Lemmas.getElem_ofArray #[0, 1, 4, 5] ⟨i, hi⟩

theorem offsetsArray_valid : offsetsArray.OffsetsValid 5 where
  size_pos := by decide
  getElem_zero := by simp
  getElem_le_getElem_succ i hi := by
    have : i < 3 := by omega
    interval_cases i <;> simp
  getElem_le i := by fin_cases i <;> simp

/-- The offsets of the three buckets: `0, 1, 4, 5`. -/
def offsets : Offsets 3 5 where
  table := offsetsArray
  valid := offsetsArray_valid
  getElem_last := by simp

theorem validTables : Bucketed.Tables 3 keys permutation inverse where
  keys_lt i := by fin_cases i <;> simp
  permutation_lt p := by fin_cases p <;> simp
  inverse_lt i := by fin_cases i <;> simp
  inverse_permutation p := by fin_cases p <;> simp
  permutation_inverse i := by fin_cases i <;> simp

theorem validCertificate : Bucketed.Certificate keys permutation inverse offsets :=
  { validTables with
    stableSortOf :=
      { injective := fun p q e => Fin.ext (Lemmas.Bucketed.Tables.injective_permutation validTables (Fin.mk.inj e))
        monotone := fun p q hpq => by
          fin_cases p <;> fin_cases q <;> simp at hpq ⊢
        stable := fun p q hpq hkey => by
          fin_cases p <;> fin_cases q <;> simp at hpq hkey ⊢ }
    span_iff := fun b p => by
      fin_cases b <;> fin_cases p <;> simp [offsets, Offsets.start, Offsets.finish] }

def valid : Bucketed 3 5 where
  keys := keys
  permutation := permutation
  inverse := inverse
  offsets := offsets
  valid := validCertificate

def values : Tensor Nat (Fin 5) := Tensor.ofVector #v[10, 20, 30, 40, 50]

example : (valid.gather values)[(0 : Fin 5)] = values[valid.sourceMap.get 0] :=
  Tensor.Lemmas.Bucketed.getElem_gather valid values 0

example : (valid.toRagged values).offsets = offsets := rfl

example : (valid.sourceMap.get (3 : Fin 5)).1 = 4 := by
  simp [valid, Bucketed.sourceMap, LookupMap.get]

example : valid.inverse[valid.permutation[(3 : Fin 5)]]'(valid.valid.permutation_lt 3) = 3 :=
  valid.valid.inverse_permutation 3

/-- Stability: the sorted positions `1` and `3` hold the source positions `0` and `2` of the repeated key. -/
example : (valid.sourceMap.get (1 : Fin 5)) < (valid.sourceMap.get (3 : Fin 5)) := by
  have h := valid.valid.stableSortOf.stable 1 3 (by decide) (by simp [valid])
  exact h

example : (valid.offsets.start 1 ≤ 2 ∧ 2 < valid.offsets.finish 1) ↔
    valid.keys[valid.permutation[(2 : Fin 5)]]'(valid.valid.permutation_lt 2) = 1 := by
  simpa using valid.valid.span_iff 1 2

/-! ### The compiled tests of `Bucketed.mk?` and `Bucketed.mkLinear?` -/

example : Bucketed.mk? 3 keys permutation inverse offsetsArray =
    some { keys, permutation, inverse, offsets, valid := validCertificate } :=
  Bucketed.mk?_eq_some keys permutation inverse offsets validCertificate

/-- Offsets that decrease, that do not start at zero and that do not end at `5` are rejected. -/
def decreasingOffsets : IndexArray 4 := IndexArray.ofArray #[0, 4, 1, 5]
def offsetsNotFromZero : IndexArray 4 := IndexArray.ofArray #[1, 1, 4, 5]
def offsetsNotToEnd : IndexArray 4 := IndexArray.ofArray #[0, 1, 4, 4]
/-- Valid offsets whose buckets do not hold the keys of the tables. -/
def wrongBuckets : IndexArray 4 := IndexArray.ofArray #[0, 2, 4, 5]

@[simp] theorem decreasingOffsets_get_nat (i : Nat) (hi : i < 4) :
    decreasingOffsets[i] = #[0, 4, 1, 5][i]'hi := IndexArray.Lemmas.getElem_ofArray #[0, 4, 1, 5] ⟨i, hi⟩
@[simp] theorem offsetsNotToEnd_get_nat (i : Nat) (hi : i < 4) :
    offsetsNotToEnd[i] = #[0, 1, 4, 4][i]'hi := IndexArray.Lemmas.getElem_ofArray #[0, 1, 4, 4] ⟨i, hi⟩

example : Offsets.mk? 5 decreasingOffsets = (none : Option (Offsets 3 5)) := by
  apply Offsets.mk?_eq_none
  rintro ⟨h, -⟩
  have := h.getElem_le_getElem_succ 1 (by omega)
  simp at this

example : Offsets.mk? 5 offsetsNotToEnd = (none : Option (Offsets 3 5)) := by
  apply Offsets.mk?_eq_none
  rintro ⟨-, h⟩
  simp at h

example : Bucketed.mk? 3 keys permutation inverse offsetsNotToEnd = none := by
  unfold Bucketed.mk?
  rw [show Offsets.mk? 5 offsetsNotToEnd = (none : Option (Offsets 3 5)) from by
    apply Offsets.mk?_eq_none
    rintro ⟨-, h⟩
    simp at h]

def malformedOffsetsChecks : Bool :=
  (Bucketed.mk? 3 keys permutation inverse decreasingOffsets).isNone &&
    (Bucketed.mk? 3 keys permutation inverse offsetsNotFromZero).isNone &&
    (Bucketed.mk? 3 keys permutation inverse offsetsNotToEnd).isNone &&
    (Bucketed.mkLinear? 3 keys permutation inverse decreasingOffsets).isNone &&
    (Bucketed.mkLinear? 3 keys permutation inverse offsetsNotFromZero).isNone &&
    (Bucketed.mkLinear? 3 keys permutation inverse offsetsNotToEnd).isNone

/-- The tables, the offsets and the keys agree on the shape of the offsets but not on the buckets: the
certificate rejects them. -/
def wrongBucketsChecks : Bool :=
  (Bucketed.mk? 3 keys permutation inverse wrongBuckets).isNone &&
    (Bucketed.mkLinear? 3 keys permutation inverse wrongBuckets).isNone

/-- A permutation that does not sort the keys is rejected. -/
def unsortedPermutation : IndexArray 5 := IndexArray.ofArray #[0, 1, 2, 3, 4]
def unsortedChecks : Bool :=
  (Bucketed.mk? 3 keys unsortedPermutation unsortedPermutation offsetsArray).isNone &&
    (Bucketed.mkLinear? 3 keys unsortedPermutation unsortedPermutation offsetsArray).isNone

def checkedBucketPasses : Bool :=
  (Bucketed.mk? 3 keys permutation inverse offsetsArray).isSome &&
    (Bucketed.mkLinear? 3 keys permutation inverse offsetsArray).isSome &&
    malformedOffsetsChecks && wrongBucketsChecks && unsortedChecks

/-! ### `bucket?` on the three storages -/

/-- Keys out of range are rejected: the key `2` is not below `2`, at any storage. -/
theorem bucket?_invalid (keys : IndexArray 2) (h : keys[(1 : Fin 2)] = 2) :
    Tensor.bucket? 2 keys = none := by
  rw [Tensor.Lemmas.bucket?_eq_none_iff]
  intro hb
  have := hb 1
  omega

/-- The keys `a` at the storages that `bucket?` runs at: 32-bit words and 64-bit words (`IndexArray.ofBuffer`
of a `Buffer UInt32` and a `Buffer UInt64`, no copy), the storage that `IndexArray.ofArray` chooses from the
largest entry, and `Nat`s (`IndexArray.ofFn?` with the bound `2 ^ 70`), with the width that each must have. -/
def storages (a : Array Nat) : List (String × Nat × Option (IndexArray a.size)) :=
  [("ofBuffer UInt32", 32, some (IndexArray.ofBuffer (Buffer.ofArray (a.map Nat.toUInt32)) (by simp))),
   ("ofBuffer UInt64", 64, some (IndexArray.ofBuffer (Buffer.ofArray (a.map Nat.toUInt64)) (by simp))),
   ("ofArray", 32, some (IndexArray.ofArray a)),
   ("Nat", 0, IndexArray.ofFn? (2 ^ 70) fun i : Fin a.size => a[i])]

open NumLean.Tests.IndexArray in
/-- `bucket? nBuckets` of the keys `a` at every storage: the permutation, the inverse, the offsets and the source
map are the expected ones (the stable order), and the three tables are what `Tuple.sort` of the keys would give. -/
def checkCase (nBuckets : Nat) (a : Array Nat) (permutation inverse offsets : List Nat) (what : String) :
    IO Unit := do
  for (name, w, ko) in storages a do
    let what := s!"{what}, {name}"
    match ko with
    | none => throw (IO.userError s!"Bucket test failed: {what}: the keys were not built")
    | some k =>
      check (width k == w) s!"{what}: width {width k}"
      match Tensor.bucket? nBuckets k with
      | none => throw (IO.userError s!"Bucket test failed: {what}: rejected")
      | some b =>
        check (b.keys.toList == a.toList) s!"{what}: keys {b.keys.toList}"
        check (b.permutation.toList == permutation) s!"{what}: permutation {b.permutation.toList}"
        check (b.inverse.toList == inverse) s!"{what}: inverse {b.inverse.toList}"
        check (b.offsets.table.toList == offsets) s!"{what}: offsets {b.offsets.table.toList}"
        check (List.ofFn (fun i => (b.sourceMap.get i).1) == permutation) s!"{what}: source map"

open NumLean.Tests.IndexArray in
/-- Keys out of range give `none` at every storage. -/
def checkOutOfRange (nBuckets : Nat) (a : Array Nat) (what : String) : IO Unit := do
  for (name, _, ko) in storages a do
    match ko with
    | none => throw (IO.userError s!"Bucket test failed: {what}, {name}: the keys were not built")
    | some k =>
      check (Tensor.bucket? nBuckets k).isNone s!"{what}, {name}: out-of-range keys accepted"

/-- Repeated keys: the order of equal keys is the source order. -/
def repeatedKeysArray : Array Nat := #[1, 0, 1, 0]
/-- An empty bucket in the middle and at the end. -/
def emptyBucketKeysArray : Array Nat := #[1, 1]
def emptyKeysArray : Array Nat := #[]
def invalidKeysArray : Array Nat := #[0, 2]

def bucketCases : IO Unit := do
  checkCase 3 #[1, 0, 1, 2, 1] [1, 0, 2, 4, 3] [1, 0, 2, 4, 3] [0, 1, 4, 5] "mixed keys"
  checkCase 2 repeatedKeysArray [1, 3, 0, 2] [2, 0, 3, 1] [0, 2, 4] "repeated keys"
  checkCase 4 emptyBucketKeysArray [0, 1] [0, 1] [0, 0, 2, 2, 2] "empty buckets"
  checkCase 3 emptyKeysArray [] [] [0, 0, 0, 0] "no keys"
  checkCase 1 #[0, 0, 0] [0, 1, 2] [0, 1, 2] [0, 3] "one bucket"
  checkOutOfRange 2 invalidKeysArray "key 2 below 2"
  checkOutOfRange 0 #[0] "no buckets"

/-- A million packed keys exercises the counting sort at 64-bit words. The periodic distribution also leaves the
final boundary easy to verify. -/
def largeKeyCount : Nat := 1000000
def largeBucketCount : Nat := 4096

def largeKeys : Buffer UInt64 :=
  Buffer.ofFn largeKeyCount fun i => (i.1 % largeBucketCount).toUInt64

def largeBucketChecks : Bool :=
  match Tensor.bucket? largeBucketCount
      (IndexArray.ofBuffer (n := largeKeyCount) largeKeys (by simp [largeKeys])) with
  | some bucketed =>
    bucketed.offsets.table[(0 : Fin (largeBucketCount + 1))] == 0 &&
      bucketed.offsets.table[(⟨largeBucketCount, by omega⟩ : Fin (largeBucketCount + 1))] == largeKeyCount &&
      bucketed.permutation[(⟨0, by decide⟩ : Fin largeKeyCount)] == 0 &&
      bucketed.permutation[(⟨1, by decide⟩ : Fin largeKeyCount)] == largeBucketCount
  | none => false

/-! ### Gathering through the stable order -/

def repeatedKeys : IndexArray 4 := IndexArray.ofBuffer (Buffer.ofArray #[1, 0, 1, 0] : Buffer UInt64) (by simp)
def repeatedValues : Tensor Nat (Fin 4) := Tensor.ofVector #v[10, 20, 30, 40]

def gatheredChecks (bucketed : Bucketed 2 4) : Bool :=
  let gathered := bucketed.gather repeatedValues
  let ragged := bucketed.toRagged repeatedValues
  gathered[(0 : Fin 4)] == 20 && gathered[(1 : Fin 4)] == 40 &&
    gathered[(2 : Fin 4)] == 10 && gathered[(3 : Fin 4)] == 30 &&
    ragged.start ((0 : Fin 2)) == 0 &&
    ragged.finish ((0 : Fin 2)) == 2 &&
    ragged.start ((1 : Fin 2)) == 2 &&
    ragged.finish ((1 : Fin 2)) == 4 &&
    bucketed.keys[(0 : Fin 4)] == 1 && bucketed.keys[(1 : Fin 4)] == 0

def gatheredBucketChecks : Bool :=
  match Tensor.bucket? 2 repeatedKeys with
  | some bucketed => gatheredChecks bucketed
  | none => false

open NumLean.Tests.IndexArray in
def run : IO Unit := do
  unless checkedBucketPasses do
    throw <| IO.userError "Bucketed validator test failed"
  bucketCases
  unless largeBucketChecks do
    throw <| IO.userError "large bucket stack-safety test failed"
  unless gatheredBucketChecks do
    throw <| IO.userError "bucket gather and CSR segment test failed"

end NumLean.Tests.Bucket
