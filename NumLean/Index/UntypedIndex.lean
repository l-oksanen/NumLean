/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/-!
# Untyped indices

The class `UntypedIndex idx idx' dom`: a raw index `i : idx'` with `dom i` names an index of the
type `idx`, by the partial inverse `ofRaw : (i : idx') → dom i → idx`, which is injective
(`ofRaw_injective`). The raw type `idx'` is an input, so one index type can accept several raw types
(`Fin n` reads at a `Nat`, an `Int`, an `Int64`, ...); the validity condition `dom` is an
out-parameter. There is no map back from `idx` to `idx'`: nothing reads an index through its raw form.

Instances: `Fin n` (raw `Nat`, with `(· < n)`), products (componentwise), and the low-priority
reflexive instance `UntypedIndex.instRefl` (an index type is its own raw type, with no condition).
The raw integer types of `Fin n` (`Int`, `Int64`, `Int32`, `USize`) are in
`NumLean/Index/UntypedIndex.lean`; those of `Idx lo hi` (`Int`, `Nat`, `Int64`, `Int32`) in
`NumLean/Index/Idx/InstancesLemmas.lean`.
-/

@[expose] public section

namespace NumLean

/-- A raw index `i : idx'` with `dom i` names an index of `idx` (`ofRaw`), injectively. -/
class UntypedIndex (idx : Type u) (idx' : Type v) (dom : outParam (idx' → Prop)) where
  ofRaw : (i : idx') → dom i → idx
  ofRaw_injective : ∀ {i j : idx'} (hi : dom i) (hj : dom j), ofRaw i hi = ofRaw j hj → i = j

/-- The identity: an index type is its own raw type, with no validity condition. It lets a
product mix typed and raw components, such as `x[i, 0, j]` with `i j : Fin _`. Low priority,
so `Fin n` and `ℕ` components keep the instance with `(· < n)`. -/
instance (priority := low) UntypedIndex.instRefl {I : Type u} : UntypedIndex I I (fun _ => True) where
  ofRaw i _ := i
  ofRaw_injective _ _ h := h

instance instUntypedIndexFinNatLt {n : Nat} : UntypedIndex (Fin n) Nat (· < n) where
  ofRaw i h := ⟨i, h⟩
  ofRaw_injective _ _ h := congrArg Fin.val h

instance instUntypedIndexProdAndFstSnd {I J I' J' : Type _} {idom : I' → Prop} {jdom : J' → Prop}
    [UntypedIndex I I' idom] [UntypedIndex J J' jdom] :
    UntypedIndex (I × J) (I' × J') (fun ij => idom ij.1 ∧ jdom ij.2) where
  ofRaw ij h := (UntypedIndex.ofRaw ij.1 h.1, UntypedIndex.ofRaw ij.2 h.2)
  ofRaw_injective hi hj h :=
    Prod.ext (UntypedIndex.ofRaw_injective hi.1 hj.1 (congrArg Prod.fst h))
      (UntypedIndex.ofRaw_injective hi.2 hj.2 (congrArg Prod.snd h))

/-! ## Raw integer indices into `Fin n`

`UntypedIndex (Fin n)` with the raw types `Int`, `Int64`, `Int32` and `USize`; the domains are stated
on the integer value, so a read at `i : Int64` is `rfl`-equal to the read at `i.toInt : Int`.

* `Int`: `0 ≤ k ∧ k < n`.
* `Int64`, `Int32`: `0 ≤ i.toInt ∧ i.toInt < n`.
* `USize`: `i.toNat < n`.

## Run-time bodies

The logical `ofRaw` of `Int64` and `Int32` is `i.toNatClampNeg`, which core defines as `i.toInt.toNat`: compiled
as written, it goes through a boxed `Int` (a big number from `2^31` up). `instUntypedIndexFinInt64Impl` and
`instUntypedIndexFinInt32Impl` are the same instances with the run-time body `i.toUInt64.toNat`
(`i.toUInt32.toNat`), equal on the domain `0 ≤ i.toInt`; the `@[csimp]` theorems
`instUntypedIndexFinInt64_eq_impl` and `instUntypedIndexFinInt32_eq_impl` make compiled code use them. They are
proved replacements, not trusted code, and they are not instances: statements and `rfl` proofs see only the
logical instances. -/
namespace NumLean

/-- A raw `Int` index `k` with `0 ≤ k < n` names the `Fin n` with value `k.toNat`. -/
instance instUntypedIndexFinInt {n : Nat} : UntypedIndex (Fin n) Int (fun k => 0 ≤ k ∧ k < n) where
  ofRaw k h := ⟨k.toNat, by omega⟩
  ofRaw_injective _ _ h := by
    have := congrArg Fin.val h
    simp only at this
    omega

/-- A raw `Int64` index with `0 ≤ i.toInt < n` names the `Fin n` with value `i.toInt.toNat`. -/
instance instUntypedIndexFinInt64 {n : Nat} :
    UntypedIndex (Fin n) Int64 (fun i => 0 ≤ i.toInt ∧ i.toInt < n) where
  ofRaw i h := ⟨i.toNatClampNeg, by simp only [Int64.toNatClampNeg]; omega⟩
  ofRaw_injective {i j} hi hj h := by
    have := congrArg Fin.val h
    simp only [Int64.toNatClampNeg] at this
    exact Int64.toInt_inj.mp (by omega)

/-- A raw `Int32` index with `0 ≤ i.toInt < n` names the `Fin n` with value `i.toInt.toNat`. -/
instance instUntypedIndexFinInt32 {n : Nat} :
    UntypedIndex (Fin n) Int32 (fun i => 0 ≤ i.toInt ∧ i.toInt < n) where
  ofRaw i h := ⟨i.toNatClampNeg, by simp only [Int32.toNatClampNeg]; omega⟩
  ofRaw_injective {i j} hi hj h := by
    have := congrArg Fin.val h
    simp only [Int32.toNatClampNeg] at this
    exact Int32.toInt_inj.mp (by omega)

/-- On `0 ≤ i.toInt`, the machine conversion `i.toUInt64.toNat` is `i.toNatClampNeg`. -/
theorem int64_toNat_toUInt64_of_toInt_nonneg {i : Int64} (h : 0 ≤ i.toInt) :
    i.toUInt64.toNat = i.toNatClampNeg :=
  Int64.toNat_toUInt64_of_le (Int64.le_iff_toInt_le.mpr (by simpa using h))

/-- On `0 ≤ i.toInt`, the machine conversion `i.toUInt32.toNat` is `i.toNatClampNeg`. -/
theorem int32_toNat_toUInt32_of_toInt_nonneg {i : Int32} (h : 0 ≤ i.toInt) :
    i.toUInt32.toNat = i.toNatClampNeg :=
  Int32.toNat_toUInt32_of_le (Int32.le_iff_toInt_le.mpr (by simpa using h))

/-- `i.toUInt64.toNat` with the sign bit masked off: the same number when `0 ≤ i.toInt`
(`int64ToNatMasked_eq`). The mask shows the C compiler that the value is below `2 ^ 63`, a scalar
`Nat`, so the big-number branch of `lean_uint64_to_nat` and of the conversions after it is removed
(with it, a `Nat` made from a loop counter keeps the accumulators of the loop on the stack). -/
@[inline] def int64ToNatMasked (i : Int64) : Nat := (i.toUInt64 &&& 0x7FFFFFFFFFFFFFFF).toNat

theorem int64ToNatMasked_eq {i : Int64} (h : 0 ≤ i.toInt) : int64ToNatMasked i = i.toNatClampNeg := by
  have h1 := int64_toNat_toUInt64_of_toInt_nonneg h
  have h2 : i.toInt < 2 ^ 63 := Int64.toInt_lt i
  have h3 : i.toUInt64.toNat < 2 ^ 63 := by rw [h1]; simp only [Int64.toNatClampNeg]; omega
  rw [int64ToNatMasked, UInt64.toNat_and, ← h1]
  show i.toUInt64.toNat &&& (2 ^ 63 - 1) = _
  rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h3]

/-- The run-time body of `instUntypedIndexFinInt64`: `ofRaw i h` is `int64ToNatMasked i`, a machine
conversion, instead of `i.toNatClampNeg = i.toInt.toNat`; equal on the domain `0 ≤ i.toInt`
(`instUntypedIndexFinInt64_eq_impl`). Not an instance. -/
@[instance_reducible]
def instUntypedIndexFinInt64Impl {n : Nat} :
    UntypedIndex (Fin n) Int64 (fun i => 0 ≤ i.toInt ∧ i.toInt < n) where
  ofRaw i h := ⟨int64ToNatMasked i, by
    rw [int64ToNatMasked_eq h.1]; simp only [Int64.toNatClampNeg]; omega⟩
  ofRaw_injective {i j} hi hj h := by
    have := congrArg Fin.val h
    simp only [int64ToNatMasked_eq hi.1, int64ToNatMasked_eq hj.1, Int64.toNatClampNeg] at this
    exact Int64.toInt_inj.mp (by omega)

/-- Compiled code reads through `instUntypedIndexFinInt64Impl`: no `Int` at run time. -/
@[csimp] theorem instUntypedIndexFinInt64_eq_impl :
    @instUntypedIndexFinInt64 = @instUntypedIndexFinInt64Impl := by
  funext n
  unfold instUntypedIndexFinInt64 instUntypedIndexFinInt64Impl
  congr 1
  funext i h
  exact Fin.ext (int64ToNatMasked_eq h.1).symm

/-- The run-time body of `instUntypedIndexFinInt32`: `ofRaw i h` is `i.toUInt32.toNat`, a machine
conversion, instead of `i.toNatClampNeg = i.toInt.toNat`; equal on the domain `0 ≤ i.toInt`
(`instUntypedIndexFinInt32_eq_impl`). Not an instance. -/
@[instance_reducible]
def instUntypedIndexFinInt32Impl {n : Nat} :
    UntypedIndex (Fin n) Int32 (fun i => 0 ≤ i.toInt ∧ i.toInt < n) where
  ofRaw i h := ⟨i.toUInt32.toNat, by
    rw [int32_toNat_toUInt32_of_toInt_nonneg h.1]; simp only [Int32.toNatClampNeg]; omega⟩
  ofRaw_injective {i j} hi hj h := by
    have := congrArg Fin.val h
    simp only [int32_toNat_toUInt32_of_toInt_nonneg hi.1, int32_toNat_toUInt32_of_toInt_nonneg hj.1,
      Int32.toNatClampNeg] at this
    exact Int32.toInt_inj.mp (by omega)

/-- Compiled code reads through `instUntypedIndexFinInt32Impl`: no `Int` at run time. -/
@[csimp] theorem instUntypedIndexFinInt32_eq_impl :
    @instUntypedIndexFinInt32 = @instUntypedIndexFinInt32Impl := by
  funext n
  unfold instUntypedIndexFinInt32 instUntypedIndexFinInt32Impl
  congr 1
  funext i h
  exact Fin.ext (int32_toNat_toUInt32_of_toInt_nonneg h.1).symm

/-- A raw `USize` index `i` with `i.toNat < n` names the `Fin n` with value `i.toNat`. -/
instance instUntypedIndexFinUSize {n : Nat} : UntypedIndex (Fin n) USize (fun i => i.toNat < n) where
  ofRaw i h := ⟨i.toNat, h⟩
  ofRaw_injective _ _ h := USize.toNat_inj.mp (by simpa using congrArg Fin.val h)

end NumLean
