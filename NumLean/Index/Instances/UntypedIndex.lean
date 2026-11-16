module

public import NumLean.Index.UntypedIndex

/-!
# Raw integer indices into `Fin n`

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
logical instances.
-/

@[expose] public section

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

/-- The run-time body of `instUntypedIndexFinInt64`: `ofRaw i h` is `i.toUInt64.toNat`, a machine
conversion, instead of `i.toNatClampNeg = i.toInt.toNat`; equal on the domain `0 ≤ i.toInt`
(`instUntypedIndexFinInt64_eq_impl`). Not an instance. -/
@[instance_reducible]
def instUntypedIndexFinInt64Impl {n : Nat} :
    UntypedIndex (Fin n) Int64 (fun i => 0 ≤ i.toInt ∧ i.toInt < n) where
  ofRaw i h := ⟨i.toUInt64.toNat, by
    rw [int64_toNat_toUInt64_of_toInt_nonneg h.1]; simp only [Int64.toNatClampNeg]; omega⟩
  ofRaw_injective {i j} hi hj h := by
    have := congrArg Fin.val h
    simp only [int64_toNat_toUInt64_of_toInt_nonneg hi.1, int64_toNat_toUInt64_of_toInt_nonneg hj.1,
      Int64.toNatClampNeg] at this
    exact Int64.toInt_inj.mp (by omega)

/-- Compiled code reads through `instUntypedIndexFinInt64Impl`: no `Int` at run time. -/
@[csimp] theorem instUntypedIndexFinInt64_eq_impl :
    @instUntypedIndexFinInt64 = @instUntypedIndexFinInt64Impl := by
  funext n
  unfold instUntypedIndexFinInt64 instUntypedIndexFinInt64Impl
  congr 1
  funext i h
  exact Fin.ext (int64_toNat_toUInt64_of_toInt_nonneg h.1).symm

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
