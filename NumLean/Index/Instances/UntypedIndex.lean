module

public import NumLean.Index.UntypedIndex

/-!
# Raw integer indices into `Fin n`

`UntypedIndex (Fin n)` with the raw types `Int`, `Int64`, `Int32` and `USize`; the domains are stated
on the integer value, so a read at `i : Int64` is `rfl`-equal to the read at `i.toInt : Int`.

* `Int`: `0 ≤ k ∧ k < n`.
* `Int64`, `Int32`: `0 ≤ i.toInt ∧ i.toInt < n`.
* `USize`: `i.toNat < n`.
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

/-- A raw `USize` index `i` with `i.toNat < n` names the `Fin n` with value `i.toNat`. -/
instance instUntypedIndexFinUSize {n : Nat} : UntypedIndex (Fin n) USize (fun i => i.toNat < n) where
  ofRaw i h := ⟨i.toNat, h⟩
  ofRaw_injective _ _ h := USize.toNat_inj.mp (by simpa using congrArg Fin.val h)

end NumLean
