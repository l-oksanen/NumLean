module

public import NumLean.Index.IdxLemmas
public import NumLean.Index.Instances.TensorIndexType
public import NumLean.Index.UntypedIndex

/-!
# Index-type instances of `Idx`

`Idx lo hi` is an index type of length `(hi - lo).toNat` (`IndexType`, `TensorIndexType`, `RowMajor`),
so `R^[Idx lo hi]` and `R^[Idx (-1) (n + 1), Idx 0 m]` are tensors, and an untyped index
(`UntypedIndex`) over `Int` with the domain `lo ≤ k ∧ k < hi`, so `x[k]` works for `k : Int`.

The length is the single generic `(hi - lo).toNat`; there is no dedicated instance for `Idx 0 ↑n` and
no simp lemma on the length. Instance search accepts `5` for `(5 - 0).toNat` and `n` for `(↑n - 0).toNat`,
and the simp set of Mathlib normalises `(↑n - 0).toNat` to `n`. A dedicated `IndexType (Idx 0 ↑n) n` would
not be reducibly equal to the generic instance (`((n : Int) - 0).toNat = n` is not `with_reducible rfl`),
so every `Idx` lemma would need a second copy. The type is in `NumLean/Index/Idx.lean` and the `Fintype`
instance in `NumLean/Index/IdxLemmas.lean`.
-/

@[expose] public section

namespace NumLean

/-- `Idx lo hi` is in bijection with `Fin (hi - lo).toNat` by `i ↦ i - lo`, written out so that
compiled code does not go through an `Equiv`. -/
@[inline]
instance Idx.instIndexType {lo hi : Int} : IndexType (Idx lo hi) (hi - lo).toNat where
  toFin i := ⟨(i.val - lo).toNat, by have := i.lo_le; have := i.lt_hi; omega⟩
  fromFin k := ⟨lo + k.val, by omega, by have := k.2; omega⟩
  left_inv i := by
    apply Idx.ext
    have := i.lo_le
    show lo + ((i.val - lo).toNat : Int) = i.val
    omega
  right_inv k := by
    apply Fin.ext
    show (lo + (k.val : Int) - lo).toNat = k.val
    omega

namespace Idx

variable {lo hi : Int}

/-- The value of `fromFin k` is `lo + k`. -/
@[simp]
theorem val_fromFin (k : Fin (hi - lo).toNat) : ((IndexType.fromFin k : Idx lo hi) : Int) = lo + k := rfl

/-- The position `toFin i` of an index is `(i - lo).toNat`. -/
@[simp]
theorem indexType_toFin_val (i : Idx lo hi) :
    ((IndexType.toFin i : Fin (hi - lo).toNat) : Nat) = (i.val - lo).toNat :=
  rfl

end Idx

/-- `Idx lo hi` is a tensor index type of rank one. -/
instance Idx.instTensorIndexType {lo hi : Int} :
    TensorIndexType (Idx lo hi) (hi - lo).toNat .leaf (.leaf (hi - lo).toNat) where

instance Idx.instRowMajor {lo hi : Int} :
    TensorIndexType.RowMajor (Idx lo hi) (hi - lo).toNat .leaf (.leaf (hi - lo).toNat) where
  toFin_eq_rowMajorIndex i := by
    simp [TensorIndexTypeOfRank.tensorEquiv, FinHTuple.equivFin, IndexType.equivFin,
      HTuple.rowMajorIndex]

/-- A raw `Int` index `k` with `lo ≤ k < hi`. -/
instance Idx.instUntypedIndex {lo hi : Int} :
    UntypedIndex (Idx lo hi) Int (fun k => lo ≤ k ∧ k < hi) where
  equiv := {
    toFun i := ⟨i.val, i.lo_le, i.lt_hi⟩
    invFun k := ⟨k.1, k.2.1, k.2.2⟩
    left_inv := by intro; rfl
    right_inv := by intro; rfl
  }

end NumLean
