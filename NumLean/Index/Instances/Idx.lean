module

public import NumLean.Index.IdxLemmas
public import NumLean.Index.Instances.TensorIndexType
public import NumLean.Index.UntypedIndex

/-!
# Index-type instances of `Idx`

`Idx lo hi` is an index type of length `(hi - lo).toNat` (`IndexType`, `TensorIndexType`, `RowMajor`),
so `R^[Idx lo hi]` and `R^[Idx (-1) (n + 1), Idx 0 m]` are tensors, and an untyped index
(`UntypedIndex`) with raw type `Int` and the domain `lo ≤ k ∧ k < hi` (`ofRaw k h = ⟨k, h.1, h.2⟩`), so `x[k]`
works for `k : Int`.
An `Idx lo hi` indexes any collection indexed by `Int` through its value (`Idx.instGetElemOfInt`,
`Idx.instSetElemOfInt`), so `x[i]` works for `i : Idx 0 n` on `R^[Idx (-1) (n + 1)]`; the bounds are found by
`idx_bounds` (`NumLean/Tactic/IdxBounds.lean`).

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

/-- A raw `Int` index `k` with `lo ≤ k < hi` names the `Idx lo hi` with that value. -/
instance Idx.instUntypedIndex {lo hi : Int} :
    UntypedIndex (Idx lo hi) Int (fun k => lo ≤ k ∧ k < hi) where
  ofRaw k h := ⟨k, h.1, h.2⟩
  ofRaw_injective _ _ h := congrArg Idx.val h

/-- A raw `Nat` index `k` with `lo ≤ k < hi` names the `Idx lo hi` with value `k`. -/
instance Idx.instUntypedIndexNat {lo hi : Int} :
    UntypedIndex (Idx lo hi) Nat (fun k => lo ≤ (k : Int) ∧ (k : Int) < hi) where
  ofRaw k h := ⟨k, h.1, h.2⟩
  ofRaw_injective _ _ h := by have := congrArg Idx.val h; simp only at this; omega

/-- A raw `Int64` index `i` with `lo ≤ i.toInt < hi` names the `Idx lo hi` with value `i.toInt`. -/
instance Idx.instUntypedIndexInt64 {lo hi : Int} :
    UntypedIndex (Idx lo hi) Int64 (fun i => lo ≤ i.toInt ∧ i.toInt < hi) where
  ofRaw i h := ⟨i.toInt, h.1, h.2⟩
  ofRaw_injective _ _ h := Int64.toInt_inj.mp (congrArg Idx.val h)

/-- A raw `Int32` index `i` with `lo ≤ i.toInt < hi` names the `Idx lo hi` with value `i.toInt`. -/
instance Idx.instUntypedIndexInt32 {lo hi : Int} :
    UntypedIndex (Idx lo hi) Int32 (fun i => lo ≤ i.toInt ∧ i.toInt < hi) where
  ofRaw i h := ⟨i.toInt, h.1, h.2⟩
  ofRaw_injective _ _ h := Int32.toInt_inj.mp (congrArg Idx.val h)

/-! ### Indexing by an `Idx` of other bounds

`xs[i]` for `i : Idx lo hi` in any collection indexed by `Int`, through `i.val`: the analogue of core's
`GetElem cont (Fin n)` from `GetElem cont Nat`, and of `SetElem cont (Fin n)` in
`NumLean/Storage/SetElem.lean`. With the `UntypedIndex` instance above, `x[i]` for `i : Idx 0 n` reads
`x : R^[Idx (-1) (n + 1)]`, with the bound `-1 ≤ i.val ∧ i.val < n + 1` found by `idx_bounds`.

Low priority: a tensor indexed by its own index type `Idx lo hi` keeps the direct instance of `Tensor`. -/

/-- `xs[i]` for `i : Idx lo hi` is `xs[i.val]` in a collection indexed by `Int`. -/
instance (priority := low) Idx.instGetElemOfInt {lo hi : Int} {coll : Type u} {elem : Type v}
    {dom : coll → Int → Prop} [GetElem coll Int elem dom] :
    GetElem coll (Idx lo hi) elem (fun xs i => dom xs i.val) where
  getElem xs i h := xs[i.val]'h

/-- `setElem xs i v` for `i : Idx lo hi` is `setElem xs i.val v` in a collection indexed by `Int`. -/
instance (priority := low) Idx.instSetElemOfInt {lo hi : Int} {coll : Type u} {elem : Type v}
    {dom : coll → Int → Prop} [SetElem coll Int elem dom] :
    SetElem coll (Idx lo hi) elem (fun xs i => dom xs i.val) where
  setElem xs i v h := setElem xs i.val v h
  setElem_valid := SetElem.setElem_valid (coll := coll) (idx := Int)

/-- An entry at an `Idx` of a collection indexed by `Int` is the entry at its value; the analogue of
core's `getElem_fin`. -/
@[simp]
theorem Idx.getElem_eq_getElem_val {lo hi : Int} {coll : Type u} {elem : Type v}
    {dom : coll → Int → Prop} [GetElem coll Int elem dom] (xs : coll) (i : Idx lo hi) (h : dom xs i.val) :
    xs[i] = xs[(i : Int)]'h :=
  rfl

/-- An update at an `Idx` of a collection indexed by `Int` is the update at its value. -/
@[simp]
theorem Idx.setElem_eq_setElem_val {lo hi : Int} {coll : Type u} {elem : Type v}
    {dom : coll → Int → Prop} [SetElem coll Int elem dom] (xs : coll) (i : Idx lo hi) (v : elem)
    (h : dom xs i.val) :
    setElem xs i v h = setElem xs (i : Int) v h :=
  rfl

end NumLean
