/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Idx.Machine
public import NumLean.Index.Idx.InstancesLemmas
public import NumLean.Index.UntypedIndex
public import NumLean.Tensor.Basic

/-!
# Lemmas and routine instances of `Tensor`

The theorems about `Tensor/Basic.lean`, in the namespace `NumLean.Tensor.Lemmas`:

* the entry laws of the constructions and conversions: `getElem_ofFn`, `getElem_replicate`,
  `getElem_set_eq`, `getElem_set_ne`, `getElem_ofVector`, `getElem_toVector`, `getElem_ofArray`,
  `getElem_reindex`, …, and the round trips `toVector_ofVector`, `toArray_ofArray`, …;
* extensionality: `ext` (`@[ext]`, by entries) and `data_ext` (by flat storage index);
* the simp lemmas that unfold `head` and `last`, and the `LawfulSetElem` instance (a law, so it
  lives with the lemmas it rests on);
* the `Nat`- and `Fin`-index lemmas of `Tensor X (Fin n)` (`getElem_nat_eq_getElem_toVector`, …);
* the raw `Int` index lemmas of `Tensor X (Idx lo hi)` (`getElem_ofFn_int`, `getElem_replicate_int`,
  `getElem_setElem_int_eq`, `getElem_setElem_int_ne`, and the non-simp bridge
  `getElem_int_eq_getElem_idx`), with the simp lemmas that turn a raw `Nat`, `Int64` or `Int32` index
  into the raw `Int` one; the raw `Nat` index lemmas of `Tensor X (Fin n)` (`getElem_ofFn_nat`,
  `getElem_replicate_nat`, `getElem_setElem_nat_eq`, `getElem_setElem_nat_ne`), with the simp lemmas
  that turn a raw `Int`, `Int64`, `Int32` or `USize` index into the raw `Nat` one;
* the reads and updates at an `Idx` of other bounds (`Idx.Lemmas.getElem_eq_getElem_val`,
  `Idx.Lemmas.setElem_eq_setElem_val`) and at an `Idx64`/`Idx32` (`IdxOf.Lemmas.getElem_eq_getElem_val`,
  `IdxOf.Lemmas.setElem_eq_setElem_val`), which keep their names in the `Idx` and `IdxOf` namespaces;
* the reindexing lemmas of `atLayout` (`atLayout_id`, `sum_id_atLayout`).

The proof obligations `lt_size_data`, `offset_add_width_le_size`, `uoffset_toNat` and the `@[csimp]` lemmas
`get_eq_getImpl`, `set_eq_setImpl` are in `Tensor/Basic.lean`, also in `Tensor.Lemmas`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean

namespace Tensor.Lemmas

variable {X : Type u} {I : Type v}
    {Ks K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

/-! ### Reading and writing -/

theorem getElem_eq_get (xs : Tensor X I) (i : I) :
    xs[i] = get xs i := by
  rfl

theorem setElem_eq_set (xs : Tensor X I) (i : I) (x : X) (h : True) :
    setElem xs i x h = set xs i x := by
  rfl

@[simp]
theorem getElem_set_eq (xs : Tensor X I) (i : I) (x : X) (h : True) :
    (setElem xs i x h)[i] = x := by
  simp [setElem_eq_set, getElem_eq_get, get, set, offset]

@[simp]
theorem getElem_set_ne (xs : Tensor X I) (i j : I) (x : X)
    (hi : True) (hj : True) (h : i ≠ j) :
    (setElem xs i x hi)[j] = xs[j] := by
  have hne : (IndexType.toFin j).1 ≠ (IndexType.toFin i).1 := fun heq =>
    h ((IndexType.equivFin (I := I)).injective (Fin.ext heq.symm))
  have hsep : offset (nX := nX) j + nX ≤ offset (nX := nX) i ∨
      offset (nX := nX) i + nX ≤ offset (nX := nX) j :=
    Nat.mul_add_le_or_mul_add_le_of_ne nX hne
  simpa [setElem_eq_set, getElem_eq_get, get, set, offset] using
    (HasFlatRepr.get_set_ne xs.data (offset (nX := nX) i) (offset (nX := nX) j) x
      (offset_add_width_le_size xs i) hsep (offset_add_width_le_size xs j))

set_option linter.unnecessarySimpa false in
instance : LawfulSetElem (Tensor X I) I where
  getElem_setElem_eq xs i v h := by
    simpa using getElem_set_eq xs i v h
  getElem_setElem_ne xs i j v hi hj hne := by
    simpa using getElem_set_ne xs i j v hi hj hne

@[simp]
theorem getElem_mk (xs : Ks) (hxs : ArrayType.size xs = nI * nX) (i : I) :
    (Tensor.mk (X:=X) (I:=I) xs hxs)[i]
    =
    HasFlatRepr.get xs (offset (nX := nX) i) ((Nat.mul_add_le_mul_of_lt nX (toFin i).2).trans_eq hxs.symm) :=
  rfl

@[simp]
theorem getComp_getElem_eq_get (xs : Tensor X I) (i : I) (j : Nat) (hj : j < nX) :
    HasFlatRepr.getComp (Ks := Ks) xs[i] j hj
    =
    ArrayType.get xs.data ((toFin i).1 * nX + j) (lt_size_data xs (Nat.mul_add_lt_mul_of_lt_of_lt_right (toFin i).2 hj)) := by
  rw [getElem_eq_get]
  simp [get, HasFlatRepr.getComp_get_eq_array_get, offset]

/-! ### Extensionality -/

@[ext]
theorem ext {xs ys : Tensor X I} (h : (i : I) → xs[i] = ys[i]) : xs = ys := by
  rcases xs with ⟨xs, hxs⟩
  rcases ys with ⟨ys, hys⟩
  simp only [mk.injEq]
  apply HasFlatRepr.array_ext (nX := nX) xs ys hxs hys
  intro k j hk hj
  have hi : k < nI := Nat.lt_of_mul_lt_mul_right
    (Nat.lt_of_lt_of_le (Nat.lt_add_of_pos_right (Nat.zero_lt_of_lt hj)) hk)
  have hcomp := congrArg (fun x => HasFlatRepr.getComp (Ks := Ks) x j hj)
    (h (IndexType.fromFin ⟨k, hi⟩))
  simpa [IndexType.toFin_fromFin, offset] using hcomp

/-! ### Construction -/

@[simp]
theorem getElem_replicate (x : X) (i : I) :
    (replicate (X := X) (I := I) x)[i] = x := by
  simp only [getElem_eq_get, get, replicate, offset]
  exact HasFlatRepr.get_replicate_eq nI x _ (toFin i).2

@[simp]
theorem getElem_ofFn (f : I → X) (i : I) : (ofFn f)[i] = f i := by
  simp only [getElem_eq_get, get, ofFn, offset]
  rw [HasFlatRepr.get_ofFn nI _ _ (toFin i).2]
  simp [IndexType.fromFin_toFin]

/-! ### Conversions -/

@[simp]
theorem getElem_ofVector (xs : Vector X nI) (i : I) :
    (ofVector (I := I) xs)[i] = xs[(IndexType.toFin i).1]'(IndexType.toFin i).2 := by
  rw [ofVector, getElem_ofFn]
  rfl

@[simp]
theorem getElem_toVector (xs : Tensor X I) (k : Nat) (hk : k < nI) :
    (toVector xs)[k] = xs[(fromFin ⟨k, hk⟩ : I)] := by
  simp [toVector]

@[simp]
theorem toVector_ofVector (xs : Vector X nI) : toVector (ofVector (I := I) xs) = xs := by
  ext k hk
  simp [IndexType.toFin_fromFin]

@[simp]
theorem ofVector_toVector (xs : Tensor X I) : ofVector (toVector xs) = xs := by
  ext i
  simp [IndexType.fromFin_toFin]

theorem toVector_injective : Function.Injective (toVector (X := X) (I := I)) := fun a b h => by
  rw [← ofVector_toVector a, ← ofVector_toVector b, h]

theorem atLayout_def {n : Nat} {r : Rank} {shape : Shape r} (xs : Tensor X (Fin n))
    (m : Layout shape h(n)) (i : FinHTuple shape) :
    xs.atLayout m i = xs[(m i : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _) := rfl

section ScalarFlat

variable {R Rs : Type _} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] {I' : Type _} {n : Nat}
  [IndexType I' n]

@[simp]
theorem size_toArray (x : Tensor R I') : x.toArray.size = n := by
  have := x.size_data
  rw [ArrayType.size_eq, Nat.mul_one] at this
  exact this

@[simp]
theorem toArray_ofArray (a : Array R) (h : a.size = n) :
    (ofArray a h : Tensor R I').toArray = a :=
  ArrayType.toArray_ofArray a

@[simp]
theorem ofArray_toArray (x : Tensor R I') : ofArray x.toArray (size_toArray x) = x := by
  cases x
  simp [ofArray, toArray, ArrayType.ofArray_toArray]

@[simp]
theorem getElem_ofArray (a : Array R) (h : a.size = n) (i : I') :
    (ofArray a h : Tensor R I')[i] = a[(toFin i : ℕ)] := by
  simp only [getElem_eq_get, get]
  refine (ArrayType.get_eq (ArrayType.ofArray a) (offset (nX := 1) i) _).trans ?_
  simp [ArrayType.toArray_ofArray, offset]

end ScalarFlat

/-- Two tensors are equal when their storages agree at every flat index. -/
theorem data_ext {xs ys : Tensor X I}
    (h : ∀ (k : Nat) (hk : k < nI * nX),
      ArrayType.get xs.data k (lt_size_data xs hk) = ArrayType.get ys.data k (lt_size_data ys hk)) :
    xs = ys := by
  rcases xs with ⟨xs, hxs⟩
  rcases ys with ⟨ys, hys⟩
  simp only [mk.injEq]
  exact ArrayType.ext (hxs.trans hys.symm) fun k hk => h k (hxs ▸ hk)

@[simp] theorem head_eq_getElem {n : Nat} (x : Tensor X (Fin (n + 1))) : x.head = x[0] := rfl

@[simp] theorem last_eq_getElem {n : Nat} (x : Tensor X (Fin (n + 1))) : x.last = x[n] := rfl

/-- A `Nat` index into a tensor over `Fin n` reads the specification vector. -/
theorem getElem_nat_eq_getElem_toVector {n : Nat} (xs : Tensor X (Fin n)) (idx : Nat) (hidx : idx < n) :
    xs[idx]'hidx = xs.toVector[idx] := by
  rw [getElem_toVector]; rfl

/-- A `Fin` index into a tensor over `Fin n` is the `Nat` index. -/
theorem getElem_fin_eq_getElem_nat {n : Nat} (xs : Tensor X (Fin n)) (k : Fin n) :
    xs[k] = xs[(k.val : Nat)]'k.isLt := by
  rw [getElem_nat_eq_getElem_toVector, getElem_toVector]
  rfl

theorem getElem_nat_congr {n : Nat} (xs : Tensor X (Fin n)) {a b : Nat} (h : a = b)
    (ha : a < n) (hb : b < n) : xs[a]'ha = xs[b]'hb := by
  subst h; rfl

theorem atLayout_eq_getElem_toVector {n : Nat} {r : Rank} {shape : Shape r}
    (xs : Tensor X (Fin n)) (m : Layout shape h(n)) (i : FinHTuple shape) :
    xs.atLayout m i = xs.toVector[(m i : Nat)]'(FinHTupleMap.Lemmas.eval_toScalar_lt_fin _ _) :=
  getElem_nat_eq_getElem_toVector xs _ _

/-- At the identity layout, the entry at the tuple `i` is the entry at the index `i` of `Fin n`. -/
theorem atLayout_id (xs : Tensor X (Fin n)) (i : FinHTuple h(n)) :
    xs.atLayout (Layout.id h(n)) i = xs[FinHTuple.leafEquiv n i] := by
  have h := layout_id_fromFin n (FinHTuple.equivFin h(n) i)
  rw [TensorIndexType.finHTuple_fromFin_eq_equivFin_symm, Equiv.symm_apply_apply] at h
  have hval : i.val = h(((i : Fin n) : Nat)) := by rcases i with ⟨⟨k⟩, hk⟩; rfl
  refine (atLayout_def xs _ i).trans
    ((getElem_nat_congr xs ?_ _ (FinHTuple.leafEquiv n i).isLt).trans
      (getElem_fin_eq_getElem_nat xs (FinHTuple.leafEquiv n i)).symm)
  rw [hval]
  exact h

/-- At the identity layout, the entry at the tuple `FinHTuple.ofFin i` is the entry `xs[i]`. -/
@[simp]
theorem atLayout_id_ofFin (xs : Tensor X (Fin n)) (i : Fin n) :
    xs.atLayout (Layout.id h(n)) (FinHTuple.ofFin i) = xs[i] := by
  rw [atLayout_id]
  simp [FinHTuple.ofFin]

/-- **Reindexing at the identity layout.** A sum over the tuples of `h(n)` of entries read at the
identity layout `Layout.id h(n)` is the sum over `Fin n` of the entries. With
`FinHTuple.Lemmas.sum_fromFin` it turns the kernel laws of `TensorRingOps` at `Layout.id` into sums over
`Fin n`. -/
theorem sum_id_atLayout {M : Type*} [AddCommMonoid M] (xs ys : Tensor X (Fin n))
    (f : X → X → M) :
    ∑ i : FinHTuple h(n), f (xs.atLayout (Layout.id h(n)) i) (ys.atLayout (Layout.id h(n)) i) =
      ∑ k : Fin n, f xs[k] ys[k] :=
  Fintype.sum_equiv (FinHTuple.leafEquiv n) _ _ fun i => by
    rw [atLayout_id xs i, atLayout_id ys i]

/-! ### Raw `Int` indices into `Tensor X (Idx lo hi)`

A raw `k : Int` with `lo ≤ k ∧ k < hi` reads through the untyped `GetElem` of `Tensor`. These lemmas are
for `Idx lo hi` and `Int` only: a statement generic over `UntypedIndex` would also fire on `Fin`-indexed
tensors read at a raw `Nat` and change the simp behaviour of existing proofs. A tensor's own typed index
stays typed (the generic `getElem_ofFn`, `getElem_add`, … apply); the raw `Int` is the normal form of
every other access. `getElem_int_eq_getElem_idx` is not `simp`: no simp lemma goes from `getElem` back to a
typed accessor. -/

section Idx

variable {lo hi : Int}

/-- A raw `Int` index into a tensor over `Idx lo hi` is the `Idx` index with that value. -/
theorem getElem_int_eq_getElem_idx (xs : Tensor X (Idx lo hi)) (k : Int) (h : lo ≤ k ∧ k < hi) :
    xs[k]'h = xs[(⟨k, h.1, h.2⟩ : Idx lo hi)] :=
  rfl

@[simp]
theorem getElem_ofFn_int (f : Idx lo hi → X) (k : Int) (h : lo ≤ k ∧ k < hi) :
    (Tensor.ofFn f)[k]'h = f ⟨k, h.1, h.2⟩ := by
  rw [getElem_int_eq_getElem_idx, getElem_ofFn]

@[simp]
theorem getElem_replicate_int (x : X) (k : Int) (h : lo ≤ k ∧ k < hi) :
    (replicate (X := X) (I := Idx lo hi) x)[k]'h = x := by
  rw [getElem_int_eq_getElem_idx, getElem_replicate]

/-- Writing at a raw `Int` index and reading it back. -/
@[simp]
theorem getElem_setElem_int_eq (xs : Tensor X (Idx lo hi)) (k : Int) (v : X) (h : lo ≤ k ∧ k < hi) :
    (setElem xs k v h)[k]'h = v :=
  getElem_set_eq xs ⟨k, h.1, h.2⟩ v trivial

/-- Writing at a raw `Int` index and reading another one. -/
@[simp]
theorem getElem_setElem_int_ne (xs : Tensor X (Idx lo hi)) (k k' : Int) (v : X)
    (h : lo ≤ k ∧ k < hi) (h' : lo ≤ k' ∧ k' < hi) (hne : k ≠ k') :
    (setElem xs k v h)[k']'h' = xs[k']'h' :=
  getElem_set_ne xs ⟨k, h.1, h.2⟩ ⟨k', h'.1, h'.2⟩ v trivial trivial
    fun heq => hne (congrArg Idx.val heq)

/-! #### Other raw types into `Idx lo hi`

A raw `Nat`, `Int64` or `Int32` index is the raw `Int` index with the same value (`↑k`, `i.toInt`): the
domains are the same statement on the integer value. The lemmas above then finish. -/

/-- A raw `Nat` index into a tensor over `Idx lo hi` is the raw `Int` index `↑k`. -/
@[simp]
theorem getElem_nat_eq_getElem_int (xs : Tensor X (Idx lo hi)) (k : Nat) (h : lo ≤ (k : Int) ∧ (k : Int) < hi) :
    xs[k]'h = xs[(k : Int)]'h :=
  rfl

/-- A raw `Int64` index into a tensor over `Idx lo hi` is the raw `Int` index `i.toInt`. -/
@[simp]
theorem getElem_int64_eq_getElem_int (xs : Tensor X (Idx lo hi)) (i : Int64)
    (h : lo ≤ i.toInt ∧ i.toInt < hi) : xs[i]'h = xs[i.toInt]'h :=
  rfl

/-- A raw `Int32` index into a tensor over `Idx lo hi` is the raw `Int` index `i.toInt`. -/
@[simp]
theorem getElem_int32_eq_getElem_int (xs : Tensor X (Idx lo hi)) (i : Int32)
    (h : lo ≤ i.toInt ∧ i.toInt < hi) : xs[i]'h = xs[i.toInt]'h :=
  rfl

/-- An update at a raw `Nat` index of a tensor over `Idx lo hi` is the update at the raw `Int` `↑k`. -/
@[simp]
theorem setElem_nat_eq_setElem_int (xs : Tensor X (Idx lo hi)) (k : Nat) (v : X)
    (h : lo ≤ (k : Int) ∧ (k : Int) < hi) : setElem xs k v h = setElem xs (k : Int) v h :=
  rfl

/-- An update at a raw `Int64` index of a tensor over `Idx lo hi` is the update at the raw `Int` `i.toInt`. -/
@[simp]
theorem setElem_int64_eq_setElem_int (xs : Tensor X (Idx lo hi)) (i : Int64) (v : X)
    (h : lo ≤ i.toInt ∧ i.toInt < hi) : setElem xs i v h = setElem xs i.toInt v h :=
  rfl

/-- An update at a raw `Int32` index of a tensor over `Idx lo hi` is the update at the raw `Int` `i.toInt`. -/
@[simp]
theorem setElem_int32_eq_setElem_int (xs : Tensor X (Idx lo hi)) (i : Int32) (v : X)
    (h : lo ≤ i.toInt ∧ i.toInt < hi) : setElem xs i v h = setElem xs i.toInt v h :=
  rfl

end Idx

/-! ### Raw indices into `Tensor X (Fin n)`

The normal form of a raw index into a tensor over `Fin n` is a raw `Nat`: a raw `Int` is `k.toNat`, a raw
`Int64` or `Int32` is the `Int` `i.toInt`, a raw `USize` is `i.toNat`. As for `Idx`, the lemmas are stated for
`Fin n` and not generic over `UntypedIndex`; none goes from `getElem` back to a typed accessor. -/

section Fin

variable {n : Nat}

/-- A raw `Int` index into a tensor over `Fin n` is the raw `Nat` index `k.toNat`. -/
@[simp]
theorem getElem_int_eq_getElem_nat (xs : Tensor X (Fin n)) (k : Int) (h : 0 ≤ k ∧ k < n) :
    xs[k]'h = xs[k.toNat]'(by omega) :=
  rfl

/-- A raw `Int64` index into a tensor over `Fin n` is the raw `Int` index `i.toInt`. -/
@[simp]
theorem getElem_int64_eq_getElem_int_fin (xs : Tensor X (Fin n)) (i : Int64) (h : 0 ≤ i.toInt ∧ i.toInt < n) :
    xs[i]'h = xs[i.toInt]'h :=
  rfl

/-- A raw `Int32` index into a tensor over `Fin n` is the raw `Int` index `i.toInt`. -/
@[simp]
theorem getElem_int32_eq_getElem_int_fin (xs : Tensor X (Fin n)) (i : Int32) (h : 0 ≤ i.toInt ∧ i.toInt < n) :
    xs[i]'h = xs[i.toInt]'h :=
  rfl

/-- A raw `USize` index into a tensor over `Fin n` is the raw `Nat` index `i.toNat`. -/
@[simp]
theorem getElem_usize_eq_getElem_nat (xs : Tensor X (Fin n)) (i : USize) (h : i.toNat < n) :
    xs[i]'h = xs[i.toNat]'h :=
  rfl

/-- An update at a raw `Int` index of a tensor over `Fin n` is the update at the raw `Nat` `k.toNat`. -/
@[simp]
theorem setElem_int_eq_setElem_nat (xs : Tensor X (Fin n)) (k : Int) (v : X) (h : 0 ≤ k ∧ k < n) :
    setElem xs k v h = setElem xs k.toNat v (by omega) :=
  rfl

/-- An update at a raw `Int64` index of a tensor over `Fin n` is the update at the raw `Int` `i.toInt`. -/
@[simp]
theorem setElem_int64_eq_setElem_int_fin (xs : Tensor X (Fin n)) (i : Int64) (v : X)
    (h : 0 ≤ i.toInt ∧ i.toInt < n) : setElem xs i v h = setElem xs i.toInt v h :=
  rfl

/-- An update at a raw `Int32` index of a tensor over `Fin n` is the update at the raw `Int` `i.toInt`. -/
@[simp]
theorem setElem_int32_eq_setElem_int_fin (xs : Tensor X (Fin n)) (i : Int32) (v : X)
    (h : 0 ≤ i.toInt ∧ i.toInt < n) : setElem xs i v h = setElem xs i.toInt v h :=
  rfl

/-- An update at a raw `USize` index of a tensor over `Fin n` is the update at the raw `Nat` `i.toNat`. -/
@[simp]
theorem setElem_usize_eq_setElem_nat (xs : Tensor X (Fin n)) (i : USize) (v : X) (h : i.toNat < n) :
    setElem xs i v h = setElem xs i.toNat v h :=
  rfl

/-- A raw `Nat` index into a tensor over `Fin n` is the `Fin` index with that value; the `Nat` twin of
`getElem_int_eq_getElem_idx`, not `simp`. -/
theorem getElem_nat_eq_getElem_fin (xs : Tensor X (Fin n)) (k : Nat) (h : k < n) :
    xs[k]'h = xs[(⟨k, h⟩ : Fin n)] :=
  rfl

@[simp]
theorem getElem_ofFn_nat (f : Fin n → X) (k : Nat) (h : k < n) : (Tensor.ofFn f)[k]'h = f ⟨k, h⟩ := by
  rw [getElem_nat_eq_getElem_fin, getElem_ofFn]

@[simp]
theorem getElem_replicate_nat (x : X) (k : Nat) (h : k < n) :
    (replicate (X := X) (I := Fin n) x)[k]'h = x := by
  rw [getElem_nat_eq_getElem_fin, getElem_replicate]

/-- Writing at a raw `Nat` index and reading it back. -/
@[simp]
theorem getElem_setElem_nat_eq (xs : Tensor X (Fin n)) (k : Nat) (v : X) (h : k < n) :
    (setElem xs k v h)[k]'h = v :=
  getElem_set_eq xs ⟨k, h⟩ v trivial

/-- Writing at a raw `Nat` index and reading another one. -/
@[simp]
theorem getElem_setElem_nat_ne (xs : Tensor X (Fin n)) (k k' : Nat) (v : X) (h : k < n) (h' : k' < n)
    (hne : k ≠ k') : (setElem xs k v h)[k']'h' = xs[k']'h' :=
  getElem_set_ne xs ⟨k, h⟩ ⟨k', h'⟩ v trivial trivial fun heq => hne (congrArg Fin.val heq)

/-- A raw `Nat` pair into a tensor over `Fin m × Fin n` is the typed pair with those values; not
`simp`, as `getElem_nat_eq_getElem_fin`. -/
theorem getElem_prod_nat_eq_getElem {m : Nat} (xs : Tensor X (Fin m × Fin n)) (i j : Nat)
    (h : i < m ∧ j < n) :
    xs[(i, j)]'h = xs[((⟨i, h.1⟩ : Fin m), (⟨j, h.2⟩ : Fin n))] :=
  rfl

/-- Writing at a raw `Nat` pair of a tensor over `Fin m × Fin n` is writing at the typed pair; the
`setElem` twin of `getElem_prod_nat_eq_getElem`. -/
theorem setElem_prod_nat_eq_setElem {m : Nat} (xs : Tensor X (Fin m × Fin n)) (i j : Nat) (v : X)
    (h : i < m ∧ j < n) :
    setElem xs (i, j) v h = setElem xs ((⟨i, h.1⟩ : Fin m), (⟨j, h.2⟩ : Fin n)) v trivial :=
  rfl

end Fin

/-! ### An `Idx` of other bounds as a raw index

`xs[i]` for `i : Idx lo hi` into a tensor over an index type `I` with raw `Int` indices (the instance
`Idx.instUntypedIndexIdx`) is the read at the raw `Int` `i.val`. A read at the tensor's own index type is the
direct instance, which these lemmas do not match. -/

/-- An entry at an `Idx` of other bounds is the entry at its value. -/
@[simp]
theorem _root_.NumLean.Idx.Lemmas.getElem_eq_getElem_val {lo hi : Int} {dom : Int → Prop} [UntypedIndex I Int dom]
    (xs : Tensor X I) (i : Idx lo hi) (h : dom i.val) :
    xs[i]'h = xs[(i : Int)]'h :=
  rfl

open NumLean.Idx.Lemmas

/-- An update at an `Idx` of other bounds is the update at its value. -/
@[simp]
theorem _root_.NumLean.Idx.Lemmas.setElem_eq_setElem_val {lo hi : Int} {dom : Int → Prop} [UntypedIndex I Int dom]
    (xs : Tensor X I) (i : Idx lo hi) (v : X) (h : dom i.val) :
    setElem xs i v h = setElem xs (i : Int) v h :=
  rfl

/-! ### An `Idx64` or `Idx32` as a raw index

`xs[i]` for `i : IdxOf α lo hi` (`Idx64 lo hi`, `Idx32 lo hi`) into a tensor over an index type `I` with raw
`α` indices (the instance `IdxOf.instUntypedIndex`) is the read at the raw value `i.val`; the lemmas of the raw
machine integers then take it to the normal form of `I` (raw `Int` for `Idx`, raw `Nat` for `Fin n`). -/

/-- An entry at an `IdxOf α lo hi` is the entry at its raw value. -/
@[simp]
theorem _root_.NumLean.IdxOf.Lemmas.getElem_eq_getElem_val {α : Type} {lo hi : Int} {dom' : α → Prop}
    [UntypedIndex (Idx lo hi) α dom'] {dom : α → Prop} [UntypedIndex I α dom]
    (xs : Tensor X I) (i : IdxOf α lo hi) (h : dom i.val) :
    xs[i]'h = xs[i.val]'h :=
  rfl

open NumLean.IdxOf.Lemmas

/-- An update at an `IdxOf α lo hi` is the update at its raw value. -/
@[simp]
theorem _root_.NumLean.IdxOf.Lemmas.setElem_eq_setElem_val {α : Type} {lo hi : Int} {dom' : α → Prop}
    [UntypedIndex (Idx lo hi) α dom'] {dom : α → Prop} [UntypedIndex I α dom]
    (xs : Tensor X I) (i : IdxOf α lo hi) (v : X) (h : dom i.val) :
    setElem xs i v h = setElem xs i.val v h :=
  rfl

/-! ### Reindexing -/

section Reindex

variable {J : Type w} {nJ : Nat}

@[simp] theorem data_reindex [IndexType J nJ] (x : Tensor X I) (h : nI = nJ) :
    (x.reindex (J := J) h).data = x.data := rfl

/-- The entry `j` of `x.reindex h` is the entry of `x` at the same flat position: `fromFin` of
`toFin j`, cast along `h : nI = nJ`. -/
theorem getElem_reindex [IndexType J nJ] (x : Tensor X I) (h : nI = nJ) (j : J) :
    (x.reindex (J := J) h)[j] = x[(IndexType.fromFin (Fin.cast h.symm (IndexType.toFin j)) : I)] := by
  simp only [getElem_eq_get, get]
  congr 1
  simp [offset, IndexType.toFin_fromFin]

/-- The entry `i` of a tensor reindexed from `Fin nI` is the entry `toFin i`. -/
theorem getElem_reindex_of_fin (y : Tensor X (Fin nI)) (i : I) :
    (y.reindex (I := Fin nI) (J := I) rfl)[i] = y[IndexType.toFin i] := rfl

/-- The entry `j` of `x` reindexed to `Fin nI` is the entry `fromFin j`. -/
theorem getElem_reindex_to_fin (x : Tensor X I) (j : Fin nI) :
    (x.reindex (J := Fin nI) rfl)[j] = x[(IndexType.fromFin j : I)] :=
  getElem_reindex x rfl j

/-- Entry `k` of a vector reindexed along `h : m = n` is entry `k` of the vector. -/
theorem getElem_nat_reindex {m n : Nat} (t : Tensor X (Fin m)) (h : m = n) (k : Nat)
    (hk : k < n) : (t.reindex (J := Fin n) h)[k]'hk = t[k]'(h ▸ hk) :=
  rfl

end Reindex

end Tensor.Lemmas

end NumLean
