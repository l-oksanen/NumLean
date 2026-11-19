module

public import NumLean.Index.IdxMachine
public import NumLean.Index.Instances.Idx
public import NumLean.Index.Instances.UntypedIndex
public import NumLean.Tensor.Convert
public import NumLean.Tensor.Internal.Flat

/-!
# Lemmas and routine instances of `Tensor`

The simp lemmas that unfold `head`, `last`, `getElem` and the `Inhabited`, `LawfulSetElem` and
`ToString` instances of `Tensor`; the `Nat`- and `Fin`-index lemmas of `Tensor X (Fin n)`
(`getElem_nat_eq_getElem_toVector`, …); the raw `Int` index lemmas of `Tensor X (Idx lo hi)`
(`getElem_ofFn_int`, `getElem_replicate_int`, `getElem_setElem_int_eq`, `getElem_setElem_int_ne`, and the
non-simp bridge `getElem_int_eq_getElem_idx`), with the simp lemmas that turn a raw `Nat`, `Int64` or `Int32`
index into the raw `Int` one; the raw `Nat` index lemmas of `Tensor X (Fin n)` (`getElem_ofFn_nat`,
`getElem_replicate_nat`, `getElem_setElem_nat_eq`, `getElem_setElem_nat_ne`), with the simp lemmas that turn a
raw `Int`, `Int64`, `Int32` or `USize` index into the raw `Nat` one, and the bridges of a raw `Nat` pair of
`Tensor X (Fin m × Fin n)` to the typed pair (`getElem_prod_nat_eq_getElem`, `setElem_prod_nat_eq_setElem`); the reads and updates at an `Idx` of other bounds
(`Idx.getElem_eq_getElem_val`, `Idx.setElem_eq_setElem_val`) and at an `Idx64`/`Idx32` (`IdxOf.getElem_eq_getElem_val`,
`IdxOf.setElem_eq_setElem_val`); and the reindexing lemmas of `atLayout` (`atLayout_id`,
`sum_id_atLayout`).
-/

@[expose] public section

namespace NumLean

namespace Tensor

variable {X : Type u} {I : Type v}
    {Ks K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] [IndexType I nI]

@[simp] theorem head_eq_getElem {n : Nat} (x : Tensor X (Fin (n + 1))) : x.head = x[0] := rfl

@[simp] theorem last_eq_getElem {n : Nat} (x : Tensor X (Fin (n + 1))) : x.last = x[n] := rfl

set_option linter.unnecessarySimpa false in
instance : LawfulSetElem (Tensor X I) I where
  getElem_setElem_eq xs i v h := by
    simpa using getElem_set_eq xs i v h
  getElem_setElem_ne xs i j v hi hj hne := by
    simpa using getElem_set_ne xs i j v hi hj hne

instance [Inhabited X] : Inhabited (Tensor X I) where
  default := replicate default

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
    xs.atLayout m i = xs.toVector[(m i : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) :=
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
`FinHTuple.sum_fromFin` it turns the kernel laws of `TensorRingOps` at `Layout.id` into sums over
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
theorem _root_.NumLean.Idx.getElem_eq_getElem_val {lo hi : Int} {dom : Int → Prop} [UntypedIndex I Int dom]
    (xs : Tensor X I) (i : Idx lo hi) (h : dom i.val) :
    xs[i]'h = xs[(i : Int)]'h :=
  rfl

/-- An update at an `Idx` of other bounds is the update at its value. -/
@[simp]
theorem _root_.NumLean.Idx.setElem_eq_setElem_val {lo hi : Int} {dom : Int → Prop} [UntypedIndex I Int dom]
    (xs : Tensor X I) (i : Idx lo hi) (v : X) (h : dom i.val) :
    setElem xs i v h = setElem xs (i : Int) v h :=
  rfl

/-! ### An `Idx64` or `Idx32` as a raw index

`xs[i]` for `i : IdxOf α lo hi` (`Idx64 lo hi`, `Idx32 lo hi`) into a tensor over an index type `I` with raw
`α` indices (the instance `IdxOf.instUntypedIndex`) is the read at the raw value `i.val`; the lemmas of the raw
machine integers then take it to the normal form of `I` (raw `Int` for `Idx`, raw `Nat` for `Fin n`). -/

/-- An entry at an `IdxOf α lo hi` is the entry at its raw value. -/
@[simp]
theorem _root_.NumLean.IdxOf.getElem_eq_getElem_val {α : Type} {lo hi : Int} {dom' : α → Prop}
    [UntypedIndex (Idx lo hi) α dom'] {dom : α → Prop} [UntypedIndex I α dom]
    (xs : Tensor X I) (i : IdxOf α lo hi) (h : dom i.val) :
    xs[i]'h = xs[i.val]'h :=
  rfl

/-- An update at an `IdxOf α lo hi` is the update at its raw value. -/
@[simp]
theorem _root_.NumLean.IdxOf.setElem_eq_setElem_val {α : Type} {lo hi : Int} {dom' : α → Prop}
    [UntypedIndex (Idx lo hi) α dom'] {dom : α → Prop} [UntypedIndex I α dom]
    (xs : Tensor X I) (i : IdxOf α lo hi) (v : X) (h : dom i.val) :
    setElem xs i v h = setElem xs i.val v h :=
  rfl

open TensorIndexType in
instance {I nI r shape} [IndexType I nI] [TensorIndexType I nI r shape] [ToString X] :
    ToString (Tensor X I) where
  toString x := FinHTuple.printTensor shape (fun i => x[fromFinHTuple (I:=I) i])

end Tensor

end NumLean
