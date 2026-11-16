module

public import NumLean.Index.Instances.Idx
public import NumLean.Tensor.Convert
public import NumLean.Tensor.Internal.Flat

/-!
# Lemmas and routine instances of `Tensor`

The simp lemmas that unfold `head`, `last`, `getElem` and the `Inhabited`, `LawfulSetElem` and
`ToString` instances of `Tensor`; the `Nat`- and `Fin`-index lemmas of `Tensor X (Fin n)`
(`getElem_nat_eq_getElem_toVector`, …); the raw `Int` index lemmas of `Tensor X (Idx lo hi)`
(`getElem_ofFn_int`, `getElem_replicate_int`, `getElem_setElem_int_eq`, `getElem_setElem_int_ne`, and the
non-simp bridge `getElem_int_eq_getElem_idx`); the reads and updates at an `Idx` of other bounds
(`Idx.getElem_eq_getElem_val`, `Idx.setElem_eq_setElem_val`); and the reindexing lemmas of `atLayout` (`atLayout_id`,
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

end Idx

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

open TensorIndexType in
instance {I nI r shape} [IndexType I nI] [TensorIndexType I nI r shape] [ToString X] :
    ToString (Tensor X I) where
  toString x := FinHTuple.printTensor shape (fun i => x[fromFinHTuple (I:=I) i])

end Tensor

end NumLean
