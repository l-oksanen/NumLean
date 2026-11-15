module

public import NumLean.Tensor.Convert
public import NumLean.Tensor.Internal.Flat

/-!
# Lemmas and routine instances of `Tensor`

The simp lemmas that unfold `head`, `last`, `getElem` and the `Inhabited`, `LawfulSetElem` and
`ToString` instances of `Tensor`; the `Nat`- and `Fin`-index lemmas of `Tensor X (Fin n)`
(`getElem_nat_eq_getElem_toVector`, …); and the reindexing lemmas of `atLayout` (`atLayout_id`,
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

open TensorIndexType in
instance {I nI r shape} [IndexType I nI] [TensorIndexType I nI r shape] [ToString X] :
    ToString (Tensor X I) where
  toString x := FinHTuple.printTensor shape (fun i => x[fromFinHTuple (I:=I) i])

end Tensor

end NumLean
