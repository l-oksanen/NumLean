/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.TensorIndexTypeInstances

/-!
# Lemmas of `Index/TensorIndexTypeInstances.lean`

The theorems about the instances of `Index/TensorIndexTypeInstances.lean` that the instances do not need; among
them the sums over the indices of a shape (`FinHTuple.Lemmas.sum_fromFin`, `sum_range_numel`, `sum_ofIndex`).
-/

@[expose] public section

namespace NumLean

open Tensor

namespace TensorIndexType

open TensorIndexTypeOfRank

open NumLean.FinHTuple.Lemmas

/-- The row-major index of the tuple at flat position `k` is `k`. -/
@[simp] theorem _root_.NumLean.FinHTuple.Lemmas.rowMajorIndex_fromFin {r} (shape : HTuple Nat r)
    (k : Fin shape.numel) :
    (fromFin (I := FinHTuple shape) k).val.rowMajorIndex shape = k.val :=
  congrArg Fin.val (IndexType.toFin_fromFin (I := FinHTuple shape) k)

/-- The identity layout at a `Fin` index. -/
@[simp]
theorem _root_.NumLean.Tensor.Lemmas.layout_id_fromFin (N : Nat) (j : Fin (HTuple.numel (h(N) : HTuple Nat _))) :
    ((Tensor.Layout.id h(N) : Tensor.Layout h(N) h(N)) (fromFin (I := FinHTuple h(N)) j) : Nat) =
      j.val := by
  simp [fromFin, FinHTuple.equivFin]
  rfl

theorem finHTuple_fromFin_eq_equivFin_symm {r} {shape : HTuple Nat r} (i : Fin shape.numel) :
    (fromFin i : FinHTuple shape) = (FinHTuple.equivFin shape).symm i := rfl

/-- A sum over `Fin shape.numel` of a function of `fromFin j` is the sum over the tuples of `shape`
(the form in which the kernel laws sum over the entries of an operand). -/
theorem _root_.NumLean.FinHTuple.Lemmas.sum_fromFin {M : Type*} [AddCommMonoid M] {r}
    (shape : HTuple Nat r) (g : FinHTuple shape → M) :
    ∑ j : Fin shape.numel, g (fromFin j) = ∑ i : FinHTuple shape, g i :=
  Fintype.sum_equiv (FinHTuple.equivFin shape).symm _ _ fun _ => rfl

/-- **A sum over the row-major positions of a shape is the sum over its indices**: `g` at the position `k` is
`f` at the index `fromFin k`. -/
theorem _root_.NumLean.FinHTuple.Lemmas.sum_range_numel {M : Type*} [AddCommMonoid M] {r} (shape : HTuple Nat r)
    (g : Nat → M) (f : FinHTuple shape → M)
    (h : ∀ (k : Nat) (hk : k < shape.numel), g k = f (fromFin ⟨k, hk⟩)) :
    ∑ k ∈ Finset.range shape.numel, g k = ∑ t : FinHTuple shape, f t := by
  rw [Finset.sum_range, ← FinHTuple.Lemmas.sum_fromFin shape]
  exact Finset.sum_congr rfl fun k _ => h k.val k.isLt

/-- A sum over the leaf tuples `FinHTuple h(n)` is the sum over an index type `I` with `n` elements,
at `FinHTuple.ofIndex`. -/
theorem _root_.NumLean.FinHTuple.Lemmas.sum_ofIndex {M : Type*} [AddCommMonoid M] {I : Type*} {n : Nat}
    [IndexType I n] [Fintype I] (f : FinHTuple h(n) → M) :
    ∑ i : I, f (FinHTuple.ofIndex i) = ∑ k : FinHTuple h(n), f k :=
  Fintype.sum_equiv ((IndexType.equivFin (I := I)).trans (FinHTuple.equivFin h(n)).symm) _ _
    fun _ => rfl

end TensorIndexType

end NumLean
