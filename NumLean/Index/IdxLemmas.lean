/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Int.Interval
public import NumLean.Index.Idx

/-!
# Lemmas about `Idx`

`Idx.Lemmas.val_injective`, `Idx.Lemmas.val_ofInt`, `Idx.Lemmas.le_iff_val_le`, `Idx.Lemmas.lt_iff_val_lt`, and the lemmas of the
equivalence with `Fin`: `Idx.Lemmas.val_toFin`, `Fin.val_toIdx`, `Idx.Lemmas.toFin_toIdx`, `Fin.toIdx_toFin`,
`Idx.Lemmas.equivFin_apply`, `Idx.Lemmas.equivFin_symm_apply`. The definitions are in `NumLean/Index/Idx.lean`.

The `Fintype (Idx lo hi)` instance is computed from `Finset.Ico lo hi` (`Idx.equivIco`); `Idx.Lemmas.card_eq` is
its cardinality, and `Idx.Lemmas.sum_val_eq_sum_Ico`, `Idx.Lemmas.sum_eq_sum_Ico`, `Idx.Lemmas.sum_eq_sum_fin` move sums over
`Idx lo hi` to `Finset.Ico lo hi` and to `Fin n`.
-/

@[expose] public section

namespace NumLean

namespace Idx

variable {lo hi : Int}

theorem Lemmas.val_injective : Function.Injective (Idx.val : Idx lo hi → Int) :=
  fun _ _ h => Idx.ext h

open NumLean.Idx.Lemmas

@[simp]
theorem Lemmas.val_ofInt (k : Int) (h : lo ≤ k ∧ k < hi) : (Idx.ofInt k h : Idx lo hi).val = k := rfl

theorem Lemmas.le_iff_val_le (i j : Idx lo hi) : i ≤ j ↔ i.val ≤ j.val := Iff.rfl

theorem Lemmas.lt_iff_val_lt (i j : Idx lo hi) : i < j ↔ i.val < j.val := Iff.rfl

@[simp]
theorem Lemmas.val_toFin {n : Nat} (i : Idx 0 n) : ((Idx.toFin i : Fin n) : Nat) = i.val.toNat := rfl

/-! The left sides are written with `HAdd.hAdd`: with `+`, `binop%` would coerce `i` and the statement
would not mention the instance. -/

@[simp]
theorem Lemmas.hAdd_int (i : Idx lo hi) (k : Int) : (HAdd.hAdd i k : Int) = (i : Int) + k := rfl

@[simp]
theorem Lemmas.hSub_int (i : Idx lo hi) (k : Int) : (HSub.hSub i k : Int) = (i : Int) - k := rfl

@[simp]
theorem Lemmas.hAdd_nat (i : Idx lo hi) (k : Nat) : (HAdd.hAdd i k : Int) = (i : Int) + (k : Int) := rfl

@[simp]
theorem Lemmas.hSub_nat (i : Idx lo hi) (k : Nat) : (HSub.hSub i k : Int) = (i : Int) - (k : Int) := rfl

@[simp]
theorem Lemmas.val_addInt (i : Idx lo hi) (k : Int) : ((i.addInt k : Idx (lo + k) (hi + k)) : Int) = i + k :=
  rfl

@[simp]
theorem Lemmas.val_subInt (i : Idx lo hi) (k : Int) : ((i.subInt k : Idx (lo - k) (hi - k)) : Int) = i - k :=
  rfl

@[simp]
theorem Lemmas.val_rev (i : Idx lo hi) : (i.rev : Int) = lo + hi - 1 - i := rfl

@[simp]
theorem Lemmas.rev_rev (i : Idx lo hi) : i.rev.rev = i :=
  Idx.ext (by simp)

theorem Lemmas.rev_injective : Function.Injective (Idx.rev : Idx lo hi → Idx lo hi) :=
  Function.LeftInverse.injective rev_rev

/-- `Idx lo hi` is the subtype of the integers of `Finset.Ico lo hi`. -/
def equivIco (lo hi : Int) : Idx lo hi ≃ {k : Int // k ∈ Finset.Ico lo hi} where
  toFun i := ⟨i.val, Finset.mem_Ico.2 ⟨i.lo_le, i.lt_hi⟩⟩
  invFun k := ⟨k.1, (Finset.mem_Ico.1 k.2).1, (Finset.mem_Ico.1 k.2).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- The elements of `Idx lo hi` are those of `Finset.Ico lo hi`. -/
instance instFintype (lo hi : Int) : Fintype (Idx lo hi) :=
  Fintype.ofEquiv _ (equivIco lo hi).symm

/-- The number of indices of `Idx lo hi` is `(hi - lo).toNat`. -/
theorem Lemmas.card_eq (lo hi : Int) : Fintype.card (Idx lo hi) = (hi - lo).toNat := by
  rw [Fintype.card_congr (equivIco lo hi), Fintype.card_coe, Int.card_Ico]

section Sum

variable {M : Type*} [AddCommMonoid M]

/-- A sum of a function of the value over `Idx lo hi` is the sum over `Finset.Ico lo hi`. -/
theorem Lemmas.sum_val_eq_sum_Ico (lo hi : Int) (g : Int → M) :
    ∑ i : Idx lo hi, g i = ∑ k ∈ Finset.Ico lo hi, g k := by
  rw [← Finset.sum_coe_sort (Finset.Ico lo hi) g]
  exact Fintype.sum_equiv (equivIco lo hi) _ _ fun _ => rfl

/-- A sum over `Idx lo hi` is the sum over `Finset.Ico lo hi` of the function where it is defined
and `0` outside (which does not occur). -/
theorem Lemmas.sum_eq_sum_Ico (lo hi : Int) (f : Idx lo hi → M) :
    ∑ i : Idx lo hi, f i =
      ∑ k ∈ Finset.Ico lo hi, if h : lo ≤ k ∧ k < hi then f ⟨k, h.1, h.2⟩ else 0 := by
  rw [← Finset.sum_coe_sort (Finset.Ico lo hi)]
  refine Fintype.sum_equiv (equivIco lo hi) _ _ fun i => ?_
  have h : lo ≤ i.val ∧ i.val < hi := ⟨i.lo_le, i.lt_hi⟩
  simp [equivIco, h]

/-- A sum over `Idx 0 n` is the sum over `Fin n`. -/
theorem Lemmas.sum_eq_sum_fin {n : Nat} (f : Idx 0 n → M) :
    ∑ i : Idx 0 n, f i = ∑ k : Fin n, f k.toIdx :=
  (Equiv.sum_comp (Idx.equivFin n).symm f).symm

end Sum

end Idx

@[simp]
theorem _root_.Fin.val_toIdx {n : Nat} (i : Fin n) : (Fin.toIdx i : Idx 0 n).val = (i.val : Int) :=
  rfl

@[simp]
theorem Idx.Lemmas.toFin_toIdx {n : Nat} (i : Fin n) : Idx.toFin (Fin.toIdx i) = i :=
  (Idx.equivFin n).right_inv i

open NumLean.Idx.Lemmas

@[simp]
theorem _root_.Fin.toIdx_toFin {n : Nat} (i : Idx 0 n) : Fin.toIdx (Idx.toFin i) = i :=
  (Idx.equivFin n).left_inv i

@[simp]
theorem Idx.Lemmas.equivFin_apply {n : Nat} (i : Idx 0 n) : Idx.equivFin n i = Idx.toFin i := rfl

@[simp]
theorem Idx.Lemmas.equivFin_symm_apply {n : Nat} (i : Fin n) : (Idx.equivFin n).symm i = Fin.toIdx i := rfl

end NumLean
