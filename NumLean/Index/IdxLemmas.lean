module

public import NumLean.Index.Idx

/-!
# Lemmas about `Idx`

`Idx.val_injective`, `Idx.val_ofInt`, `Idx.le_iff_val_le`, `Idx.lt_iff_val_lt`, and the lemmas of the
equivalence with `Fin`: `Idx.val_toFin`, `Fin.val_toIdx`, `Idx.toFin_toIdx`, `Fin.toIdx_toFin`,
`Idx.equivFin_apply`, `Idx.equivFin_symm_apply`. The definitions are in `NumLean/Index/Idx.lean`.
-/

@[expose] public section

namespace NumLean

namespace Idx

variable {lo hi : Int}

theorem val_injective : Function.Injective (Idx.val : Idx lo hi → Int) :=
  fun _ _ h => Idx.ext h

@[simp]
theorem val_ofInt (k : Int) (h : lo ≤ k ∧ k < hi) : (Idx.ofInt k h : Idx lo hi).val = k := rfl

theorem le_iff_val_le (i j : Idx lo hi) : i ≤ j ↔ i.val ≤ j.val := Iff.rfl

theorem lt_iff_val_lt (i j : Idx lo hi) : i < j ↔ i.val < j.val := Iff.rfl

@[simp]
theorem val_toFin {n : Nat} (i : Idx 0 n) : ((Idx.toFin i : Fin n) : Nat) = i.val.toNat := rfl

/-! The left sides are written with `HAdd.hAdd`: with `+`, `binop%` would coerce `i` and the statement
would not mention the instance. -/

@[simp]
theorem hAdd_int (i : Idx lo hi) (k : Int) : (HAdd.hAdd i k : Int) = (i : Int) + k := rfl

@[simp]
theorem hSub_int (i : Idx lo hi) (k : Int) : (HSub.hSub i k : Int) = (i : Int) - k := rfl

@[simp]
theorem hAdd_nat (i : Idx lo hi) (k : Nat) : (HAdd.hAdd i k : Int) = (i : Int) + (k : Int) := rfl

@[simp]
theorem hSub_nat (i : Idx lo hi) (k : Nat) : (HSub.hSub i k : Int) = (i : Int) - (k : Int) := rfl

@[simp]
theorem val_addInt (i : Idx lo hi) (k : Int) : ((i.addInt k : Idx (lo + k) (hi + k)) : Int) = i + k :=
  rfl

@[simp]
theorem val_subInt (i : Idx lo hi) (k : Int) : ((i.subInt k : Idx (lo - k) (hi - k)) : Int) = i - k :=
  rfl

@[simp]
theorem val_rev (i : Idx lo hi) : (i.rev : Int) = lo + hi - 1 - i := rfl

@[simp]
theorem rev_rev (i : Idx lo hi) : i.rev.rev = i :=
  Idx.ext (by simp)

theorem rev_injective : Function.Injective (Idx.rev : Idx lo hi → Idx lo hi) :=
  Function.LeftInverse.injective rev_rev

end Idx

@[simp]
theorem _root_.Fin.val_toIdx {n : Nat} (i : Fin n) : (Fin.toIdx i : Idx 0 n).val = (i.val : Int) :=
  rfl

@[simp]
theorem Idx.toFin_toIdx {n : Nat} (i : Fin n) : Idx.toFin (Fin.toIdx i) = i :=
  (Idx.equivFin n).right_inv i

@[simp]
theorem _root_.Fin.toIdx_toFin {n : Nat} (i : Idx 0 n) : Fin.toIdx (Idx.toFin i) = i :=
  (Idx.equivFin n).left_inv i

@[simp]
theorem Idx.equivFin_apply {n : Nat} (i : Idx 0 n) : Idx.equivFin n i = Idx.toFin i := rfl

@[simp]
theorem Idx.equivFin_symm_apply {n : Nat} (i : Fin n) : (Idx.equivFin n).symm i = Fin.toIdx i := rfl

end NumLean
