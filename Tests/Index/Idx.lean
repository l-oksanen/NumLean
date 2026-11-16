module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
`Idx lo hi`: equality and order of concrete values, `toString`, `Idx.ofInt` with the bounds found
automatically, the round trips with `Fin`, and the check that the `DecidableEq` reached through
`LinearOrder` is the derived one.
-/

namespace NumLean.Tests.Idx

open NumLean

example : (Idx.ofInt 3 : Idx 0 5) = Idx.ofInt 3 := by decide
example : (Idx.ofInt 3 : Idx 0 5) ≠ Idx.ofInt 2 := by decide
example : (Idx.ofInt (-1) : Idx (-1) 4) < Idx.ofInt 0 := by decide
example : (Idx.ofInt 2 : Idx (-1) 4) ≤ Idx.ofInt 2 := by decide
example : ¬ ((Idx.ofInt 3 : Idx (-1) 4) ≤ Idx.ofInt 2) := by decide

example (i : Idx (-1) 4) : toString i = toString i.val := rfl

/-- info: "3" -/
#guard_msgs in
#eval toString (Idx.ofInt 3 : Idx 0 5)

/-- info: "-1" -/
#guard_msgs in
#eval toString (Idx.ofInt (-1) : Idx (-1) 4)

example : ((Idx.ofInt (-1) : Idx (-1) 4) : Int) = -1 := rfl

/-- Bounds found with no proof terms. -/
def three : Idx 0 5 := Idx.ofInt 3
def minusOne : Idx (-1) 4 := Idx.ofInt (-1)

/-- An index out of range is rejected. -/
example : True := by
  fail_if_success
    have : Idx 0 5 := Idx.ofInt 7
  trivial

example : True := by
  fail_if_success
    have : Idx 0 5 := Idx.ofInt (-1)
  trivial

example : Idx.toFin (Idx.ofInt 3 : Idx 0 5) = (3 : Fin 5) := by decide
example : Fin.toIdx (3 : Fin 5) = (Idx.ofInt 3 : Idx 0 5) := by decide

example (n : Nat) (i : Fin n) : Idx.toFin (Fin.toIdx i) = i := by simp
example (n : Nat) (i : Idx 0 n) : Fin.toIdx (Idx.toFin i) = i := by simp
example (n : Nat) (i : Idx 0 n) : (i.toFin : Nat) = i.val.toNat := by simp
example (n : Nat) (i : Fin n) : (Fin.toIdx i).val = i.val := by simp
example (n : Nat) (i : Fin n) : (Idx.equivFin n).symm i = Fin.toIdx i := by simp
example (n : Nat) (i : Idx 0 n) : Idx.equivFin n i = Idx.toFin i := by simp

/-- The `DecidableEq` reached through `LinearOrder` is the derived one. -/
example (lo hi : Int) :
    (LinearOrder.toDecidableEq : DecidableEq (Idx lo hi)) = (inferInstance : DecidableEq (Idx lo hi)) := by
  with_reducible_and_instances rfl

/-! Arithmetic. -/

example : (5 - 0 : Int).toNat = 5 := rfl

example (n : Nat) : (fun (i : Idx 0 n) => i + 1) = fun (i : Idx 0 n) => (i : Int) + 1 := rfl

section arith
variable (n : Nat) (i : Idx 0 n) (k : Int) (m : Nat)

example : Int := i + 1
example : Int := i - 1
example : Int := i + k
example : Int := i - k
example : Int := i + m
example : Int := (n : Int) - 1 - i
example : i + 1 = (i : Int) + 1 := by simp
example : i - m = (i : Int) - (m : Int) := by simp

example : Idx (0 + 1) (n + 1) := i.addInt 1
example : Idx (0 - 1) (n - 1) := i.subInt 1
example : (i.rev : Int) = n - 1 - i := by simp
example : i.rev.rev = i := by simp
example (j : Idx 0 n) (h : i.rev = j.rev) : i = j := Idx.rev_injective h

example (h : (i : Int) + 1 < n) : Idx 0 n := Idx.ofInt (i + 1) ⟨by have := i.lo_le; omega, h⟩
example (h : (i : Int) + 1 < n) : Idx 0 n := ⟨i + 1, by have := i.lo_le; omega, h⟩

end arith

/-! The unascribed sums elaborate to the raw instances. A numeral right operand has type `Nat` and the
`Nat` instance is used. With an `Int` variable on the right, `binop%` coerces `i` instead; the `Int`
instance is reached by writing `HAdd.hAdd i k`. -/

/-- info: fun n i => i + 1 : (n : ℕ) → Idx 0 ↑n → ℤ -/
#guard_msgs in
#check fun (n : Nat) => fun (i : Idx 0 n) => i + 1

/-- info: fun n i => i - 1 : (n : ℕ) → Idx 0 ↑n → ℤ -/
#guard_msgs in
#check fun (n : Nat) => fun (i : Idx 0 n) => i - 1

/-- info: fun n i k => i + k : (n : ℕ) → Idx 0 ↑n → ℤ → ℤ -/
#guard_msgs in
#check fun (n : Nat) => fun (i : Idx 0 n) (k : Int) => HAdd.hAdd i k

/-- info: fun n i k => i - k : (n : ℕ) → Idx 0 ↑n → ℤ → ℤ -/
#guard_msgs in
#check fun (n : Nat) => fun (i : Idx 0 n) (k : Int) => HSub.hSub i k

section instances
variable (n : Nat) (i : Idx 0 n) (k : Int)

example : (fun (i : Idx 0 n) => i + 1) = fun (i : Idx 0 n) => (HAdd.hAdd i (1 : Nat) : Int) := rfl
example : (fun (i : Idx 0 n) => i - 1) = fun (i : Idx 0 n) => (HSub.hSub i (1 : Nat) : Int) := rfl
example : (fun (i : Idx 0 n) (k : Int) => HAdd.hAdd i k) = fun (i : Idx 0 n) (k : Int) => (i : Int) + k :=
  rfl
example : (fun (i : Idx 0 n) (k : Int) => HSub.hSub i k) = fun (i : Idx 0 n) (k : Int) => (i : Int) - k :=
  rfl

/- The simp lemmas apply to the unascribed `i + 1`; they fail if the instance is removed. -/
example : (fun (i : Idx 0 n) => i + 1) = fun (i : Idx 0 n) => (i : Int) + 1 := by
  funext i
  simp only [Idx.hAdd_nat, Nat.cast_one]
example : (fun (i : Idx 0 n) => i - 1) = fun (i : Idx 0 n) => (i : Int) - 1 := by
  funext i
  simp only [Idx.hSub_nat, Nat.cast_one]
example : (HAdd.hAdd i k) = (i : Int) + k := by simp only [Idx.hAdd_int]
example : (HSub.hSub i k) = (i : Int) - k := by simp only [Idx.hSub_int]

end instances

/-! `Fintype` and the transfer of sums. -/

example : Fintype.card (Idx (-1) 3) = 4 := by decide
example : Fintype.card (Idx (-1) 3) = 4 := by rw [Idx.card_eq]; rfl
example : ∑ i : Idx (-1) 3, (i : Int) = 2 := by decide
example : ∑ i : Idx (-1) 3, (i : Int) = 2 := by
  refine (Idx.sum_val_eq_sum_Ico (-1) 3 (fun k => k)).trans ?_
  decide

section sums
variable (lo hi : Int) (n : Nat) (g : Int → Int) (f : Idx lo hi → Int) (h : Idx 0 n → Int)

example : Fintype.card (Idx lo hi) = (hi - lo).toNat := Idx.card_eq lo hi
example : Fintype.card (Idx 0 n) = n := by rw [Idx.card_eq]; simp
example : ∑ i : Idx lo hi, g i = ∑ k ∈ Finset.Ico lo hi, g k := Idx.sum_val_eq_sum_Ico lo hi g
example : ∑ i : Idx lo hi, f i =
    ∑ k ∈ Finset.Ico lo hi, if h : lo ≤ k ∧ k < hi then f ⟨k, h.1, h.2⟩ else 0 :=
  Idx.sum_eq_sum_Ico lo hi f
example : ∑ i : Idx 0 n, h i = ∑ k : Fin n, h k.toIdx := Idx.sum_eq_sum_fin h

end sums

end NumLean.Tests.Idx
