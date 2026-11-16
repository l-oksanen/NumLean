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

end NumLean.Tests.Idx
