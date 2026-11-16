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

/-! ### `Idx lo hi` as a tensor index type

The length of `Float^[Idx lo hi]` is the single generic `(hi - lo).toNat`; instance search and `simp` reduce
it for numeral bounds and for `Idx 0 ↑n`, so no dedicated instance and no simp lemma on the length exist. -/

example : HasFlatRepr (Float^[Idx 0 5]) (Buffer Float) 5 := inferInstance
example : HasFlatRepr (Float^[Idx (-1) 4]) (Buffer Float) 5 := inferInstance
example (n : Nat) : HasFlatRepr (Float^[Idx 0 n]) (Buffer Float) n := inferInstance
example (n m : Nat) : HasFlatRepr (Float^[Idx 0 n, Idx 0 m]) (Buffer Float) (n * m) := inferInstance
example (n m : Nat) :
    HasFlatRepr (Float^[Idx (-1) (n + 1), Idx 0 m]) (Buffer Float) (((n : Int) + 1 - -1).toNat * m) :=
  inferInstance

example (n : Nat) (x : Float^[Idx 0 n]) : Vector Float n := x.toVector

/-! #### `simp` at `Idx` index types, for the generic length -/

section SimpEntries
variable (n m : Nat)

example (f : Idx 0 n → Float) (i : Idx 0 n) : (Tensor.ofFn f)[i] = f i := by simp
example (f : Idx 0 5 → Float) (i : Idx 0 5) : (Tensor.ofFn f)[i] = f i := by simp
example (f : Idx (-1) 4 → ℝ) (i : Idx (-1) 4) : (Tensor.ofFn f)[i] = f i := by simp
example (f : Idx 0 n → ℝ) (i : Idx 0 n) : (Tensor.ofFn f)[i] = f i := by simp

example (x y : ℝ^[Idx 0 n]) (i : Idx 0 n) : (x + y)[i] = x[i] + y[i] := by simp
example (x y : ℝ^[Idx 0 5]) (i : Idx 0 5) : (x + y)[i] = x[i] + y[i] := by simp
example (x y : ℝ^[Idx (-1) 4]) (i : Idx (-1) 4) : (x + y)[i] = x[i] + y[i] := by simp
/-- Floats have no exact element-wise law (no `LawfulRingOps`); the operations elaborate. -/
example (x y : Float^[Idx 0 n]) : Float^[Idx 0 n] := x + y

/-- Entries of a nested tensor (the `flatLength` scenario). -/
example (f : Idx 0 m → ℝ^[Idx 0 n]) (i : Idx 0 m) :
    (Tensor.ofFn f : Tensor (ℝ^[Idx 0 n]) (Idx 0 m))[i] = f i := by simp
example (f : Idx 0 m → ℝ^[Idx 0 n]) (i : Idx 0 m) (j : Idx 0 n) :
    (Tensor.ofFn f : Tensor (ℝ^[Idx 0 n]) (Idx 0 m))[i][j] = (f i)[j] := by simp
example (f : Idx (-1) 4 → ℝ^[Idx 0 3]) (i : Idx (-1) 4) (j : Idx 0 3) :
    (Tensor.ofFn f : Tensor (ℝ^[Idx 0 3]) (Idx (-1) 4))[i][j] = (f i)[j] := by simp

end SimpEntries

/-! #### The tensor API at `Idx` -/

section TensorAPI
variable (n : Nat) (lo hi : Int)

example : ℝ^[Idx lo hi] = Tensor ℝ (Idx lo hi) := rfl
example (m : Nat) : ℝ^[Idx (-1) (n + 1), Idx 0 m] = Tensor ℝ (Idx (-1) (n + 1) × Idx 0 m) := rfl

/-- Construction, typed entries. -/
example (f : Idx lo hi → ℝ) (i : Idx lo hi) : (⊞ i => f i)[i] = f i := by simp
example (f : Idx 0 n → Float) (i : Idx 0 n) : (⊞ i => f i)[i] = f i := by simp

/-- Element-wise algebra. -/
example (x y : ℝ^[Idx lo hi]) (i : Idx lo hi) : (x + y)[i] = x[i] + y[i] := by simp
example (a : ℝ) (x : ℝ^[Idx lo hi]) (i : Idx lo hi) : (a • x)[i] = a * x[i] := by simp
example (a : Float) (x : Float^[Idx 0 n]) : Float^[Idx 0 n] := a • x

/-- `set` and `setElem`. -/
example (x : Float^[Idx lo hi]) (i : Idx lo hi) (v : Float) : Float^[Idx lo hi] := x.set i v
example (x : Float^[Idx lo hi]) (i : Idx lo hi) (v : Float) : (setElem x i v (by trivial))[i] = v := by simp
example (x : ℝ^[Idx lo hi]) (i : Idx lo hi) (v : ℝ) : (setElem x i v (by trivial))[i] = v := by simp

/-- The sum of a tensor. -/
example (x : ℝ^[Idx lo hi]) : x.sum = ∑ i : Idx lo hi, x[i] := Tensor.sum_eq_sum x

/-- `IndexType.sum_fromFin` at `Idx lo hi`. -/
example (f : Idx lo hi → ℝ) : ∑ k : Fin (hi - lo).toNat, f (fromFin k) = ∑ i : Idx lo hi, f i :=
  IndexType.sum_fromFin f

/-- `IndexType.toFin` is the `Fintype` instance's parent. -/
example : (IndexType.toFintype : Fintype (Idx lo hi)) = (inferInstance : Fintype (Idx lo hi)) := by
  with_reducible_and_instances rfl

/-- The values of the conversions. -/
example (k : Fin (hi - lo).toNat) : ((IndexType.fromFin k : Idx lo hi) : Int) = lo + k := by simp
example (i : Idx lo hi) : ((IndexType.toFin i : Fin (hi - lo).toNat) : Nat) = (i.val - lo).toNat := by simp

end TensorAPI

/-! #### Raw `Int` indices -/

section RawIndex
variable (n : Nat) (k : Int) (x : Float^[Idx 0 n]) (y : Float^[Idx (-1) n])

example (h0 : 0 ≤ k) (h1 : k < n) : Float := x[k]
example (h0 : -1 ≤ k) (h1 : k < n) : Float := y[k]
example (h0 : 0 ≤ k) (h1 : k < n) (v : Float) : Float^[Idx 0 n] := setElem x k v ⟨h0, h1⟩

/-- `x[-1]` is accepted when the lower bound is `-1`, with `n` symbolic. -/
example : Float := y[-1]

/-- `x[-1]` is rejected when the lower bound is `0`. -/
example : True := by
  fail_if_success
    have : Float := x[-1]
  trivial

end RawIndex

end NumLean.Tests.Idx

