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
example (j : Idx 0 n) (h : i.rev = j.rev) : i = j := Idx.Lemmas.rev_injective h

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
  simp only [Idx.Lemmas.hAdd_nat, Nat.cast_one]
example : (fun (i : Idx 0 n) => i - 1) = fun (i : Idx 0 n) => (i : Int) - 1 := by
  funext i
  simp only [Idx.Lemmas.hSub_nat, Nat.cast_one]
example : (HAdd.hAdd i k) = (i : Int) + k := by simp only [Idx.Lemmas.hAdd_int]
example : (HSub.hSub i k) = (i : Int) - k := by simp only [Idx.Lemmas.hSub_int]

end instances

/-! `Fintype` and the transfer of sums. -/

example : Fintype.card (Idx (-1) 3) = 4 := by decide
example : Fintype.card (Idx (-1) 3) = 4 := by rw [Idx.Lemmas.card_eq]; rfl
example : ∑ i : Idx (-1) 3, (i : Int) = 2 := by decide
example : ∑ i : Idx (-1) 3, (i : Int) = 2 := by
  refine (Idx.Lemmas.sum_val_eq_sum_Ico (-1) 3 (fun k => k)).trans ?_
  decide

section sums
variable (lo hi : Int) (n : Nat) (g : Int → Int) (f : Idx lo hi → Int) (h : Idx 0 n → Int)

example : Fintype.card (Idx lo hi) = (hi - lo).toNat := Idx.Lemmas.card_eq lo hi
example : Fintype.card (Idx 0 n) = n := by rw [Idx.Lemmas.card_eq]; simp
example : ∑ i : Idx lo hi, g i = ∑ k ∈ Finset.Ico lo hi, g k := Idx.Lemmas.sum_val_eq_sum_Ico lo hi g
example : ∑ i : Idx lo hi, f i =
    ∑ k ∈ Finset.Ico lo hi, if h : lo ≤ k ∧ k < hi then f ⟨k, h.1, h.2⟩ else 0 :=
  Idx.Lemmas.sum_eq_sum_Ico lo hi f
example : ∑ i : Idx 0 n, h i = ∑ k : Fin n, h k.toIdx := Idx.Lemmas.sum_eq_sum_fin h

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
example (x : ℝ^[Idx lo hi]) : x.sum = ∑ i : Idx lo hi, x[i] := Tensor.Lemmas.sum_eq_sum x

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

/-! ### Bounds of `Idx` arithmetic by `idx_bounds`, and indexing by an `Idx` of other bounds

The bounds below are found by `get_elem_tactic`, whose first rule is `idx_bounds`; no body has a proof
term. `x[i]` with `i : Idx 0 n` on a tensor indexed by `Idx (-1) (n + 1)` goes through
`Idx.instUntypedIndexIdx`, i.e. through `x[i.val]`. -/

section Stencil

/-- The three-point stencil on `ℝ`. -/
def stencil (n : Nat) (x : ℝ^[Idx (-1) (n + 1)]) : ℝ^[Idx 0 n] :=
  ⊞ i => x[i - 1] - 2 * x[i] + x[i + 1]

/-- The three-point stencil on `Float`. -/
def stencilFloat (n : Nat) (x : Float^[Idx (-1) (n + 1)]) : Float^[Idx 0 n] :=
  ⊞ i => x[i - 1] - 2 * x[i] + x[i + 1]

/-- A stencil along the first axis of a matrix: a raw first component, a typed second one. -/
def stencilRows (n m : Nat) (x : Float^[Idx (-1) (n + 1), Idx 0 m]) : Float^[Idx 0 n, Idx 0 m] :=
  ⊞ i j => x[i - 1, j] + x[i + 1, j]

/-- The reverse, as raw `Int` arithmetic and as `Idx.rev`. -/
def reverseRaw (n : Int) (x : Float^[Idx 0 n]) : Float^[Idx 0 n] := ⊞ i => x[n - 1 - i]
def reverseRev (n : Int) (x : Float^[Idx 0 n]) : Float^[Idx 0 n] := ⊞ i => x[i.rev]

/-- `Idx.ofInt (i + 1)` from a hypothesis on `i + 1`, with no proof. -/
example (n : Nat) (i : Idx 0 n) (h : (i : Int) + 1 < n) : Idx 0 n := Idx.ofInt (i + 1)

/-- A write at `i : Idx 0 n` into a tensor indexed by `Idx (-1) (n + 1)`. -/
example (n : Nat) (x : Float^[Idx (-1) (n + 1)]) (i : Idx 0 n) (v : Float) : Float^[Idx (-1) (n + 1)] :=
  setElem x i v

/-- An entry at an `Idx` of other bounds is the entry at its value. -/
example (n : Nat) (x : ℝ^[Idx (-1) (n + 1)]) (i : Idx 0 n) : x[i] = x[(i : Int)] := by simp

/-- A product with a typed component of other bounds elaborates: `i : Idx 0 n` is a raw index into `Idx (-1) (n + 1)`
through its value, and `j : Idx 0 m` is the tensor's own type. The raw first component does too. -/
example (n m : Nat) (x : Float^[Idx (-1) (n + 1), Idx 0 m]) (i : Idx 0 n) (j : Idx 0 m) : Float := by
  have : x[i, j] = x[(i : Int), j] := rfl
  exact x[i, j]

end Stencil

/-! #### `Idx.Lemmas.getElem_eq_getElem_val` does not capture the direct instance

At a tensor's own index type `Idx lo hi`, `x[i]` is the direct instance of `Tensor`: the simp lemma of the
generic instance does not rewrite it, and the entry lemmas of `Tensor` still fire. -/

section DirectInstance
variable (lo hi : Int) (i : Idx lo hi)

example (x y : ℝ^[Idx lo hi]) : (x + y)[i] = x[i] + y[i] := by simp
example (f : Idx lo hi → ℝ) : (Tensor.ofFn f)[i] = f i := by simp
example (x : ℝ^[Idx lo hi]) (c : ℝ) (h : x[i] = c) : x[i] = c := by
  fail_if_success simp only [Idx.Lemmas.getElem_eq_getElem_val]
  exact h
example (x : ℝ^[Idx lo hi]) (v : ℝ) : (setElem x i v)[i] = v := by simp

end DirectInstance

/-! #### `idx_bounds` fails at once without `Idx`, and runs before `tbounds`

The goal below is closed by `omega`; `idx_bounds` fails before calling it. On an `Idx` goal `tbounds`
fails after its `ring_nf at *; nlinarith` fallback (about 770 in the unit of `maxHeartbeats`);
`get_elem_tactic` proves it within 400, so `idx_bounds` is tried first. -/

/-- error: idx_bounds: neither the goal nor the context mentions `Idx` -/
#guard_msgs in
example (k n : Nat) (h : k < n) : k < n := by idx_bounds

set_option maxHeartbeats 400 in
example (n : Nat) (i : Idx 0 n) :
    -1 ≤ (HSub.hSub i (1 : Nat) : Int) ∧ (HSub.hSub i (1 : Nat) : Int) < (n : Int) + 1 := by
  get_elem_tactic

/-! ### The simp normal form of raw `Int` indices

A tensor's own typed index stays typed (the generic `getElem_ofFn`, `getElem_add`, … fire); a raw
`Int` index, and an `Idx` of other bounds (which `Idx.Lemmas.getElem_eq_getElem_val` turns into one), is the normal
form of every other access, with the lemmas `Tensor.Lemmas.getElem_ofFn_int`, `getElem_replicate_int`,
`getElem_setElem_int_eq` and `getElem_setElem_int_ne`. -/

section NormalForm
variable (lo hi : Int) (n : Nat)

example (f : Idx lo hi → ℝ) (i : Idx lo hi) : (⊞ i => f i)[i] = f i := by simp
example (f : Idx lo hi → ℝ) (k : Int) (h : lo ≤ k ∧ k < hi) :
    (⊞ i => f i)[k]'h = f ⟨k, h.1, h.2⟩ := by simp
example (f : Idx lo hi → Float) (k : Int) (h : lo ≤ k ∧ k < hi) :
    (⊞ i => f i)[k]'h = f ⟨k, h.1, h.2⟩ := by simp
example (c : ℝ) (k : Int) (h : lo ≤ k ∧ k < hi) : (Tensor.replicate (I := Idx lo hi) c)[k]'h = c := by
  simp

/-- A raw write and read at the same index, and at different indices. -/
example (x : ℝ^[Idx lo hi]) (k : Int) (v : ℝ) (h : lo ≤ k ∧ k < hi) : (setElem x k v h)[k]'h = v := by
  simp
example (x : ℝ^[Idx lo hi]) (k k' : Int) (v : ℝ) (h : lo ≤ k ∧ k < hi) (h' : lo ≤ k' ∧ k' < hi)
    (hne : k ≠ k') : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp [hne]

/-- The bridge to the typed accessor is `rfl`, and is not a simp lemma. -/
example (x : ℝ^[Idx lo hi]) (k : Int) (h : lo ≤ k ∧ k < hi) :
    x[k]'h = x[(⟨k, h.1, h.2⟩ : Idx lo hi)] := Tensor.Lemmas.getElem_int_eq_getElem_idx x k h

/-- The stencil at a typed `i` is the raw `Int` reads; no bound proof is written. -/
example (x : ℝ^[Idx (-1) (n + 1)]) (i : Idx 0 n) :
    (stencil n x)[i] = x[(i : Int) - 1] - 2 * x[(i : Int)] + x[(i : Int) + 1] := by
  simp [stencil]

/-- The typed `i` stays typed at the tensor's own index type. -/
example (x y : ℝ^[Idx lo hi]) (i : Idx lo hi) : (x + y)[i] = x[i] + y[i] := by simp

end NormalForm

end NumLean.Tests.Idx

