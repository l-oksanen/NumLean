/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
Raw indices into tensors (`UntypedIndex idx idx' dom`, the raw type `idx'` an input), with no bound proofs in
the bodies: `x[0]` and `x[k]` on a `Fin` tensor, numerals whose type is a metavariable when `GetElem` is
elaborated, products with raw and typed components, raw `Int` on a tensor over `Idx lo hi`, the slice
notation, the check that the reflexive instance does not match a raw type, the machine-integer indices
`Idx64 lo hi` and `Idx32 lo hi`, and the simp normal form of the raw indices.
-/

namespace NumLean.Tests.RawIndex

open NumLean

section Fin

variable (n : Nat) (x : Float^[n]) (k : Nat) (h : k < n)

/-- `x[0]` is the `Fin`/`Nat` instance, with the domain `0 < n`. -/
example (hn : 0 < n) : x[0] = @getElem _ Nat _ (fun _ i => i < n) _ x 0 hn := rfl

example (hn : 0 < n) : Float := x[0]

/-- A raw `Nat` read is the read at the `Fin`. -/
example : x[k]'h = x[(⟨k, h⟩ : Fin n)] := rfl

example (v : Float) : setElem x k v h = setElem x (⟨k, h⟩ : Fin n) v trivial := rfl

/-- Numeral expressions, whose type is a metavariable when `GetElem` is elaborated. -/
example (hn : 1 + 1 < n) : Float := x[1 + 1]
example (hn : 2 * k < n) : Float := x[2 * k]
example (hn : 2 < n) : x[1 + 1] = x[(⟨2, hn⟩ : Fin n)] := rfl

end Fin

section Product

variable {l b : Nat} (x : Float^[l, 2, b]) (i : Fin l) (j : Fin b)

/-- Typed components around a raw one. -/
example : Float := x[i, 0, j]
example : x[i, 0, j] = x[(i, (0 : Fin 2), j)] := rfl
example (k : Nat) (hk : k < l) : x[k, 1, j] = x[(⟨k, hk⟩ : Fin l), (1 : Fin 2), j] := rfl

end Product

section IntOnIdx

variable (n : Nat) (x : Float^[Idx (-1) n]) (k : Int)

example : Float := x[-1]
example (hk : -1 ≤ k ∧ k < n) : Float := x[k]
example (hk : -1 ≤ k ∧ k < n) : x[k] = x[(⟨k, hk.1, hk.2⟩ : Idx (-1) n)] := rfl

/-- `x[-1]` on an `Idx (-1) n` tensor is the `Int` read. -/
example : x[-1] = @getElem _ Int _ (fun _ i => -1 ≤ i ∧ i < n) _ x (-1) (by omega) := rfl

/-- A numeral on a tensor over `Idx 0 5` takes the `Nat` instance now. -/
example (x : Float^[Idx 0 5]) : x[3] = @getElem _ Nat _ (fun _ k => (0 : Int) ≤ k ∧ (k : Int) < 5) _ x 3 (by omega) := rfl

end IntOnIdx

section Machine

variable (m n : Nat)

-- Raw machine integers, `Int` and `Nat` into a `Fin` tensor and into an `Idx` tensor, no proof terms in reads.
section Int64
variable (i j : Int64) (hi : 0 ≤ i.toInt) (hi' : i.toInt < m) (hj : 0 ≤ j.toInt) (hj' : j.toInt < n)
example (A : Float^[m, n]) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]
example (A : Float^[m, n]) (v : Float) : Float^[m, n] := setElem A (i, j) v (by get_elem_tactic)
example (A : Float^[m, n]) : A[i, j] = A[(i.toInt, j.toInt)] := rfl
end Int64

section Int32
variable (i j : Int32) (hi : 0 ≤ i.toInt) (hi' : i.toInt < m) (hj : 0 ≤ j.toInt) (hj' : j.toInt < n)
example (A : Float^[m, n]) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]
example (A : Float^[m, n]) (v : Float) : Float^[m, n] := setElem A (i, j) v (by get_elem_tactic)
end Int32

section IntRaw
variable (i j : Int) (hi : 0 ≤ i) (hi' : i < m) (hj : 0 ≤ j) (hj' : j < n)
example (A : Float^[m, n]) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]
example (A : Float^[m, n]) (v : Float) : Float^[m, n] := setElem A (i, j) v (by get_elem_tactic)
end IntRaw

section USize
variable (i j : USize) (hi : i.toNat < m) (hj : j.toNat < n)
example (A : Float^[m, n]) : Float := A[i, j]
example (A : Float^[m, n]) (v : Float) : Float^[m, n] := setElem A (i, j) v (by get_elem_tactic)
end USize

section NatOnIdx
variable (i j : Nat) (hi : (i : Int) < m) (hj : (j : Int) < n)
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) (v : Float) : Float^[Idx 0 m, Idx 0 n] := setElem A (i, j) v (by get_elem_tactic)
end NatOnIdx

/-- Literals. -/
example (A : Float^[3, 4]) : Float := A[1, 2]
example (A : Float^[3, 4]) : Float := A[(1 : Int), 2]
example (A : Float^[Idx 0 3, Idx 0 4]) : Float := A[(1 : Int), 2]
example (hm : 1 < m) (hn : 2 < n) (A : Float^[m, n]) : Float := A[1, 2]
example (hm : 1 < m) (hn : 2 < n) (A : Float^[m, n]) : Float := A[(1 : Int), 2]

end Machine

section Slices

variable (n : Nat) (x : Float^[n]) (A : Float^[n, n]) (a b : Nat) (i : Fin n)

example (hab : a ≤ b) (hb : b ≤ n) : Tensor.InjectiveView Float (Fin (b - a)) (Fin n) := x[a:b]&
example : Tensor.InjectiveView Float (Fin n) (Fin n × Fin n) := A[:, i]&

end Slices

/-! ### An `Idx` of other bounds as a raw index (`Idx.instUntypedIndexIdx`)

`i : Idx 0 m` into a tensor over `Fin m` (through `Int`) or over an `Idx` of other bounds; a product with
a component of other bounds and one of the tensor's own type. The bounds come from `idx_bounds`, no body has
a proof. -/

section IdxRaw

variable (m n : Nat) (i : Idx 0 m) (j : Idx 0 n)

/-- (b) on `Float^[m, n]`: through the raw `Int` instance of `Fin`. -/
example (A : Float^[m, n]) : Float := A[i, j]
example (A : Float^[m, n]) : A[i, j] = A[(i : Int), (j : Int)] := rfl
example (A : Float^[m, n]) (v : Float) : Float^[m, n] := setElem A (i, j) v (by get_elem_tactic)
example (x : Float^[m]) : Float := x[i]

/-- (b) on `Float^[Idx 0 m, Idx 0 n]`: the direct instance (the same bounds), no bound proof. -/
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) : A[i, j] = A[(i, j)] := rfl

/-- A product with one component of other bounds and one of the tensor's own type. -/
example (A : Float^[Idx (-1) (m + 1), Idx 0 n]) : Float := A[i, j]
example (A : Float^[Idx 0 n, Idx (-1) (m + 1)]) : Float := A[j, i]
example (A : Float^[Idx (-1) (m + 1), Idx 0 n]) : A[i, j] = A[(i : Int), j] := rfl

/-- `setElem` at such indices. -/
example (A : Float^[Idx (-1) (m + 1), Idx 0 n]) (v : Float) : Float^[Idx (-1) (m + 1), Idx 0 n] :=
  setElem A (i, j) v (by get_elem_tactic)
example (x : Float^[Idx (-1) (m + 1)]) (v : Float) : Float^[Idx (-1) (m + 1)] := setElem x i v

/-- `simp` turns a read or an update at an `Idx` of other bounds into the raw `Int` one. -/
example (x : ℝ^[Idx (-1) (m + 1)]) : x[i] = x[(i : Int)] := by simp
example (x : ℝ^[m]) : x[i] = x[(i : Int)] := by simp
example (x : ℝ^[Idx (-1) (m + 1)]) (v : ℝ) : setElem x i v = setElem x (i : Int) v := by simp

/-- The same bounds keep the reflexive instance, with domain `True`: the proof for the second component of
`(i, j)` is `True.intro`, not a bound (a bound would be needed through `Idx.instUntypedIndexIdx`), and a read
at the tensor's own type has domain `True` altogether. -/
example (A : Float^[Idx (-1) (m + 1), Idx 0 n]) (h : -1 ≤ (i : Int) ∧ (i : Int) < m + 1) : Float :=
  A[i, j]'⟨h, trivial⟩
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]'trivial

end IdxRaw

/-! ### Machine-integer indices `Idx64 lo hi`, `Idx32 lo hi` (`IdxOf`)

(c) `A[i, j]` with `i : Idx64 0 m`, `j : Idx64 0 n` on a tensor over `Fin` and over `Idx`, through the raw
`Int64` instances (`IdxOf.instUntypedIndex`); the bounds come from `idx_bounds` (the field `mem` of a local),
no body has a proof. -/

section Machine64

variable (m n : Nat) (i : Idx64 0 m) (j : Idx64 0 n)

/-- (c) on `Float^[m, n]` and on `Float^[Idx 0 m, Idx 0 n]`. -/
example (A : Float^[m, n]) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]
example (x : Float^[m]) : Float := x[i]
example (x : Float^[Idx 0 m]) : Float := x[i]

/-- The read is the read at the raw `Int64` values, hence at their integers. -/
example (A : Float^[m, n]) : A[i, j] = A[i.val, j.val] := rfl
example (A : Float^[Idx 0 m, Idx 0 n]) : A[i, j] = A[i.val.toInt, j.val.toInt] := rfl

/-- `setElem` at such indices. -/
example (A : Float^[m, n]) (v : Float) : Float^[m, n] := setElem A (i, j) v (by get_elem_tactic)
example (x : Float^[Idx 0 m]) (v : Float) : Float^[Idx 0 m] := setElem x i v (by get_elem_tactic)

/-- An `Idx64` of other bounds: `i : Idx64 0 m` into `Float^[Idx (-1) (m + 1)]`. -/
example (x : Float^[Idx (-1) (m + 1)]) : Float := x[i]

/-- Mixed with a typed component and with a raw one. -/
example (A : Float^[Idx 0 m, Idx 0 n]) (j' : Idx 0 n) : Float := A[i, j']
example (A : Float^[m, n]) (hn : 0 < n) : Float := A[i, 0]

-- Goals print the type as `Idx64 0 ↑m`.
/-- info: i : Idx64 0 ↑m -/
#guard_msgs in
#check i

/-- info: fun lo hi => Idx32 lo hi : ℤ → ℤ → Type -/
#guard_msgs in
#check fun (lo hi : Int) => Idx32 lo hi

/-- `toIdx` names the index of `Idx 0 m`, with the integer value of `i`. -/
example : ((i.toIdx : Idx 0 m) : Int) = i.val.toInt := by simp
example (i' : Idx64 0 m) (h : i.toIdx = i'.toIdx) : i = i' := IdxOf.Lemmas.toIdx_injective h

/-- The constructor from an `Int64`, with the bound found by `get_elem_tactic`. -/
example (k : Int64) (hk : 0 ≤ k.toInt) (hk' : k.toInt < m) : Idx64 0 m := IdxOf.ofVal k
example (k : Int64) (hk : 0 ≤ k.toInt) (hk' : k.toInt < m) : (IdxOf.ofVal k : Idx64 0 m).val = k := rfl

/-- `simp` takes a read at an `Idx64` to the normal form of the tensor's index type: raw `Nat` for `Fin m`,
raw `Int` for `Idx 0 m`. -/
example (x : ℝ^[m]) : x[i] = x[i.val.toNatClampNeg]'(by have := i.mem; simp only [Int64.toNatClampNeg]; omega) := by
  simp
example (x : ℝ^[Idx 0 m]) : x[i] = x[i.val.toInt]'i.mem := by simp
example (f : Idx 0 m → ℝ) : (⊞ k => f k)[i] = f ⟨i.val.toInt, i.mem.1, i.mem.2⟩ := by simp
example (x : ℝ^[Idx 0 m]) (v : ℝ) : (setElem x i v (by get_elem_tactic))[i] = v := by simp

end Machine64

section Machine32

variable (m n : Nat) (i : Idx32 0 m) (j : Idx32 0 n)

/-- An `Idx32` read on both kinds of tensor. -/
example (A : Float^[m, n]) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) : Float := A[i, j]
example : ((i.toIdx : Idx 0 m) : Int) = i.val.toInt := by simp
example (i' : Idx32 0 m) (h : i.toIdx = i'.toIdx) : i = i' := IdxOf.Lemmas.toIdx_injective h

/-- info: i : Idx32 0 ↑m -/
#guard_msgs in
#check i

end Machine32

/-! ### Stencils with machine-integer arithmetic

`x[i + 1]`, `x[i - 1]` and `x[n.toInt64 - 1 - i]` with `i : Int64` (`Int32`): `idx_bounds` rewrites the `toInt`
of the machine arithmetic to integer arithmetic when the hypotheses exclude overflow. Following the owner's
decision on overflow, the bound of the size is a hypothesis of the signature (`n < 2^63`; for a tensor of size
`n + 2`, `n + 2 < 2^63`, since `i + 2` with `i < n` overflows when `n = 2^63 - 1`), and the bodies have no proof. -/

section MachineStencil

variable (n : Nat)

/-- The three-point stencil at an `Int64` index, on a tensor with ghost cells. -/
def stencilInt64 (x : Float^[Idx (-1) (n + 1)]) (i : Int64) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n)
    (hn : n < 2^63) : Float :=
  x[i - 1] - 2 * x[i] + x[i + 1]

/-- The forward stencil at an `Int64` index, on a tensor over `Fin (n + 2)`. -/
def forwardInt64 (x : Float^[n + 2]) (i : Int64) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n)
    (hn : n + 2 < 2^63) : Float :=
  x[i] - 2 * x[i + 1] + x[i + 2]

/-- The reverse read at an `Int64` index; the size enters the machine arithmetic as `n.toInt64`. -/
def reverseInt64 (x : Float^[n]) (i : Int64) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n) (hn : n < 2^63) :
    Float :=
  x[n.toInt64 - 1 - i]

/-- The reverse read with the size itself an `Int64`: no hypothesis on the size is needed. -/
def reverseInt64' (m : Int64) (x : Float^[Idx 0 m.toInt]) (i : Int64) (h0 : 0 ≤ i.toInt)
    (h1 : i.toInt < m.toInt) : Float :=
  x[m - 1 - i]

/-- The same at `Int32`, with `n < 2^31`. -/
def stencilInt32 (x : Float^[Idx (-1) (n + 1)]) (i : Int32) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n)
    (hn : n < 2^31) : Float :=
  x[i - 1] - 2 * x[i] + x[i + 1]

def forwardInt32 (x : Float^[n + 2]) (i : Int32) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n)
    (hn : n + 2 < 2^31) : Float :=
  x[i] - 2 * x[i + 1] + x[i + 2]

def reverseInt32 (x : Float^[n]) (i : Int32) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n) (hn : n < 2^31) :
    Float :=
  x[n.toInt32 - 1 - i]

/-- The three-point stencil at an `Idx64 0 n`: the bounds of `i` are its field `mem`. -/
def stencilIdx64 (x : Float^[Idx (-1) (n + 1)]) (i : Idx64 0 n) (hn : n < 2^63) : Float :=
  x[i.val - 1] - 2 * x[i] + x[i.val + 1]

/-- The reverse read at an `Idx64 0 n`. -/
def reverseIdx64 (x : Float^[n]) (i : Idx64 0 n) (hn : n < 2^63) : Float :=
  x[n.toInt64 - 1 - i.val]

-- Without the size hypothesis `x[i + 1]` is rejected: `i + 1` wraps around for `i.toInt = 2^63 - 1`. The
-- variables are unused because the failing elaboration is discarded.
set_option linter.unusedVariables false in
example (x : Float^[n + 1]) (i : Int64) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n) : True := by
  fail_if_success have : Float := x[i + 1]
  trivial

-- The bound goal of `x[i + 1]` at `Int64` is proved by `get_elem_tactic` within 1000 heartbeats (about 460
-- when measured).
set_option maxHeartbeats 1000 in
example (i : Int64) (h0 : 0 ≤ i.toInt) (h1 : i.toInt < n) (hn : n < 2^63) :
    0 ≤ (i + 1).toInt ∧ (i + 1).toInt < (n : Int) + 1 := by
  get_elem_tactic

end MachineStencil

/-! ### The reflexive instance does not match a raw type

A `Nat` read on a `Fin` tensor is the `Fin n`/`Nat` instance with the domain `k < n`, not the reflexive
`UntypedIndex (Fin n) (Fin n)` (which would need `k : Fin n`). -/

section Refl

variable (n : Nat) (x : Float^[n]) (k : Nat) (h : k < n)

example : x[k]'h = @getElem _ Nat _ (fun _ i => i < n) _ x k h := by with_reducible rfl

/-- The instance found for the raw `Nat` has the domain `k < n`. -/
example : (inferInstance : UntypedIndex (Fin n) Nat (· < n)) = instUntypedIndexFinNatLt := by
  with_reducible_and_instances rfl

end Refl

/-! ### Simp normal form of raw indices

For each raw type on a tensor over `Fin n` (normal form: raw `Nat`) and over `Idx lo hi` (normal form: raw `Int`):
reads of `⊞`, `Tensor.ofFn` and `replicate`, and a write read back at the same index and at another one. The
`hne` of a machine type is stated on the integer value, which is what the side condition becomes. -/

section NormalForm

/-! #### `Fin n` -/

section FinNat

variable (n : Nat) (f : Fin n → Float) (v : Float) (x : Float^[n]) (k k' : Nat) (h : k < n) (h' : k' < n) (hne : k ≠ k')

example : (⊞ i => f i)[k]'h = f ⟨k, h⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k, h⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Fin n) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp [hne]

end FinNat

section FinInt

variable (n : Nat) (f : Fin n → Float) (v : Float) (x : Float^[n]) (k k' : Int) (h : 0 ≤ k ∧ k < n) (h' : 0 ≤ k' ∧ k' < n) (hne : k ≠ k')

example : (⊞ i => f i)[k]'h = f ⟨k.toNat, by omega⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k.toNat, by omega⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Fin n) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp (disch := omega)

end FinInt

section FinInt64

variable (n : Nat) (f : Fin n → Float) (v : Float) (x : Float^[n]) (k k' : Int64) (h : 0 ≤ k.toInt ∧ k.toInt < n) (h' : 0 ≤ k'.toInt ∧ k'.toInt < n) (hne : k.toInt ≠ k'.toInt)

example : (⊞ i => f i)[k]'h = f ⟨k.toInt.toNat, by omega⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k.toInt.toNat, by omega⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Fin n) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp (disch := (simp only [Int64.toNatClampNeg]; omega))

end FinInt64

section FinInt32

variable (n : Nat) (f : Fin n → Float) (v : Float) (x : Float^[n]) (k k' : Int32) (h : 0 ≤ k.toInt ∧ k.toInt < n) (h' : 0 ≤ k'.toInt ∧ k'.toInt < n) (hne : k.toInt ≠ k'.toInt)

example : (⊞ i => f i)[k]'h = f ⟨k.toInt.toNat, by omega⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k.toInt.toNat, by omega⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Fin n) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp (disch := (simp only [Int32.toNatClampNeg]; omega))

end FinInt32

section FinUSize

variable (n : Nat) (f : Fin n → Float) (v : Float) (x : Float^[n]) (k k' : USize) (h : k.toNat < n) (h' : k'.toNat < n) (hne : k.toNat ≠ k'.toNat)

example : (⊞ i => f i)[k]'h = f ⟨k.toNat, h⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k.toNat, h⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Fin n) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp [hne]

end FinUSize

/-! #### `Idx lo hi` -/

section IdxNat

variable (lo hi : Int) (f : Idx lo hi → Float) (v : Float) (x : Float^[Idx lo hi]) (k k' : Nat) (h : lo ≤ (k : Int) ∧ (k : Int) < hi) (h' : lo ≤ (k' : Int) ∧ (k' : Int) < hi) (hne : k ≠ k')

example : (⊞ i => f i)[k]'h = f ⟨k, h.1, h.2⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k, h.1, h.2⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Idx lo hi) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp [hne]

end IdxNat

section IdxInt

variable (lo hi : Int) (f : Idx lo hi → Float) (v : Float) (x : Float^[Idx lo hi]) (k k' : Int) (h : lo ≤ k ∧ k < hi) (h' : lo ≤ k' ∧ k' < hi) (hne : k ≠ k')

example : (⊞ i => f i)[k]'h = f ⟨k, h.1, h.2⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k, h.1, h.2⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Idx lo hi) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp [hne]

end IdxInt

section IdxInt64

variable (lo hi : Int) (f : Idx lo hi → Float) (v : Float) (x : Float^[Idx lo hi]) (k k' : Int64) (h : lo ≤ k.toInt ∧ k.toInt < hi) (h' : lo ≤ k'.toInt ∧ k'.toInt < hi) (hne : k.toInt ≠ k'.toInt)

example : (⊞ i => f i)[k]'h = f ⟨k.toInt, h.1, h.2⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k.toInt, h.1, h.2⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Idx lo hi) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp [hne]

end IdxInt64

section IdxInt32

variable (lo hi : Int) (f : Idx lo hi → Float) (v : Float) (x : Float^[Idx lo hi]) (k k' : Int32) (h : lo ≤ k.toInt ∧ k.toInt < hi) (h' : lo ≤ k'.toInt ∧ k'.toInt < hi) (hne : k.toInt ≠ k'.toInt)

example : (⊞ i => f i)[k]'h = f ⟨k.toInt, h.1, h.2⟩ := by simp
example : (Tensor.ofFn f)[k]'h = f ⟨k.toInt, h.1, h.2⟩ := by simp
example : (Tensor.replicate (X := Float) (I := Idx lo hi) v)[k]'h = v := by simp
example : (setElem x k v h)[k]'h = v := by simp
example : (setElem x k v h)[k']'h' = x[k']'h' := by
  simp [hne]

end IdxInt32

end NormalForm


/-! ### Arithmetic on `Idx64` and the typed shifts

`i + k` and `i - k` for `i : Idx64 lo hi` are raw `Int64` (`k : Nat` or `k : Int64`); the bounds of the reads
come from `idx_bounds` and a size hypothesis in the signature, no body has a proof. -/

section IdxArithmetic

variable (n : Nat)

/-- The three-point stencil with `Idx64` indices, written with the arithmetic of the index. -/
def stencilIdx64Arith (x : Float^[Idx (-1) (n + 1)]) (i : Idx64 0 n) (hn : n < 2^63) : Float :=
  x[i - 1] - 2 * x[i] + x[i + 1]

/-- The same with `Idx32` indices. -/
def stencilIdx32Arith (x : Float^[Idx (-1) (n + 1)]) (i : Idx32 0 n) (hn : n < 2^31) : Float :=
  x[i - 1] - 2 * x[i] + x[i + 1]

/-- The reverse, as machine arithmetic and as `rev64`, on both kinds of tensor. -/
def reverseIdx64Arith (x : Float^[n]) (i : Idx64 0 n) (hn : n < 2^63) : Float :=
  x[n.toInt64 - 1 - i]

def reverseIdx64ArithIdx (x : Float^[Idx 0 n]) (i : Idx64 0 n) (hn : n < 2^63) : Float :=
  x[n.toInt64 - 1 - i]

def reverseRev64 (x : Float^[n]) (i : Idx64 0 n) (hn : n < 2^63) : Float :=
  x[i.rev64]

def reverseRev64Idx (x : Float^[Idx 0 n]) (i : Idx64 0 n) (hn : n < 2^63) : Float :=
  x[i.rev64]

def reverseRev32 (x : Float^[n]) (i : Idx32 0 n) (hn : n < 2^31) : Float :=
  x[i.rev32]

variable (i : Idx64 0 n) (j : Idx32 0 n)

-- `i + 1` for `i : Idx64 0 n` is an `Int64`, and `j + 1` an `Int32`.
/-- info: i + 1 : Int64 -/
#guard_msgs in
#check i + 1

/-- info: i - 1 : Int64 -/
#guard_msgs in
#check i - 1

/-- info: j + 1 : Int32 -/
#guard_msgs in
#check j + 1

example : i + 1 = i.val + (1 : Nat).toInt64 := rfl
example (k : Int64) : i + k = i.val + k := rfl

/-- The commutation of the shifts with `toIdx`. -/
example (k : Int64) (h : -2^63 ≤ 0 + k.toInt ∧ (n : Int) + k.toInt ≤ 2^63) :
    (i.addInt64 k h).toIdx = i.toIdx.addInt k.toInt :=
  IdxOf.Lemmas.toIdx_addInt64 i k h

example (k : Int64) (h : -2^63 ≤ 0 - k.toInt ∧ (n : Int) - k.toInt ≤ 2^63) :
    (i.subInt64 k h).toIdx = i.toIdx.subInt k.toInt :=
  IdxOf.Lemmas.toIdx_subInt64 i k h

example (h : -2^63 ≤ 0 ∧ (n : Int) ≤ 2^63) : (i.rev64 h).toIdx = i.toIdx.rev :=
  IdxOf.Lemmas.toIdx_rev64 i h

example (k : Int32) (h : -2^31 ≤ 0 + k.toInt ∧ (n : Int) + k.toInt ≤ 2^31) :
    (j.addInt32 k h).toIdx = j.toIdx.addInt k.toInt :=
  IdxOf.Lemmas.toIdx_addInt32 j k h

example (k : Int32) (h : -2^31 ≤ 0 - k.toInt ∧ (n : Int) - k.toInt ≤ 2^31) :
    (j.subInt32 k h).toIdx = j.toIdx.subInt k.toInt :=
  IdxOf.Lemmas.toIdx_subInt32 j k h

example (h : -2^31 ≤ 0 ∧ (n : Int) ≤ 2^31) : (j.rev32 h).toIdx = j.toIdx.rev :=
  IdxOf.Lemmas.toIdx_rev32 j h

/-- The shifts with the bound found by the tactic from `n < 2^63`. -/
example (hn : n < 2^63) : (i.addInt64 1).toIdx = i.toIdx.addInt (1 : Int64).toInt :=
  IdxOf.Lemmas.toIdx_addInt64 i 1 (by get_elem_tactic)

end IdxArithmetic

/-! ### The indexing styles side by side

`A[i, j]` on `A : Float^[m, n]` and on `A : Float^[Idx 0 m, Idx 0 n]` with (a) raw `Int64` indices and
hypotheses, (b) `i : Idx 0 m`, `j : Idx 0 n`, (c) `i : Idx64 0 m`, `j : Idx64 0 n`, (d) `Nat` and `Int`
literals. No body has a proof term. The sections above have the other raw types, `setElem`, the simp normal
form and the stencils (`stencilInt64`, `forwardInt64`, `reverseInt64`, `stencilIdx64`, `reverseIdx64` and the
`Int32` versions in `MachineStencil`, `IdxArithmetic`). -/

section ExitCriterion

variable (m n : Nat)

/-- (a) -/
example (A : Float^[m, n]) (i j : Int64) (h₀ : 0 ≤ i.toInt) (h₁ : i.toInt < m) (h₂ : 0 ≤ j.toInt)
    (h₃ : j.toInt < n) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) (i j : Int64) (h₀ : 0 ≤ i.toInt) (h₁ : i.toInt < m)
    (h₂ : 0 ≤ j.toInt) (h₃ : j.toInt < n) : Float := A[i, j]

/-- (b) -/
example (A : Float^[m, n]) (i : Idx 0 m) (j : Idx 0 n) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) (i : Idx 0 m) (j : Idx 0 n) : Float := A[i, j]

/-- (c) -/
example (A : Float^[m, n]) (i : Idx64 0 m) (j : Idx64 0 n) : Float := A[i, j]
example (A : Float^[Idx 0 m, Idx 0 n]) (i : Idx64 0 m) (j : Idx64 0 n) : Float := A[i, j]

/-- (d) `Nat` literals (on an `Idx` tensor too, through the raw `Nat` instance) and `Int` literals. -/
example (A : Float^[3, 4]) : Float := A[1, 2]
example (A : Float^[Idx 0 3, Idx 0 4]) : Float := A[1, 2]
example (A : Float^[3, 4]) : Float := A[(1 : Int), 2]
example (A : Float^[Idx 0 3, Idx 0 4]) : Float := A[(1 : Int), 2]
example (A : Float^[m, n]) (hm : 1 < m) (hn : 2 < n) : Float := A[1, 2]
example (A : Float^[Idx 0 m, Idx 0 n]) (hm : 1 < m) (hn : 2 < n) : Float := A[1, 2]
example (A : Float^[m, n]) (hm : 1 < m) (hn : 2 < n) : Float := A[(1 : Int), 2]
example (A : Float^[Idx 0 m, Idx 0 n]) (hm : 1 < m) (hn : 2 < n) : Float := A[(1 : Int), 2]

end ExitCriterion

end NumLean.Tests.RawIndex
