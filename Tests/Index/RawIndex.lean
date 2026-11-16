module

public import NumLean
public meta import NumLean

@[expose] public section

/-!
Raw indices into tensors (`UntypedIndex idx idx' dom`, the raw type `idx'` an input), with no bound proofs in
the bodies: `x[0]` and `x[k]` on a `Fin` tensor, numerals whose type is a metavariable when `GetElem` is
elaborated, products with raw and typed components, raw `Int` on a tensor over `Idx lo hi`, the slice
notation, and the check that the reflexive instance does not match a raw type.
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


end NumLean.Tests.RawIndex
