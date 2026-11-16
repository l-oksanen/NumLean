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

/-- A numeral on a tensor over `Idx 0 5` defaults to `Nat`, for which `Idx` has no instance yet (it is the same
before and after making the raw type an input; the `Nat` instance is added next): it is pinned here and
becomes a positive test with it. The `Int` numeral works. -/
example (x : Float^[Idx 0 5]) : Float := by
  fail_if_success exact x[3]
  exact x[(3 : Int)]

end IntOnIdx

section Slices

variable (n : Nat) (x : Float^[n]) (A : Float^[n, n]) (a b : Nat) (i : Fin n)

example (hab : a ≤ b) (hb : b ≤ n) : Tensor.InjectiveView Float (Fin (b - a)) (Fin n) := x[a:b]&
example : Tensor.InjectiveView Float (Fin n) (Fin n × Fin n) := A[:, i]&

end Slices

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

end NumLean.Tests.RawIndex
