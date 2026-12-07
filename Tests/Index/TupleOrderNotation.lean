/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.OrderLemmas
public import NumLean.Index.HTuple.Range
public import NumLean.Index.HTuple.RangeLemmas
public import NumLean.Tactic.GetTensorElemInit
public import NumLean.Index.Internal.RowMajor
public import NumLean.Index.Order

@[expose] public section

open NumLean

namespace Tests.TupleOrderNotation

open NumLean

example : (HTuple.leaf 0 : HTuple Nat .leaf) <ˡ HTuple.leaf 1 := by
  change ([0] : List Nat) < [1]
  decide

example : (HTuple.leaf 0 : HTuple Nat .leaf) ≤ˡ HTuple.leaf 0 := by
  left
  rfl

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) <ᶜ
    HTuple.prod (HTuple.leaf 0) (HTuple.leaf 2) := by
  change ([1, 0] : List Nat) < [2, 0]
  decide

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) ≤ᶜ
    HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) := by
  left
  rfl

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) <ₑ
    HTuple.prod (HTuple.leaf 1) (HTuple.leaf 2) := by
  simp

example : (HTuple.prod (HTuple.leaf 0) (HTuple.leaf 1) : HTuple Nat (HTuple.Profile.prod .leaf .leaf)) ≤ₑ
    HTuple.prod (HTuple.leaf 0) (HTuple.leaf 2) := by
  simp

/-! Instances generated for the scalar types by `Index/Order.lean`. -/

example : DecidableLT (ColexOrder UInt16) := inferInstance
example : DecidableLE (ElementwiseOrder Float) := inferInstance
example : LT (LexOrder Int8) := inferInstance
example : LinearOrder (LexOrder Int) := inferInstance
example : LinearOrder (ElementwiseOrder Nat) := inferInstance

example : (LexOrder.mk (3 : Int)) < LexOrder.mk 5 := by decide
example : (ColexOrder.mk (2 : UInt16)) ≤ ColexOrder.mk 2 := by decide
example (x y : LexOrder Nat) : x ≤ y ↔ x.val ≤ y.val := Iff.rfl
example (x y : ColexOrder Int) : x < y ↔ x.val < y.val := Iff.rfl

-- The colex notation `<ᶜ`/`≤ᶜ` does not clash with Mathlib's complement `sᶜ`.
example (s t : Set Nat) (h : s ⊆ t) : tᶜ ⊆ sᶜ := Set.compl_subset_compl.2 h
example (s : Set Nat) : sᶜᶜ = s := compl_compl s

end Tests.TupleOrderNotation
