/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.Order
public import Mathlib.Order.Prod.Lex.Basic

/-!
# Lemmas of the orders on products

The theorems about the instances of `Index/Order.lean` that its definitions do not need.
-/

@[expose] public section

namespace NumLean

namespace Prod

variable {α : Type u} {β : Type v}

@[simp, grind =]
theorem elementwiseLT_mk [LT (ElementwiseOrder α)] [LT (ElementwiseOrder β)]
    {a c : α} {b d : β} :
    (((a, b) : α × β) <ₑ (c, d)) ↔ a <ₑ c ∧ b <ₑ d := Iff.rfl

@[simp, grind =]
theorem elementwiseLE_mk [LE (ElementwiseOrder α)] [LE (ElementwiseOrder β)]
    {a c : α} {b d : β} :
    (((a, b) : α × β) ≤ₑ (c, d)) ↔ a ≤ₑ c ∧ b ≤ₑ d := Iff.rfl

@[simp, grind =]
theorem lexLT_mk [LT (LexOrder α)] [LT (LexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) <ˡ (c, d)) ↔ a <ˡ c ∨ (a = c ∧ b <ˡ d) := Iff.rfl

@[simp, grind =]
theorem lexLE_mk [LT (LexOrder α)] [LT (LexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) ≤ˡ (c, d)) ↔ (a, b) = (c, d) ∨ ((a, b) : α × β) <ˡ (c, d) :=
  Iff.rfl

@[simp, grind =]
theorem colexLT_mk [LT (ColexOrder α)] [LT (ColexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) <ᶜ (c, d)) ↔ b <ᶜ d ∨ (b = d ∧ a <ᶜ c) := Iff.rfl

@[simp, grind =]
theorem colexLE_mk [LT (ColexOrder α)] [LT (ColexOrder β)] {a c : α} {b d : β} :
    (((a, b) : α × β) ≤ᶜ (c, d)) ↔ (a, b) = (c, d) ∨ ((a, b) : α × β) <ᶜ (c, d) :=
  Iff.rfl

end Prod

end NumLean
