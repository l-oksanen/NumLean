/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.HTuple.Order

/-!
# Lemmas of `Index/HTuple/Order.lean`

The theorems about the definitions and instances of `Index/HTuple/Order.lean` that they do not need
themselves.
-/

@[expose] public section

open Lean Std PRange

namespace NumLean

namespace HTuple

variable {α : Type u}

section Elementwise

/-- On a nonempty profile, a strict elementwise inequality excludes the reverse weak one.

The size hypothesis is necessary: the empty tuple satisfies both relations vacuously. -/
theorem Lemmas.elementwise_lt_not_le_of_pos [LinearOrder α] {p : Profile} (hsize : 0 < p.size)
    {a b : HTuple α p} (hab : a <ₑ b) : ¬ b ≤ₑ a := by
  induction p with
  | unit => simp at hsize
  | leaf =>
      cases a with | leaf a =>
      cases b with | leaf b =>
      exact _root_.not_le_of_gt (α := α) hab
  | prod p q ihp ihq =>
      cases a with | prod a₀ a₁ =>
      cases b with | prod b₀ b₁ =>
      intro hba
      rcases Nat.eq_zero_or_pos p.size with hp | hp
      · have hq : 0 < q.size := by simpa [Profile.size, hp] using hsize
        exact ihq hq hab.2 hba.2
      · exact ihp hp hab.1 hba.1

/-- On a nonempty profile, a weak elementwise inequality excludes the reverse strict one.

The size hypothesis is necessary: the empty tuple satisfies both relations vacuously. -/
theorem Lemmas.elementwise_le_not_lt_of_pos [LinearOrder α] {p : Profile} (hsize : 0 < p.size)
    {a b : HTuple α p} (hab : a ≤ₑ b) : ¬ b <ₑ a := by
  induction p with
  | unit => simp at hsize
  | leaf =>
      cases a with | leaf a =>
      cases b with | leaf b =>
      exact _root_.not_lt_of_ge (α := α) hab
  | prod p q ihp ihq =>
      cases a with | prod a₀ a₁ =>
      cases b with | prod b₀ b₁ =>
      intro hba
      rcases Nat.eq_zero_or_pos p.size with hp | hp
      · have hq : 0 < q.size := by simpa [Profile.size, hp] using hsize
        exact ihq hq hab.2 hba.2
      · exact ihp hp hab.1 hba.1

theorem Lemmas.elementwiseLE_iff_get [LE α] {p : Profile} {x y : HTuple α p} :
    x ≤ₑ y ↔ ∀ i : Index p, x.get i ≤ y.get i := by
  induction p with
  | unit =>
      cases x
      cases y
      change True ↔ ∀ i : Index .unit, HTuple.unit.get i ≤ HTuple.unit.get i
      constructor
      · intro _ i
        exact nomatch i
      · intro _
        trivial
  | leaf =>
      cases x with | leaf x =>
      cases y with | leaf y =>
      rw [elementwiseLE_leaf]
      constructor
      · intro h i
        cases i
        exact h
      · intro h
        exact h .leaf
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      cases y with | prod y₀ y₁ =>
      rw [elementwiseLE_prod, hp, hq]
      constructor
      · rintro ⟨h₀, h₁⟩ i
        cases i with
        | left i => exact h₀ i
        | right i => exact h₁ i
      · intro h
        exact ⟨fun i => h (.left i), fun i => h (.right i)⟩

theorem Lemmas.elementwiseLT_iff_get [LT α] {p : Profile} {x y : HTuple α p} :
    x <ₑ y ↔ ∀ i : Index p, x.get i < y.get i := by
  induction p with
  | unit =>
      cases x
      cases y
      change True ↔ ∀ i : Index .unit, HTuple.unit.get i < HTuple.unit.get i
      constructor
      · intro _ i
        exact nomatch i
      · intro _
        trivial
  | leaf =>
      cases x with | leaf x =>
      cases y with | leaf y =>
      rw [elementwiseLT_leaf]
      constructor
      · intro h i
        cases i
        exact h
      · intro h
        exact h .leaf
  | prod p q hp hq =>
      cases x with | prod x₀ x₁ =>
      cases y with | prod y₀ y₁ =>
      rw [elementwiseLT_prod, hp, hq]
      constructor
      · rintro ⟨h₀, h₁⟩ i
        cases i with
        | left i => exact h₀ i
        | right i => exact h₁ i
      · intro h
        exact ⟨fun i => h (.left i), fun i => h (.right i)⟩

end Elementwise

end HTuple

end NumLean
