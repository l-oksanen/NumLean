/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Order.Monotone.Basic

@[expose] public section

/-!
# Chains of neighbouring steps on `Nat`

Mathlib's `Nat.rel_of_forall_rel_succ_of_lt` and `_of_le` ask for the step `r (f n) (f (n + 1))` at
every `n`; here the step is only needed on the range of the chain, `a ≤ n < b`, so that `f` need not
be defined or monotone past `b` (a store of `n` entries, an array of offsets).

* `Nat.rel_of_forall_rel_succ_of_Ico`: the steps on `[a, b)` give `r (f a) (f b)` for `a < b`;
* `Nat.rel_of_forall_rel_succ_of_Icc`: the same for `a ≤ b`, for a reflexive `r`.
-/

theorem Nat.rel_of_forall_rel_succ_of_Ico {β : Type*} (r : β → β → Prop) [IsTrans β r] {f : ℕ → β}
    {a b : ℕ} (h : ∀ n, a ≤ n → n < b → r (f n) (f (n + 1))) (hab : a < b) : r (f a) (f b) := by
  revert h
  induction hab with
  | refl => intro h; exact h a le_rfl (Nat.lt_succ_self a)
  | step hm ih =>
    rename_i m
    intro h
    exact _root_.trans (ih fun n h1 h2 => h n h1 (by omega)) (h m (Nat.le_of_succ_le hm) (Nat.lt_succ_self m))

theorem Nat.rel_of_forall_rel_succ_of_Icc {β : Type*} (r : β → β → Prop) [Std.Refl r] [IsTrans β r]
    {f : ℕ → β} {a b : ℕ} (h : ∀ n, a ≤ n → n < b → r (f n) (f (n + 1))) (hab : a ≤ b) :
    r (f a) (f b) :=
  hab.eq_or_lt.elim (fun e => e ▸ refl _) (Nat.rel_of_forall_rel_succ_of_Ico r h)
