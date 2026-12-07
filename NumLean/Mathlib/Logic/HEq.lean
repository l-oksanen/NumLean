/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

@[expose] public section

/-!
# `HEq` of functions with a bound proof argument

Two functions whose last argument is a proof about equal naturals `s = t` are heterogeneously equal
when they agree on all proofs. Used to descend `Quot.hrecOn` through a bound that changes with the
representative.
-/

theorem heq_of_forall_lt_eq {ι α : Type} {idx : ι → Nat} {s t : Nat} (hst : s = t)
    {F : (i : ι) → idx i < s → α} {G : (i : ι) → idx i < t → α}
    (h : ∀ i hs ht, F i hs = G i ht) : F ≍ G := by
  subst hst
  exact heq_of_eq (funext fun i => funext fun hs => h i hs hs)

theorem heq_of_forall_pred_eq {α : Type} {P : Nat → Prop} {s t : Nat} (hst : s = t)
    {F : P s → α} {G : P t → α} (h : ∀ hs ht, F hs = G ht) : F ≍ G := by
  subst hst
  exact heq_of_eq (funext fun hs => h hs hs)
