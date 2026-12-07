/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Group.List.Basic
public import Mathlib.Data.List.Perm.Basic
public import Mathlib.Data.List.Perm.Subperm
public import Mathlib.Data.Set.Basic
@[expose] public section

/-!
# `List.foldl` with a guarded or a multiplicative step

Lemmas about `List.foldl` that the `Fold` files of `NumLean.Loop` use for their
statements about entry lists:

* `List.foldl_mul_eq_mul_prod` (`List.foldl_add_eq_add_sum` by `to_additive`): a fold that
  multiplies (adds) a function of each entry is `init` times the product (plus the sum) of the
  mapped list.
* `List.foldl_guarded_eq_filterMap`: a fold whose step is skipped when a guard fails is the fold
  over the `filterMap` of the entries that pass it.
* `List.foldl_eq_of_perm_of_pairwise_commutes` (and `_distinct`): a fold is invariant under
  permutations of the entries when the step commutes pairwise.
* `List.foldl_get_eq_foldl_filter_affectors`: a read of the final state depends only on the
  entries that can affect its dependency cone.
-/

universe u v w x

namespace List

@[to_additive]
theorem foldl_mul_eq_mul_prod {α : Type u} {A : Type v} [CommMonoid A]
    (xs : List α) (f : α → A) (init : A) :
    xs.foldl (fun acc x => acc * f x) init = init * (xs.map f).prod := by
  induction xs generalizing init with
  | nil => simp
  | cons x xs ih => simp [List.foldl, ih, mul_assoc]

/-- A fold with the guarded step `g (k a h) acc` for the entries `a` with `h : p a` (and `acc`
for the others) is the fold of `g` over the `filterMap` of the guarded values `k a h`. -/
theorem foldl_guarded_eq_filterMap {α : Type u} {β : Type v} {γ : Type w}
    (xs : List α) (init : β) (p : α → Prop) [DecidablePred p]
    (k : (a : α) → p a → γ) (g : γ → β → β) :
    xs.foldl (fun acc a => if h : p a then g (k a h) acc else acc) init =
      (xs.filterMap fun a => if h : p a then some (k a h) else none).foldl
        (fun acc b => g b acc) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih =>
      by_cases hx : p x
      · simp [hx, ih]
      · simp [hx, ih]

/-- A fold over a list is invariant under permutations of the entries when the step commutes
pairwise on the entries. -/
theorem foldl_eq_of_perm_of_pairwise_commutes {α : Type u} {β : Type v} {entries entries' : List α}
    {step : β → α → β} (hperm : entries.Perm entries')
    (hcomm : ∀ a b, a ∈ entries → b ∈ entries → ∀ acc,
      step (step acc a) b = step (step acc b) a) (init : β) :
    entries.foldl step init = entries'.foldl step init :=
  hperm.foldl_eq' (fun a ha b hb acc => hcomm a b ha hb acc) init

/-- Permutation-invariance of a fold: commutation is required only for distinct entries. -/
theorem foldl_eq_of_perm_of_pairwise_commutes_distinct {α : Type u} {β : Type v}
    {entries entries' : List α} {step : β → α → β} (hperm : entries.Perm entries')
    (hcomm : ∀ a b, a ∈ entries → b ∈ entries → a ≠ b → ∀ acc,
      step (step acc a) b = step (step acc b) a) (init : β) :
    entries.foldl step init = entries'.foldl step init := by
  apply foldl_eq_of_perm_of_pairwise_commutes hperm
  intro a b ha hb acc
  by_cases hab : a = b
  · subst b
    rfl
  · exact hcomm a b ha hb hab acc

open Classical in
/-- Remove iterations that cannot affect the dependency cone of a read coordinate.

This generic form works for any mutable state `σ` observed through a read function
`read : σ → ι → β`. For a fixed coordinate `i`, entries outside `affectors i` may be
discarded when they preserve every coordinate in `deps i`, and all retained steps compute reads
on `deps i` only from previous reads on `deps i`. -/
theorem foldl_get_eq_foldl_filter_affectors {α : Type u} {σ : Type v} {ι : Type w}
    {β : Type x} (entries : List α) (init : σ) (step : σ → α → σ)
    (read : σ → ι → β) (deps : ι → Set ι) (affectors : ι → Set α) (i : ι)
    (hself : i ∈ deps i)
    (hpreserve : ∀ j ∈ deps i, ∀ a ∉ affectors i, ∀ xs,
      read (step xs a) j = read xs j)
    (hdeps : ∀ a xs ys,
      (∀ j ∈ deps i, read xs j = read ys j) →
      ∀ j ∈ deps i, read (step xs a) j = read (step ys a) j) :
    read (entries.foldl step init) i =
      read ((entries.filter fun a => a ∈ affectors i).foldl step init) i := by
  have aux : ∀ (entries : List α) (full filtered : σ),
      (∀ j ∈ deps i, read full j = read filtered j) →
      ∀ j ∈ deps i, read (entries.foldl step full) j =
        read ((entries.filter fun a => a ∈ affectors i).foldl step filtered) j := by
    intro entries
    induction entries with
  | nil =>
      intro full filtered hagree j hj
      exact hagree j hj
  | cons a entries ih =>
      intro full filtered hagree j hj
      by_cases ha : a ∈ affectors i
      · simp [ha]
        apply ih (step full a) (step filtered a)
        intro k hk
        exact hdeps a full filtered hagree k hk
        · exact hj
      · simp [ha]
        apply ih (step full a) filtered
        intro k hk
        exact (hpreserve k hk a ha full).trans (hagree k hk)
        exact hj
  exact aux entries init init (by intro j _; rfl) i hself

end List
