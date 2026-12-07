/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Fold
public import NumLean.Mathlib.Data.List.Fold

/-!
# Commuting fold steps

`ListPairwiseCommutes`, `PairwiseCommutes` and the fold-order independence they give. Internal to
`Fold` in `NumLean/Loop/Fold.lean`.
-/

@[expose] public section

namespace NumLean

namespace Fold

/-- A fold step commutes pairwise over distinct entries of a concrete entry list. -/
def ListPairwiseCommutes (entries : List α) (step : β → α → β) : Prop :=
  ∀ a b, a ∈ entries → b ∈ entries → ∀ acc,
    step (step acc a) b = step (step acc b) a

/-- Pairwise commutation only for distinct entries. This is the common condition for nodup ranges. -/
def ListPairwiseCommutesDistinct (entries : List α) (step : β → α → β) : Prop :=
  ∀ a b, a ∈ entries → b ∈ entries → a ≠ b → ∀ acc,
    step (step acc a) b = step (step acc b) a

/-- A membership-aware fold step commutes pairwise over distinct values in a range. -/
def PairwiseCommutes {ρ : Type u} {α : Type v} {β : Type w}
    [Membership α ρ] (xs : ρ) (f : (a : α) → a ∈ xs → β → β) : Prop :=
  ∀ i j : {a : α // a ∈ xs}, i ≠ j → ∀ acc,
    f j.1 j.2 (f i.1 i.2 acc) = f i.1 i.2 (f j.1 j.2 acc)

end Fold

namespace LawfulFold

/-- `LawfulFold` can be evaluated with any permutation of its entries when the step commutes. -/
theorem fold_eq_foldl_perm {ρ : Type u} {α : Type v} {β : Type w}
    {d : Membership α ρ} [FoldEntries ρ α d] [Fold ρ] [LawfulFold ρ α d]
    (xs : ρ) (init : β) (f : (a : α) → a ∈ xs → β → β)
    {entries' : List {a : α // a ∈ xs}}
    (hperm : (entries xs).Perm entries')
    (hcomm : Fold.ListPairwiseCommutes (entries xs)
      (fun acc a => f a.1 a.2 acc)) :
    Fold.fold xs init f = entries'.foldl (fun acc a => f a.1 a.2 acc) init := by
  rw [LawfulFold.fold_eq_foldl]
  refine List.foldl_eq_of_perm_of_pairwise_commutes hperm ?_ init
  intro a b ha hb acc
  exact hcomm a b ha hb acc

/-- `LawfulFold` version of nodup permutation-invariance. -/
theorem fold_eq_foldl_perm_of_pairwise_commutes {ρ : Type u} {α : Type v} {β : Type w}
    {d : Membership α ρ} [FoldEntries ρ α d] [Fold ρ] [LawfulFold ρ α d]
    (xs : ρ) (init : β) (f : (a : α) → a ∈ xs → β → β)
    {entries' : List {a : α // a ∈ xs}}
    (hperm : (entries xs).Perm entries')
    (hcomm : Fold.PairwiseCommutes xs f) :
    Fold.fold xs init f = entries'.foldl (fun acc a => f a.1 a.2 acc) init := by
  rw [LawfulFold.fold_eq_foldl]
  apply List.foldl_eq_of_perm_of_pairwise_commutes_distinct hperm
  intro a b ha hb hne acc
  exact hcomm a b hne acc

end LawfulFold

end NumLean
