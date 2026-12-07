/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.OrderLemmas
public import NumLean.Loop.Range.Iso
public import NumLean.Loop.Fold
public import NumLean.Loop.Range
public import NumLean.Loop.RangeLemmas
public import NumLean.Loop.Range.Rco

/-!
# `Fold` over products of ranges

The membership `instMembershipRcoProd` and the `FoldEntries`, `Fold` and `LawfulFold` instances of a
product `Std.Rco α × Std.Rco β` of ranges (`prodEntries`, `fold_rco_prod_eq_outer_inner`). It
serves `Fold` in `NumLean/Loop/Fold.lean`.
-/

@[expose] public section

namespace NumLean

namespace Fold

variable {α : Type u} {β : Type v} [Membership α (Std.Rco α)] [Membership β (Std.Rco β)]

/-- The construction of the instance `Membership (α × β) (Std.Rco (α × β))` (declared in
`Loop/Range/RcoLoops.lean`). -/
@[instance_reducible]
def Internal.instMembershipRcoProd  : Membership (α × β) (Std.Rco (α × β)) where
  mem xs x := x.1 ∈ (xs.lower.1...xs.upper.1 : Std.Rco α) ∧
    x.2 ∈ (xs.lower.2...xs.upper.2 : Std.Rco β)

attribute [local instance] Internal.instMembershipRcoProd

theorem mem_rco_prod_iff
    {lo hi x : α × β} :
    x ∈ (lo...hi : Std.Rco (α × β)) ↔
      x.1 ∈ (lo.1...hi.1 : Std.Rco α) ∧ x.2 ∈ (lo.2...hi.2 : Std.Rco β) := by
  rfl

def prodEntry
    (xs : Std.Rco α) (ys : Std.Rco β)
    (a : {a : α // a ∈ xs}) (b : {b : β // b ∈ ys}) :
    {p : α × β // p ∈ ((xs.lower, ys.lower)...(xs.upper, ys.upper) : Std.Rco (α × β))} :=
  ⟨(a.1, b.1), by
    rw [mem_rco_prod_iff]
    exact ⟨a.2, b.2⟩⟩

variable [FoldEntries (Std.Rco α) α inferInstance] [FoldEntries (Std.Rco β) β inferInstance]

def prodEntries
    (xs : Std.Rco α) (ys : Std.Rco β) :
    List {p : α × β // p ∈ ((xs.lower, ys.lower)...(xs.upper, ys.upper) : Std.Rco (α × β))} :=
  (NumLean.entries xs).flatMap fun a =>
    (NumLean.entries ys).map fun b => prodEntry xs ys a b

/-- Every member of a product range is in `prodEntries`, given that the factors list all their
members. -/
theorem mem_prodEntries
    {xs : Std.Rco α} {ys : Std.Rco β}
    (hxs : ∀ a : {a : α // a ∈ xs}, a ∈ NumLean.entries xs)
    (hys : ∀ b : {b : β // b ∈ ys}, b ∈ NumLean.entries ys)
    (p : {p : α × β // p ∈ ((xs.lower, ys.lower)...(xs.upper, ys.upper) : Std.Rco (α × β))}) :
    p ∈ prodEntries xs ys := by
  rcases p with ⟨⟨a, b⟩, hp⟩
  rw [mem_rco_prod_iff] at hp
  rw [prodEntries, List.mem_flatMap]
  refine ⟨⟨a, hp.1⟩, hxs _, ?_⟩
  rw [List.mem_map]
  exact ⟨⟨b, hp.2⟩, hys _, rfl⟩

/-- `prodEntries` has no duplicates, given that the factors' entries have none. -/
theorem prodEntries_nodup
    {xs : Std.Rco α} {ys : Std.Rco β}
    (hxs : (NumLean.entries xs).Nodup) (hys : (NumLean.entries ys).Nodup) :
    (prodEntries xs ys).Nodup := by
  classical
  unfold prodEntries
  rw [List.nodup_flatMap]
  constructor
  · intro a ha
    apply List.Nodup.map
    · intro b c h
      apply Subtype.ext
      exact congrArg (fun p : {p : α × β // p ∈ ((xs.lower, ys.lower)...(xs.upper, ys.upper) : Std.Rco (α × β))} => p.1.2) h
    · exact hys
  · exact hxs.imp fun hne p hp_a hp_b => by
      rw [List.mem_map] at hp_a hp_b
      rcases hp_a with ⟨pa, hpa, rfl⟩
      rcases hp_b with ⟨pb, hpb, hp_b_eq⟩
      apply hne
      apply Subtype.ext
      exact (congrArg (fun p : {p : α × β // p ∈ ((xs.lower, ys.lower)...(xs.upper, ys.upper) : Std.Rco (α × β))} => p.1.1) hp_b_eq).symm

/-- The construction of the instance `FoldEntries (Std.Rco (α × β)) (α × β) inferInstance` (declared
in `Loop/Range/RcoLoops.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instFoldEntriesRcoProd  : FoldEntries (Std.Rco (α × β)) (α × β) inferInstance where
  entries xs := prodEntries (xs.lower.1...xs.upper.1 : Std.Rco α)
    (xs.lower.2...xs.upper.2 : Std.Rco β)

attribute [local instance] Internal.instFoldEntriesRcoProd

variable [Fold (Std.Rco α)] [Fold (Std.Rco β)]

/-- The construction of the instance `Fold (Std.Rco (α × β))` (declared in `Loop/Range/RcoLoops.lean`). -/
@[always_inline, inline, instance_reducible]
def Internal.instFoldRcoProd  : Fold (Std.Rco (α × β)) where
  fold xs init f :=
    Fold.fold (xs.lower.1...xs.upper.1 : Std.Rco α) init fun a ha acc =>
      Fold.fold (xs.lower.2...xs.upper.2 : Std.Rco β) acc fun b hb acc =>
        f (a, b) (mem_rco_prod_iff.2 ⟨ha, hb⟩) acc

attribute [local instance] Internal.instFoldRcoProd

theorem fold_rco_prod_eq_outer_inner {γ : Type w}
    (lo hi : α × β) (init : γ)
    (f : (x : α × β) → x ∈ (lo...hi : Std.Rco (α × β)) → γ → γ) :
    Fold.fold (lo...hi : Std.Rco (α × β)) init f
    =
    Fold.fold (lo.1...hi.1 : Std.Rco α) init fun a ha acc =>
      Fold.fold (lo.2...hi.2 : Std.Rco β) acc fun b hb acc =>
        f (a, b) (mem_rco_prod_iff.2 ⟨ha, hb⟩) acc := rfl

variable [LawfulFold (Std.Rco α) α inferInstance] [LawfulFold (Std.Rco β) β inferInstance]

instance (priority := low) instLawfulFoldRcoProd :
    LawfulFold (Std.Rco (α × β)) (α × β) inferInstance where
  mem_entries {xs} {a} h := by
    change ⟨a, h⟩ ∈ prodEntries (xs.lower.1...xs.upper.1 : Std.Rco α)
      (xs.lower.2...xs.upper.2 : Std.Rco β)
    exact mem_prodEntries (xs := xs.lower.1...xs.upper.1) (ys := xs.lower.2...xs.upper.2)
      (fun a => LawfulFold.mem_entries a.2) (fun b => LawfulFold.mem_entries b.2) ⟨a, h⟩
  entries_nodup xs := by
    change (prodEntries (xs.lower.1...xs.upper.1 : Std.Rco α)
      (xs.lower.2...xs.upper.2 : Std.Rco β)).Nodup
    exact prodEntries_nodup (LawfulFold.entries_nodup (xs.lower.1...xs.upper.1 : Std.Rco α))
      (LawfulFold.entries_nodup (xs.lower.2...xs.upper.2 : Std.Rco β))
  fold_eq_foldl xs init f := by
    rw [fold_rco_prod_eq_outer_inner]
    rw [LawfulFold.fold_eq_foldl]
    simp_rw [LawfulFold.fold_eq_foldl]
    change List.foldl
      (fun acc a =>
        List.foldl (fun acc b => f (a.1, b.1) (mem_rco_prod_iff.2 ⟨a.2, b.2⟩) acc) acc
        (entries (xs.lower.2...xs.upper.2 : Std.Rco β)))
      init (entries (xs.lower.1...xs.upper.1 : Std.Rco α)) =
        (prodEntries (xs.lower.1...xs.upper.1 : Std.Rco α)
          (xs.lower.2...xs.upper.2 : Std.Rco β)).foldl (fun acc a => f a.1 a.2 acc) init
    simp [prodEntries, List.foldl_flatMap, List.foldl_map, prodEntry]

end Fold

end NumLean
