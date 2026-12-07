/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Internal.Commute

/-!
# Isomorphisms of folded ranges

`Fold.RangeEquiv` (unordered) and `Fold.RangeIso` (order-preserving) between two lawful folded
ranges, with `refl`, `symm`, `trans` and the `fold_eq*` lemmas. It serves `Fold` in
`NumLean/Loop/Fold.lean` and the ranges of `NumLean/Loop/Range.lean`.
-/

@[expose] public section

namespace NumLean

namespace Fold

variable {ρ : Type u} {σ : Type v} {τ : Type w} {α : Type x} {β : Type y} {γ : Type z}
  {dρ : Membership α ρ} {dσ : Membership β σ} {dτ : Membership γ τ}
  [iρ : FoldEntries ρ α dρ] [iσ : FoldEntries σ β dσ] [iτ : FoldEntries τ γ dτ]

/-- Unordered isomorphism between two lawful folded ranges. -/
structure RangeEquiv (xs : ρ) (ys : σ) extends {a : α // a ∈ xs} ≃ {b : β // b ∈ ys} where
  entries_perm :
    (entries ys).Perm
      ((entries xs).map toEquiv)

/-- Order-preserving isomorphism between two lawful folded ranges. -/
structure RangeIso (xs : ρ) (ys : σ) extends RangeEquiv xs ys where
  entries_eq :
    entries ys =
      (entries xs).map toEquiv

namespace RangeEquiv

def ofSubtypeEquiv {xs : ρ} {ys : σ}
    (e : {a : α // a ∈ xs} ≃ {b : β // b ∈ ys})
    (hentries :
      (entries ys).Perm
        ((entries xs).map e)) :
    RangeEquiv xs ys where
  toEquiv := e
  entries_perm := hentries

def ofSubtypeEquivAll [Fold ρ] [Fold σ] [LawfulFold ρ α dρ] [LawfulFold σ β dσ]
    {xs : ρ} {ys : σ}
    (e : {a : α // a ∈ xs} ≃ {b : β // b ∈ ys}) :
    RangeEquiv xs ys :=
  ofSubtypeEquiv e <|
    (List.perm_ext_iff_of_nodup
      (LawfulFold.entries_nodup (ρ := σ) (α := β) ys)
      (by
        apply List.Nodup.map
        · intro a b h
          exact e.injective h
        · exact LawfulFold.entries_nodup (ρ := ρ) (α := α) xs)).2
      (by
        intro b
        constructor
        · intro _
          rw [List.mem_map]
          refine ⟨e.symm b, ?_, ?_⟩
          · exact LawfulFold.mem_entries (ρ := ρ) (α := α) (xs := xs) (e.symm b).2
          · simp
        · intro _
          exact LawfulFold.mem_entries (ρ := σ) (α := β) (xs := ys) b.2)

def refl (xs : ρ) : RangeEquiv (dρ := dρ) (dσ := dρ) xs xs where
  toEquiv := Equiv.refl _
  entries_perm := by simp

def symm {xs : ρ} {ys : σ} (e : RangeEquiv xs ys) : RangeEquiv ys xs where
  toEquiv := e.toEquiv.symm
  entries_perm := by
    have hmap := e.entries_perm.map e.toEquiv.symm
    refine (List.Perm.of_eq ?_).trans hmap.symm
    simp [List.map_map]

def trans {xs : ρ} {ys : σ} {zs : τ} (e : RangeEquiv xs ys) (f : RangeEquiv ys zs) :
    RangeEquiv xs zs where
  toEquiv := e.toEquiv.trans f.toEquiv
  entries_perm := by
    refine f.entries_perm.trans ?_
    have hmap := e.entries_perm.map f.toEquiv
    refine hmap.trans (List.Perm.of_eq ?_)
    simp [List.map_map]

theorem Lemmas.fold_eq_of_pairwise_commutes {δ : Type _}
    [Fold ρ] [Fold σ] [LawfulFold ρ α dρ] [LawfulFold σ β dσ]
    {xs : ρ} {ys : σ} (e : RangeEquiv xs ys) (init : δ)
    (f : (b : β) → b ∈ ys → δ → δ) (hcomm : PairwiseCommutes ys f) :
    Fold.fold ys init f =
      Fold.fold xs init fun a ha acc =>
        f (e.toEquiv ⟨a, ha⟩).1 (e.toEquiv ⟨a, ha⟩).2 acc := by
  rw [LawfulFold.fold_eq_foldl (xs := ys) (init := init) (f := f)]
  rw [LawfulFold.fold_eq_foldl (xs := xs) (init := init)
    (f := fun a ha acc => f (e.toEquiv ⟨a, ha⟩).1 (e.toEquiv ⟨a, ha⟩).2 acc)]
  calc
    (entries ys).foldl
        (fun acc b => f b.1 b.2 acc) init =
      ((entries xs).map e.toEquiv).foldl
        (fun acc b => f b.1 b.2 acc) init := by
        apply List.foldl_eq_of_perm_of_pairwise_commutes_distinct e.entries_perm
        intro a b ha hb hne acc
        exact hcomm a b hne acc
    _ = (entries xs).foldl
        (fun acc a => f (e.toEquiv a).1 (e.toEquiv a).2 acc) init := by
        simp [List.foldl_map]

open NumLean.Fold.RangeEquiv.Lemmas

end RangeEquiv

namespace RangeIso

def ofSubtypeEquiv {xs : ρ} {ys : σ}
    (e : {a : α // a ∈ xs} ≃ {b : β // b ∈ ys})
    (hentries :
      entries ys =
        (entries xs).map e) :
    RangeIso xs ys where
  toEquiv := e
  entries_perm := by rw [hentries]
  entries_eq := hentries

def refl (xs : ρ) : RangeIso (dρ := dρ) (dσ := dρ) xs xs where
  toEquiv := Equiv.refl _
  entries_perm := by simp
  entries_eq := by simp

def symm {xs : ρ} {ys : σ} (e : RangeIso xs ys) : RangeIso ys xs where
  toEquiv := e.toEquiv.symm
  entries_perm := (RangeEquiv.symm e.toRangeEquiv).entries_perm
  entries_eq := by
    rw [e.entries_eq]
    simp [List.map_map]

def trans {xs : ρ} {ys : σ} {zs : τ} (e : RangeIso xs ys) (f : RangeIso ys zs) :
    RangeIso xs zs where
  toEquiv := e.toEquiv.trans f.toEquiv
  entries_perm := (RangeEquiv.trans e.toRangeEquiv f.toRangeEquiv).entries_perm
  entries_eq := by
    rw [f.entries_eq, e.entries_eq]
    simp [List.map_map]

theorem Lemmas.fold_eq {δ : Type _}
    [Fold ρ] [Fold σ] [LawfulFold ρ α dρ] [LawfulFold σ β dσ]
    {xs : ρ} {ys : σ} (e : RangeIso xs ys) (init : δ)
    (f : (b : β) → b ∈ ys → δ → δ) :
    Fold.fold ys init f =
      Fold.fold xs init fun a ha acc =>
        f (e.toEquiv ⟨a, ha⟩).1 (e.toEquiv ⟨a, ha⟩).2 acc := by
  rw [LawfulFold.fold_eq_foldl (xs := ys) (init := init) (f := f)]
  rw [LawfulFold.fold_eq_foldl (xs := xs) (init := init)
    (f := fun a ha acc => f (e.toEquiv ⟨a, ha⟩).1 (e.toEquiv ⟨a, ha⟩).2 acc)]
  change (entries ys).foldl
      (fun acc a => f a.1 a.2 acc) init =
    (entries xs).foldl
      (fun acc a => f (e.toEquiv a).1 (e.toEquiv a).2 acc) init
  rw [e.entries_eq]
  simp [List.foldl_map]

open NumLean.Fold.RangeIso.Lemmas

end RangeIso

end Fold

end NumLean
