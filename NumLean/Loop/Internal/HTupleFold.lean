/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Loop.Range.HTuple
public import NumLean.Loop.Range.RcoLoops
public import NumLean.Loop.FoldLemmas
public import NumLean.Loop.Internal.Embedding

/-!
# `Fold` over `HTuple` ranges

The `FoldEntries`, `Fold` and `LawfulFold` instances of `Std.Rco (HTuple α p)` (row-major `entries`
and `fold`), and the lemmas that a product range folds as an outer fold over an inner one
(`prodRangeIso`, `fold_prod_eq_outer_inner`, `fold_prod_eq_pair`). It serves the loops in
`NumLean/Loop/Range/HTuple.lean`.
-/

@[expose] public section

namespace NumLean

namespace HTuple.Range

variable {α : Type u} [LE α] [LT α]


/-- The pairing of the entries of two HTuple ranges with the entries of the product range. -/
def prodEquiv {p q : HTuple.Profile}
    (lo₀ hi₀ : HTuple α p) (lo₁ hi₁ : HTuple α q) :
    {idx : HTuple α p × HTuple α q // idx ∈ ((lo₀, lo₁)...(hi₀, hi₁) : Std.Rco _)} ≃
      {idx : HTuple α (.prod p q) // idx ∈ ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco _)} where
  toFun := fun idx =>
    ⟨.prod idx.1.1 idx.1.2, by
      exact HTuple.Range.mem_prod_iff.2 ⟨idx.2.1, idx.2.2⟩⟩
  invFun := fun idx =>
    match idx with
    | ⟨.prod idx₀ idx₁, hidx⟩ =>
        ⟨(idx₀, idx₁), by
          rw [Fold.mem_rco_prod_iff]
          exact HTuple.Range.mem_prod_iff.1 hidx⟩
  left_inv := by
    intro idx
    apply Subtype.ext
    rfl
  right_inv := by
    intro idx
    cases idx with
    | mk val hval =>
    cases val with
    | prod idx₀ idx₁ =>
    apply Subtype.ext
    rfl

variable [FoldEntries (Std.Rco α) α inferInstance]

/-- Recursive reference enumeration for HTuple range traversal. -/
def entries :
    {p : HTuple.Profile} → (r : Std.Rco (HTuple α p)) →
      List {idx : HTuple α p // idx ∈ r}
  | .unit, ⟨.unit, .unit⟩ => [⟨.unit, ⟨True.intro, True.intro⟩⟩]
  | .leaf, ⟨.leaf lo, .leaf hi⟩ =>
      (NumLean.entries (lo...hi : Std.Rco α)).map fun idx =>
        ⟨.leaf idx.1, HTuple.Range.mem_leaf_iff.2 idx.2⟩
  | .prod p q, ⟨.prod lo₀ lo₁, .prod hi₀ hi₁⟩ =>
      let r₀ : Std.Rco (HTuple α p) := lo₀...hi₀
      let r₁ : Std.Rco (HTuple α q) := lo₁...hi₁
      (entries r₀).flatMap fun idx₀ =>
        (entries r₁).map fun idx₁ =>
          ⟨.prod idx₀.1 idx₁.1,
            HTuple.Range.mem_prod_iff.2 ⟨idx₀.2, idx₁.2⟩⟩

/-- The construction of the instance `FoldEntries (Std.Rco (HTuple α p)) (HTuple α p)
HTuple.Range.instMembershipRcoHTuple` (declared in `Loop/Range/HTupleLoops.lean`). -/
@[instance_reducible]
def Internal.instFoldEntriesStdRco
    {p : HTuple.Profile} : FoldEntries (Std.Rco (HTuple α p)) (HTuple α p) HTuple.Range.instMembershipRcoHTuple where
  entries := Range.entries

attribute [local instance] Internal.instFoldEntriesStdRco

/-- Row-major entries for a product HTuple range are outer entries flat-mapped over inner entries. -/
theorem entries_prod {p q : HTuple.Profile}
    (lo₀ hi₀ : HTuple α p) (lo₁ hi₁ : HTuple α q) :
    entries ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple α (.prod p q))) =
      (entries (lo₀...hi₀ : Std.Rco (HTuple α p))).flatMap fun idx₀ =>
        (entries (lo₁...hi₁ : Std.Rco (HTuple α q))).map fun idx₁ =>
          ⟨.prod idx₀.1 idx₁.1,
            HTuple.Range.mem_prod_iff.2 ⟨idx₀.2, idx₁.2⟩⟩ := rfl

/-- The entries of a product HTuple range are the entries of the pair range, paired up. -/
theorem entries_prod_eq_map_prodEntries {p q : HTuple.Profile}
    (lo₀ hi₀ : HTuple α p) (lo₁ hi₁ : HTuple α q) :
    entries ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple α (.prod p q))) =
      (Fold.prodEntries (lo₀...hi₀ : Std.Rco (HTuple α p))
        (lo₁...hi₁ : Std.Rco (HTuple α q))).map (prodEquiv lo₀ hi₀ lo₁ hi₁) := by
  rw [entries_prod, Fold.prodEntries, List.map_flatMap]
  simp only [List.map_map]
  apply List.flatMap_congr
  intro a _
  apply List.map_congr_left
  intro b _
  apply Subtype.ext
  rfl

/-- Ordered range isomorphism between product ranges of HTuples and HTuple product ranges. -/
def prodRangeIso {p q : HTuple.Profile}
    (lo₀ hi₀ : HTuple α p) (lo₁ hi₁ : HTuple α q) :
    Fold.RangeIso
      ((lo₀, lo₁)...(hi₀, hi₁))
      ((lo₀.prod lo₁)...(hi₀.prod hi₁)) :=
  Fold.RangeIso.ofSubtypeEquiv (prodEquiv lo₀ hi₀ lo₁ hi₁)
    (entries_prod_eq_map_prodEntries lo₀ hi₀ lo₁ hi₁)

variable [Fold (Std.Rco α)]

/-- Recursive no-break HTuple range traversal for `Fold`.

For product profiles the left coordinate is the outer loop and the right coordinate is the
inner loop, so the right-most coordinate changes fastest. -/
@[always_inline, inline, specialize] def fold {β : Type v} :
    {p : HTuple.Profile} → (r : Std.Rco (HTuple α p)) → (init : β) →
      ((idx : HTuple α p) → idx ∈ r → β → β) → β
  | .unit, ⟨.unit, .unit⟩, init, f => f .unit ⟨True.intro, True.intro⟩ init
  | .leaf, ⟨.leaf lo, .leaf hi⟩, init, f =>
      Fold.fold (lo...hi) init fun idx hidx acc =>
        f (.leaf idx) (HTuple.Range.mem_leaf_iff.2 hidx) acc
  | .prod p q, ⟨.prod lo₀ lo₁, .prod hi₀ hi₁⟩, init, f =>
      let r₀ : Std.Rco (HTuple α p) := lo₀...hi₀
      let r₁ : Std.Rco (HTuple α q) := lo₁...hi₁
      fold (r := r₀) init fun idx₀ hidx₀ acc =>
        fold (r := r₁) acc fun idx₁ hidx₁ acc =>
          f (.prod idx₀ idx₁)
            (HTuple.Range.mem_prod_iff.2 ⟨hidx₀, hidx₁⟩) acc

/-- The construction of the instance `Fold (Std.Rco (HTuple α p))` (declared in
`Loop/Range/HTupleLoops.lean`). -/
@[instance_reducible]
def Internal.instFoldStdRco {p : HTuple.Profile} : Fold (Std.Rco (HTuple α p)) where
  fold xs init f :=
    Range.fold (r := xs) init f

attribute [local instance] Internal.instFoldStdRco

/-- Row-major fold over a product HTuple range is an outer fold followed by an inner fold. -/
theorem fold_prod_eq_outer_inner {β : Type v}
    {p q : HTuple.Profile}
    (lo₀ hi₀ : HTuple α p) (lo₁ hi₁ : HTuple α q) (init : β)
    (f : (idx : HTuple α (.prod p q)) →
      idx ∈ ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple α (.prod p q))) → β → β) :
    Fold.fold ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple α (.prod p q))) init f =
      Fold.fold (lo₀...hi₀ : Std.Rco (HTuple α p)) init fun idx₀ hidx₀ acc =>
        Fold.fold (lo₁...hi₁ : Std.Rco (HTuple α q)) acc fun idx₁ hidx₁ acc =>
          f (.prod idx₀ idx₁)
            (HTuple.Range.mem_prod_iff.2 ⟨hidx₀, hidx₁⟩) acc := rfl

variable [LawfulFold (Std.Rco α) α inferInstance]

private theorem mem_entries :
    {p : HTuple.Profile} → (r : Std.Rco (HTuple α p)) →
      (idx : {idx : HTuple α p // idx ∈ r}) → idx ∈ entries r
  | .unit, ⟨.unit, .unit⟩, ⟨.unit, _⟩ => by simp [entries]
  | .leaf, ⟨.leaf lo, .leaf hi⟩, ⟨.leaf idx, hidx⟩ => by
      rw [entries, List.mem_map]
      refine ⟨⟨idx, HTuple.Range.mem_leaf_iff.1 hidx⟩,
        LawfulFold.mem_entries (HTuple.Range.mem_leaf_iff.1 hidx), ?_⟩
      rfl
  | .prod p q, ⟨.prod lo₀ lo₁, .prod hi₀ hi₁⟩, idx => by
      rw [entries_prod_eq_map_prodEntries]
      exact List.mem_map.2 ⟨(prodEquiv lo₀ hi₀ lo₁ hi₁).symm idx,
        Fold.mem_prodEntries (fun a => mem_entries (lo₀...hi₀ : Std.Rco (HTuple α p)) a)
          (fun b => mem_entries (lo₁...hi₁ : Std.Rco (HTuple α q)) b) _,
        Equiv.apply_symm_apply _ _⟩

private theorem entries_nodup :
    {p : HTuple.Profile} → (r : Std.Rco (HTuple α p)) → (entries r).Nodup
  | .unit, ⟨.unit, .unit⟩ => by simp [entries]
  | .leaf, ⟨.leaf lo, .leaf hi⟩ => by
      rw [entries]
      apply List.Nodup.map
      · intro a b h
        apply Subtype.ext
        have hval := congrArg Subtype.val h
        injection hval
      · exact LawfulFold.entries_nodup (lo...hi : Std.Rco α)
  | .prod p q, ⟨.prod lo₀ lo₁, .prod hi₀ hi₁⟩ => by
      rw [entries_prod_eq_map_prodEntries]
      exact (Fold.prodEntries_nodup (entries_nodup (lo₀...hi₀ : Std.Rco (HTuple α p)))
        (entries_nodup (lo₁...hi₁ : Std.Rco (HTuple α q)))).map (prodEquiv lo₀ hi₀ lo₁ hi₁).injective

theorem fold_eq_foldl {β : Type v} :
    {p : HTuple.Profile} → (r : Std.Rco (HTuple α p)) → (init : β) →
      (f : (idx : HTuple α p) → idx ∈ r → β → β) →
        fold (r := r) init f =
          (entries r).foldl (fun acc idx => f idx.1 idx.2 acc) init
  | .unit, ⟨.unit, .unit⟩, init, f => rfl
  | .leaf, ⟨.leaf lo, .leaf hi⟩, init, f => by
      change Fold.fold (lo...hi) init
        (fun idx hidx acc => f (.leaf idx) (HTuple.Range.mem_leaf_iff.2 hidx) acc) = _
      rw [LawfulFold.fold_eq_foldl (xs := lo...hi) (init := init)
        (f := fun idx hidx acc => f (.leaf idx) (HTuple.Range.mem_leaf_iff.2 hidx) acc)]
      simp [entries, List.foldl_map]
  | .prod p q, ⟨.prod lo₀ lo₁, .prod hi₀ hi₁⟩, init, f => by
      change fold (r := (lo₀...hi₀ : Std.Rco (HTuple α p))) init
        (fun idx₀ hidx₀ acc =>
          fold (r := (lo₁...hi₁ : Std.Rco (HTuple α q))) acc fun idx₁ hidx₁ acc =>
            f (.prod idx₀ idx₁)
              (HTuple.Range.mem_prod_iff.2 ⟨hidx₀, hidx₁⟩) acc) = _
      rw [fold_eq_foldl (r := (lo₀...hi₀ : Std.Rco (HTuple α p))) (init := init)
        (f := fun idx₀ hidx₀ acc =>
          fold (r := (lo₁...hi₁ : Std.Rco (HTuple α q))) acc fun idx₁ hidx₁ acc =>
            f (.prod idx₀ idx₁)
              (HTuple.Range.mem_prod_iff.2 ⟨hidx₀, hidx₁⟩) acc)]
      simp [entries, fold_eq_foldl, List.foldl_flatMap, List.foldl_map]

instance {p : HTuple.Profile} :
    LawfulFold (Std.Rco (HTuple α p)) (HTuple α p)
      HTuple.Range.instMembershipRcoHTuple where
  mem_entries {xs} {idx} hidx := by
    exact mem_entries xs ⟨idx, hidx⟩
  entries_nodup xs := by
    exact entries_nodup xs
  fold_eq_foldl xs init f := by
    exact fold_eq_foldl xs init f

/-- Fold over an HTuple product range by folding over the corresponding pair range.

This is the direct user-facing wrapper around `prodRangeIso`: the range
`(lo₀.prod lo₁)...(hi₀.prod hi₁)` has the same row-major fold order as
`(lo₀, lo₁)...(hi₀, hi₁)`. -/
theorem fold_prod_eq_pair {γ : Type w}
    {p q : HTuple.Profile}
    (lo₀ hi₀ : HTuple α p) (lo₁ hi₁ : HTuple α q) (init : γ)
    (f : (idx : HTuple α (.prod p q)) →
      idx ∈ ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple α (.prod p q))) →
      γ → γ) :
    Fold.fold ((lo₀.prod lo₁)...(hi₀.prod hi₁) : Std.Rco (HTuple α (.prod p q))) init f =
      Fold.fold ((lo₀, lo₁)...(hi₀, hi₁) : Std.Rco (HTuple α p × HTuple α q)) init
        fun idx hidx acc =>
          f (idx.1.prod idx.2) ((prodRangeIso lo₀ hi₀ lo₁ hi₁).toEquiv ⟨idx, hidx⟩).2 acc := by
  exact (NumLean.Fold.RangeIso.Lemmas.fold_eq (prodRangeIso lo₀ hi₀ lo₁ hi₁)) init f

end HTuple.Range

end NumLean
