/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.Range.Polymorphic.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Data.List.Nodup

/-!
# Folds over a collection

`FoldEntries ρ α d` is the reference enumeration `entries xs` of the members of `xs : ρ`; `Fold ρ`
is the executable `fold xs init f` over the members of `xs` (`f` receives the proof `a ∈ xs`), and
`LawfulFold` says that it is `List.foldl` over `entries xs` and that `entries xs` has the members of
`xs` without duplicates. `LawfulFold` is proof-only. The folds over `Std.Rco α` are in
`NumLean/Loop/Range.lean` and `NumLean/Loop/Internal/RcoNative.lean`.
-/

@[expose] public section

namespace NumLean

class FoldEntries (ρ : Type u) (α : outParam (Type v))
    (d : outParam (Membership α ρ)) where
  entries : (xs : ρ) → List {a : α // a ∈ xs}

class Fold (ρ : Type u) {α : outParam (Type v)}
    {d : outParam (Membership α ρ)} [FoldEntries ρ α d] where
  fold {β : Type w} (xs : ρ) (init : β) (f : (a : α) → a ∈ xs → β → β) : β

def entries {ρ : Type u} {α : Type v} {d : Membership α ρ} [FoldEntries ρ α d]
    (xs : ρ) : List {a : α // a ∈ xs} :=
  FoldEntries.entries xs

attribute [always_inline, inline, specialize] Fold.fold

/-- Laws connecting an executable `Fold` with its concrete reference enumeration.

This class is intentionally proof-only: the computational enumeration lives in `FoldEntries`, while
`LawfulFold` records only propositions about that canonical order. -/
class LawfulFold (ρ : Type u) (α : outParam (Type v))
    (d : outParam (Membership α ρ)) [FoldEntries ρ α d] [inst : Fold ρ] : Prop where
  mem_entries : ∀ {xs : ρ} {a : α}, (h : a ∈ xs) →
    ⟨a, h⟩ ∈ entries xs
  entries_nodup : ∀ xs : ρ, (entries xs).Nodup
  fold_eq_foldl : ∀ {β : Type w} (xs : ρ) (init : β)
    (f : (a : α) → a ∈ xs → β → β),
      Fold.fold (self := inst) xs (init : β) f =
        (entries xs).foldl
          (fun acc a => f a.1 a.2 acc) init

end NumLean
