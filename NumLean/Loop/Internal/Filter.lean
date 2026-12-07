/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.SetElem
public import NumLean.Mathlib.Data.List.Fold

/-!
# Filtered folds

`List.foldl_get_eq_foldl_filter_affectors_vector`: reading one coordinate after a fold equals
reading it after folding over the entries that affect it. Internal to `Fold` in
`NumLean/Loop/Fold.lean`.
-/

@[expose] public section

namespace List

open Classical in
/-- Vector-specialized wrapper around `foldl_get_eq_foldl_filter_affectors`.

For a fixed coordinate `i`, `deps i` is the set of coordinates whose values must be preserved
to keep the final read at `i` unchanged. If entries outside `affectors i` preserve every
coordinate in `deps i`, and every step computes coordinates in `deps i` only from `deps i`,
then reading `i` after the full fold is the same as reading `i` after filtering to
`affectors i`. -/
theorem foldl_get_eq_foldl_filter_affectors_vector {α K : Type u} {m : Nat} (entries : List α)
    (init : Vector K m) (step : Vector K m → α → Vector K m)
    (deps : Fin m → Set (Fin m)) (affectors : Fin m → Set α) (i : Nat) (h : i < m)
    (hself : ⟨i,h⟩ ∈ deps ⟨i,h⟩)
    (hpreserve : ∀ j ∈ deps ⟨i,h⟩, ∀ a ∉ affectors ⟨i,h⟩, ∀ xs,
      (step xs a)[j] = xs[j])
    (hdeps : ∀ a xs ys,
      (∀ j ∈ deps ⟨i,h⟩, xs[j] = ys[j]) →
      ∀ j ∈ deps ⟨i,h⟩, (step xs a)[j] = (step ys a)[j]) :
    (entries.foldl step init)[i] =
      ((entries.filter fun a => a ∈ affectors ⟨i,h⟩).foldl step init)[i] := by
  exact List.foldl_get_eq_foldl_filter_affectors entries init step
    (fun xs j => xs[j]) deps affectors ⟨i,h⟩ hself hpreserve hdeps

end List
