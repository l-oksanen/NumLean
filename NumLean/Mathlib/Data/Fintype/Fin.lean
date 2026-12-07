/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Counting the positions of a list

* `List.card_filter_getElem`: the number of positions `k` of a list whose entry satisfies `P` is the
  length of the filter of the list by `P`.
-/

@[expose] public section

namespace List

/-- The number of positions `k` of a list whose entry satisfies `P` is the length of the filter of the
list by `P`. Mathlib has the form for `List.count` of a `List.Vector`
(`Fin.card_filter_univ_eq_vector_get_eq_count`) but not this one. -/
theorem card_filter_getElem {α : Type*} (l : List α) (P : α → Prop) [DecidablePred P] :
    (Finset.univ.filter fun k : Fin l.length => P l[k.1]).card =
      (l.filter fun a => decide (P a)).length := by
  rw [Finset.card_filter, Fin.sum_univ_def]
  conv_rhs => rw [← List.map_getElem_finRange l]
  rw [List.filter_map, List.length_map]
  have key : ∀ (m : List (Fin l.length)),
      (m.map fun k => if P l[k.1] then 1 else 0).sum =
        (m.filter (fun k => decide (P l[k.1]))).length := by
    intro m
    induction m with
    | nil => simp
    | cons a m ih =>
      by_cases h : P l[a.1]
      · simp [h, ih]; omega
      · simp [h, ih]
  simpa [Function.comp_def] using (key (List.finRange l.length))

end List
