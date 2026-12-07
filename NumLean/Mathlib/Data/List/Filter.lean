/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.Data.List.Basic

/-!
# Mapped filters of a list

* `List.map_filter_congr`: two filters of one list, mapped, are equal where the tests agree on the list
  and the maps agree on the kept entries.
-/

@[expose] public section

namespace List

/-- Two filters of one list mapped: equal where the tests agree on the list and the maps agree on the kept
entries. -/
theorem map_filter_congr {α β : Type _} {l : List α} {P Q : α → Bool} {f g : α → β}
    (hPQ : ∀ t ∈ l, P t = Q t) (hfg : ∀ t ∈ l, Q t = true → f t = g t) :
    (l.filter P).map f = (l.filter Q).map g := by
  rw [List.filter_congr hPQ]
  exact List.map_congr_left fun t ht => hfg t (List.mem_filter.1 ht).1 (List.mem_filter.1 ht).2

end List
