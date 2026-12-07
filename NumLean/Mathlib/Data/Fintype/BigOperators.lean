/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.BigOperators.Fin

/-!
# Sums over a filter of `Fin`

* `Fin.sum_filter_castSucc_lt`: a sum over the indices of `Fin m` below `o' : Fin (m + 1)` is a sum over
  `Finset.range o'`.
-/

@[expose] public section

namespace Fin

/-- A sum over the segments before `o'` is a sum over `range o'`. -/
theorem sum_filter_castSucc_lt {m : Nat} (f : Fin m → Nat) (o' : Fin (m + 1)) :
    ∑ o'' : Fin m with o''.castSucc < o', f o'' =
      ∑ i ∈ Finset.range o'.1, (if h : i < m then f ⟨i, h⟩ else 0) := by
  have ho := o'.2
  rw [Finset.sum_filter]
  calc ∑ o'' : Fin m, (if o''.castSucc < o' then f o'' else 0)
      = ∑ o'' : Fin m, (fun i => if i < o'.1 then (if h : i < m then f ⟨i, h⟩ else 0) else 0) o''.1 :=
        Finset.sum_congr rfl fun o'' _ => by simp [Fin.lt_def, o''.2]
    _ = ∑ i ∈ Finset.range m, (if i < o'.1 then (if h : i < m then f ⟨i, h⟩ else 0) else 0) :=
        Fin.sum_univ_eq_sum_range (fun i => if i < o'.1 then (if h : i < m then f ⟨i, h⟩ else 0) else 0) m
    _ = _ := by
        rw [← Finset.sum_filter]
        congr 1
        ext i
        simp only [Finset.mem_filter, Finset.mem_range]
        omega

end Fin
