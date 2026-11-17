module

public import NumLean.Sparse.Internal.Compressed.Pattern

/-!
# `CompressedPattern.outer`: the segment of a stored entry

The segment `outer p k` that holds the stored position `k` is the one with
`start ≤ k < stop` (`start_outer_le`, `lt_stop_outer`), and the only one (`outer_eq_of_mem`). The
segments of the stored positions are in order (`outer_mono`).
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- The segment of `k` ends after `k`. -/
theorem lt_stop_outer (k : Fin p.nnz) : k.1 < p.stop (p.outer k) :=
  Fin.find_spec (p := fun o : Fin nOuter => k.1 < p.stop o) (p.exists_lt_stop k)

/-- The segment of `k` starts at or before `k`: the segment before it ends at or before `k`. -/
theorem start_outer_le (k : Fin p.nnz) : p.start (p.outer k) ≤ k.1 := by
  have hmin := fun {j : Fin nOuter} (hj : j < p.outer k) =>
    Fin.find_min (p := fun o : Fin nOuter => k.1 < p.stop o) (p.exists_lt_stop k) hj
  generalize p.outer k = o at hmin ⊢
  rw [start_eq]
  rcases Nat.eq_zero_or_pos o.1 with h0 | hpos
  · have := p.pointersValid.zero
    have e : p.pointers[o.1] = p.pointers[(⟨0, p.pointersValid.size_pos⟩ : Fin (nOuter + 1))] :=
      congrArg p.pointers.get (Fin.ext h0)
    omega
  · have := hmin (j := ⟨o.1 - 1, by omega⟩) (Fin.lt_def.2 (by show o.1 - 1 < o.1; omega))
    rw [stop_eq] at this
    have e : o.1 - 1 + 1 = o.1 := by omega
    simp only [e] at this
    omega

/-- A segment with `start ≤ k < stop` is the segment of `k`. -/
theorem outer_eq_of_mem (k : Fin p.nnz) (o : Fin nOuter) (h1 : p.start o ≤ k.1)
    (h2 : k.1 < p.stop o) : p.outer k = o := by
  rcases lt_trichotomy (p.outer k) o with h | h | h
  · have := p.stop_le_start h
    have := p.lt_stop_outer k
    omega
  · exact h
  · exact absurd h2
      (Fin.find_min (p := fun o : Fin nOuter => k.1 < p.stop o) (p.exists_lt_stop k) h)

/-- The segment of a later stored position is not before the segment of an earlier one. -/
theorem outer_mono {k k' : Fin p.nnz} (h : k ≤ k') : p.outer k ≤ p.outer k' := by
  refine Fin.not_lt.1 fun hlt => ?_
  have := p.stop_le_start hlt
  have := p.start_outer_le k
  have := p.lt_stop_outer k'
  have := Fin.le_def.1 h
  omega

end CompressedPattern

end NumLean
