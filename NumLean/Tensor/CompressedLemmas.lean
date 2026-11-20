module

public import NumLean.Mathlib.Data.Fin.Foldl
public import NumLean.Tensor.Compressed

/-!
# `CompressedPattern.outer`: the segment of a stored entry

The segment `outer p k` that holds the stored position `k` is the one with
`start ≤ k < stop` (`start_outer_le`, `lt_stop_outer`), and the only one (`outer_eq_of_mem`). The
segments of the stored positions are in order (`outer_mono`).

The folds of a compressed layout (`CompressedLayout.foldSegment`, `foldInner`, `foldStored` of `Compressed.lean`)
have the laws of the entries: the inner indices of the stored entries of a segment are distinct
(`innerIndex_segmentPosition_injective`), a stored entry is an entry of the layout
(`get_innerIndex_segmentPosition`), an inner index that is not stored has the entry `0`
(`get_eq_zero_of_not_mem`), and for a commutative monoid the folds that add are sums over the dense entries
(`foldSegment_add_eq_sum`, `foldInner_add_eq_sum`): an index that is not stored contributes `g n 0`, which is `0`.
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
  · have := IndexArray.Lemmas.OffsetsValid.zero p.pointersValid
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

namespace CompressedLayout

universe u w

variable {X : Type u} {nOuter nInner : Nat} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] {Y : Type w}

section Sum

variable {M : Type w} [AddCommMonoid M]

/-- The inner indices of the stored entries of a segment are distinct. -/
theorem innerIndex_segmentPosition_injective (L : CompressedLayout X nOuter nInner)
    (o : Fin nOuter) : Function.Injective fun t => L.innerIndex (L.segmentPosition o t) := by
  intro t t' h
  have h' : L.pattern.indices[L.segmentPosition o t] = L.pattern.indices[L.segmentPosition o t'] :=
    congrArg Fin.val h
  have hlen := L.pattern.start_add_segmentLength o
  have hs := L.pattern.sorted o
  rcases Nat.lt_trichotomy t.1 t'.1 with hl | he | hg
  · exact absurd h' (Nat.ne_of_lt (hs _ _ (by simp [segmentPosition, CompressedPattern.start])
      (Fin.lt_def.2 (by simp [segmentPosition]; omega))
      (by simp only [segmentPosition]; unfold CompressedPattern.stop at hlen; omega)))
  · exact Fin.ext he
  · exact absurd h' (Nat.ne_of_gt (hs _ _ (by simp [segmentPosition, CompressedPattern.start])
      (Fin.lt_def.2 (by simp [segmentPosition]; omega))
      (by simp only [segmentPosition]; unfold CompressedPattern.stop at hlen; omega)))

variable [Zero X]

/-- The stored entries of a segment are entries of the layout. -/
theorem get_innerIndex_segmentPosition (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (t : Fin (L.pattern.segmentLength o)) :
    L.get o (L.innerIndex (L.segmentPosition o t)) = L.values[L.segmentPosition o t] := by
  have hlen := L.pattern.start_add_segmentLength o
  refine L.get_of_find_eq_some o _ _ ((L.pattern.find_eq_some_iff o _ _).2 ⟨?_, ?_, rfl⟩)
  · simp [segmentPosition]
  · simp only [segmentPosition]; omega

/-- An inner index that is not the index of a stored entry of the segment `o` has the entry `0`. -/
theorem get_eq_zero_of_not_mem (L : CompressedLayout X nOuter nInner) (o : Fin nOuter)
    (n : Fin nInner)
    (hn : n ∉ Finset.univ.image fun t => L.innerIndex (L.segmentPosition o t)) : L.get o n = 0 := by
  refine L.get_of_find_eq_none o n ((L.pattern.find_eq_none_iff o n).2 fun k hk1 hk2 hk => hn ?_)
  have hlen := L.pattern.start_add_segmentLength o
  refine Finset.mem_image.2 ⟨⟨k.1 - L.pattern.start o, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
  have e : L.segmentPosition o ⟨k.1 - L.pattern.start o, by omega⟩ = k :=
    Fin.ext (by simp [segmentPosition]; omega)
  simp [e, innerIndex, hk]

/-- A fold over a segment that adds `g n v` is the sum of `g n` at the entries of the segment `o`
over all the inner indices: the stored ones are visited once each, and the others contribute
`g n 0 = 0`. -/
theorem foldSegment_add_eq_sum (L : CompressedLayout X nOuter nInner) (o : Fin nOuter) (a : M)
    (g : Fin nInner → X → M) (hg : ∀ n, g n 0 = 0) :
    L.foldSegment o a (fun acc n v => acc + g n v) = a + ∑ n : Fin nInner, g n (L.get o n) := by
  rw [foldSegment, Fin.foldl_add_eq_add_sum]
  congr 1
  simp_rw [← L.get_innerIndex_segmentPosition o]
  rw [← Finset.sum_image (f := fun n => g n (L.get o n))
    fun t _ t' _ h => L.innerIndex_segmentPosition_injective o h]
  exact Finset.sum_subset (Finset.subset_univ _) fun n _ hn => by
    rw [L.get_eq_zero_of_not_mem o n hn, hg]

/-- A fold over the entries of the inner index `n` that adds `g o v` is the sum of `g o` at the
entries `(o, n)` over all the segments. -/
theorem foldInner_add_eq_sum (L : CompressedLayout X nOuter nInner) (n : Fin nInner) (a : M)
    (g : Fin nOuter → X → M) (hg : ∀ o, g o 0 = 0) :
    L.foldInner n a (fun acc o v => acc + g o v) = a + ∑ o : Fin nOuter, g o (L.get o n) := by
  have step : ∀ (o : Fin nOuter) (acc : M),
      L.foldSegment o acc (fun acc' n' v => if n' = n then acc' + g o v else acc') =
        acc + g o (L.get o n) := by
    intro o acc
    have e : (fun acc' n' v => if n' = n then acc' + g o v else acc') =
        fun acc' n' v => acc' + (if n' = n then g o v else 0) := by
      funext acc' n' v; split_ifs <;> simp
    rw [e, L.foldSegment_add_eq_sum o acc (fun n' v => if n' = n then g o v else 0)
      (fun n' => by split_ifs <;> simp [hg]), Finset.sum_ite_eq']
    simp
  rw [foldInner]
  simp_rw [step]
  exact Fin.foldl_add_eq_add_sum nOuter a _

end Sum

end CompressedLayout

end NumLean
