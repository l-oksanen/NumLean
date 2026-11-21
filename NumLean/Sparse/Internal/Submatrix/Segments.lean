module

public import NumLean.Sparse.Internal.Submatrix.Formula
public import NumLean.Mathlib.Data.Fintype.Fin
public import NumLean.Sparse.Internal.Submatrix.Rank
public import NumLean.Tensor.Internal.Offsets.Select.Formula

/-!
# The formula of the submatrix, segment by segment

`Internal.submatrixFormula L outerSel innerSel` (`Formula.lean`) is defined by the linear positions
`o' * innerSel.nnz + n'` of the stored entries of the submatrix. Here is the form that the kernel computes:
the stored positions of `L` that it keeps, segment by segment. They are the segmented selection of
`Tensor/Internal/Offsets/Select/Formula.lean` on the pointers (`pointerOffsets`), the inner indices (`indexMap`), the
positions of `outerSel` (`positionMap`) and the rank table of `innerSel` (`rankOffsets`): in the segment `outerSel[o']`
the kept positions are those whose inner index is in `innerSel` (`keptInSegment`, `mem_segment_selection_iff`),
in stored order, and the sources of the submatrix are these lists one after the other (`keptSources`). Then the submatrix has one stored entry per source
(`nnz_submatrixFormula`), the pointer `o'` is the number of sources in the segments before `o'`
(`getElem_pointers_submatrixFormula`), the inner index of the entry `t` is the rank in `innerSel` of the
inner index of its source (`getElem_indices_submatrixFormula`), and its value is the value of its source
(`getElem_values_submatrixFormula`).

The heart is `map_val_keptPositions`: the kept linear positions, in increasing order, are the sources mapped
to `o' * innerSel.nnz + rank`. Both lists are strictly increasing (within a segment the inner indices
increase and the rank is strictly monotone on the members of `innerSel`) and they have the same members.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

variable {nOuter nInner : Nat}

open SparseVector.Pattern.Internal Tensor.Offsets.Internal

namespace Internal

variable (p : CompressedPattern nOuter nInner) in
/-- The pointers of `p` as offsets of the `nOuter` segments into the `nnz` stored positions. -/
abbrev pointerOffsets : Tensor.Offsets nOuter p.nnz := ⟨p.pointers, p.pointersValid, p.getElem_pointers_last⟩

variable (p : CompressedPattern nOuter nInner) in
/-- The inner indices of `p` as a lookup map into `Fin nInner`. -/
abbrev indexMap : Tensor.LookupMap p.nnz nInner := ⟨p.indices, p.bounded⟩

variable (p : CompressedPattern nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
  (innerSel : SparseVector.Pattern nInner)

/-- The positions that the submatrix keeps from the segment `o` (`keptInSegment` of the pointers, the inner indices
and the rank table of `innerSel`): the stored positions of the segment whose inner index is in `innerSel`. -/
theorem mem_segment_selection_iff (o : Fin nOuter) (k : Fin p.nnz) :
    k ∈ keptInSegment (pointerOffsets p) (indexMap p) (rankOffsets innerSel) o ↔
      p.start o ≤ k.1 ∧ k.1 < p.stop o ∧ p.indices[k] ∈ innerSel := by
  rw [mem_keptInSegment_iff]
  exact and_congr Iff.rfl (and_congr Iff.rfl (rankOffsets_kept_iff (p := innerSel) ⟨p.indices[k], p.bounded k⟩))

/-- An inner index of `p` is a valid index of a rank table over `nInner`. -/
theorem indices_lt_succ (k : Fin p.nnz) : p.indices[k] < nInner + 1 :=
  Nat.lt_succ_of_lt (p.bounded k)

/-- The linear position in the submatrix of a stored position `k`: the rank of its segment in `outerSel`
times `innerSel.nnz` plus the rank of its inner index in `innerSel`. -/
def submatrixLinear (k : Fin p.nnz) : Nat :=
  (rank outerSel)[(p.outer k).1]'(Nat.lt_succ_of_lt (p.outer k).2) * innerSel.nnz +
    (rank innerSel)[p.indices[k]]'(indices_lt_succ p k)

variable {p outerSel innerSel}

/-- A position kept from the segment `outerSel[o']` has the inner index `innerSel[n']`, with `n'` its rank,
and the linear position `o' * innerSel.nnz + n'`. -/
theorem exists_of_mem_segment_selection {o' : Fin outerSel.nnz} {k : Fin p.nnz}
    (hk : k ∈ keptInSegment (pointerOffsets p) (indexMap p) (rankOffsets innerSel) outerSel[o']) :
    ∃ n' : Fin innerSel.nnz, innerSel.indices[n'] = p.indices[k] ∧
      (rank innerSel)[p.indices[k]]'(indices_lt_succ p k) = n'.1 ∧
      submatrixLinear p outerSel innerSel k = o'.1 * innerSel.nnz + n'.1 := by
  obtain ⟨h1, h2, ⟨n', hn'⟩⟩ := (mem_segment_selection_iff p innerSel _ k).1 hk
  have hr : (rank innerSel)[p.indices[k]]'(indices_lt_succ p k) = n'.1 :=
    getElem_rank_getElem_eq n' ⟨p.indices[k], p.bounded k⟩ hn'
  have ho : p.outer k = outerSel[o'] := CompressedPattern.Lemmas.outer_eq_of_mem p k _ h1 h2
  have hro : (rank outerSel)[(p.outer k).1]'(Nat.lt_succ_of_lt (p.outer k).2) = o'.1 := by
    simp only [ho]
    exact getElem_rank_getElem_eq o' outerSel[o'] (by simp)
  refine ⟨n', hn', hr, ?_⟩
  rw [submatrixLinear, hro, hr]

/-- A source of the submatrix lies in a segment `outerSel[o']`, has an inner index `innerSel[n']` with `n'`
its rank, and the linear position `o' * innerSel.nnz + n'`. -/
theorem exists_of_mem_keptSources {k : Fin p.nnz}
    (hk : k ∈ keptSources (pointerOffsets p) (indexMap p) (positionMap outerSel) (rankOffsets innerSel)) :
    ∃ o' : Fin outerSel.nnz, ∃ n' : Fin innerSel.nnz,
      k ∈ keptInSegment (pointerOffsets p) (indexMap p) (rankOffsets innerSel) outerSel[o'] ∧
      innerSel.indices[n'] = p.indices[k] ∧
      (rank innerSel)[p.indices[k]]'(indices_lt_succ p k) = n'.1 ∧
      submatrixLinear p outerSel innerSel k = o'.1 * innerSel.nnz + n'.1 := by
  obtain ⟨o', -, hk⟩ := List.mem_flatMap.1 hk
  obtain ⟨n', h⟩ := exists_of_mem_segment_selection (o' := o') hk
  exact ⟨o', n', hk, h⟩

/-- The linear positions of the sources are strictly increasing: the segments follow each other, and within
a segment the inner indices increase and so do their ranks. -/
theorem pairwise_map_keptSources :
    ((keptSources (pointerOffsets p) (indexMap p) (positionMap outerSel) (rankOffsets innerSel)).map
      (submatrixLinear p outerSel innerSel)).Pairwise (· < ·) := by
  rw [keptSources, List.map_flatMap, List.pairwise_flatMap]
  refine ⟨fun o' _ => ?_, ?_⟩
  · rw [List.pairwise_map]
    refine (pairwise_keptInSegment _ _ _ _).imp_of_mem fun {k k'} hk hk' hlt => ?_
    obtain ⟨n, -, hr, he⟩ := exists_of_mem_segment_selection (o' := o') hk
    obtain ⟨n', -, hr', he'⟩ := exists_of_mem_segment_selection (o' := o') hk'
    obtain ⟨h1, -, hm⟩ := (mem_segment_selection_iff p innerSel _ k).1 hk
    obtain ⟨-, h2, -⟩ := (mem_segment_selection_iff p innerSel _ k').1 hk'
    have hi : p.indices[k] < p.indices[k'] := p.sorted _ k k' h1 hlt h2
    have := rank_lt_rank hm hi (indices_lt_succ p k')
    rw [he, he']
    omega
  · refine (List.pairwise_lt_finRange _).imp fun {o₁ o₂} ho x hx y hy => ?_
    obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
    obtain ⟨k', hk', rfl⟩ := List.mem_map.1 hy
    obtain ⟨n, -, -, he⟩ := exists_of_mem_segment_selection (o' := o₁) hk
    obtain ⟨n', -, -, he'⟩ := exists_of_mem_segment_selection (o' := o₂) hk'
    rw [he, he']
    have hn := n.2
    have : (o₁.1 + 1) * innerSel.nnz ≤ o₂.1 * innerSel.nnz := Nat.mul_le_mul_right _ (Fin.lt_def.1 ho)
    rw [Nat.succ_mul] at this
    omega

end Internal

end CompressedPattern

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {nOuter nInner : Nat}

open SparseVector.Internal SparseVector.Pattern.Internal CompressedPattern.Internal Tensor.Offsets.Internal

namespace Internal

variable (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
  (innerSel : SparseVector.Pattern nInner)

/-- The linear position `o' * innerSel.nnz + n'` splits back into `o'` and `n'`. -/
theorem divNat_modNat_of_val {x : Fin (outerSel.nnz * innerSel.nnz)} {o' : Fin outerSel.nnz}
    {n' : Fin innerSel.nnz} (h : x.1 = o'.1 * innerSel.nnz + n'.1) : x.divNat = o' ∧ x.modNat = n' := by
  have hpos : 0 < innerSel.nnz := Nat.lt_of_le_of_lt (Nat.zero_le _) n'.2
  have e := (Nat.div_mod_unique (a := x.1) (d := o'.1) (c := n'.1) hpos).2
    ⟨by rw [h, Nat.mul_comm]; omega, n'.2⟩
  exact ⟨Fin.ext ((Fin.coe_divNat x).trans e.1), Fin.ext ((Fin.coe_modNat x).trans e.2)⟩

/-- A linear position of the submatrix holds a stored entry exactly when it is the linear position of a
source. -/
theorem storedInSubmatrix_iff (x : Fin (outerSel.nnz * innerSel.nnz)) :
    storedInSubmatrix L outerSel innerSel x = true ↔
      ∃ k ∈ keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel),
        submatrixLinear L.pattern outerSel innerSel k = x.1 := by
  rw [storedInSubmatrix, Option.isSome_iff_exists]
  constructor
  · rintro ⟨k, hk⟩
    obtain ⟨h1, h2, h3⟩ := (CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ k).1 hk
    have h3' : innerSel.indices[x.modNat] = L.pattern.indices[k] :=
      (SparseVector.Lemmas.Pattern.val_getElem innerSel x.modNat).symm.trans h3.symm
    have hmem : k ∈ keptInSegment (pointerOffsets L.pattern) (indexMap L.pattern) (rankOffsets innerSel) outerSel[x.divNat] :=
      (mem_segment_selection_iff _ _ _ _).2 ⟨h1, h2, ⟨x.modNat, h3'⟩⟩
    refine ⟨k, List.mem_flatMap.2 ⟨x.divNat, List.mem_finRange _, hmem⟩, ?_⟩
    obtain ⟨n', -, hr, he⟩ := exists_of_mem_segment_selection hmem
    have hr' := getElem_rank_getElem_eq x.modNat ⟨L.pattern.indices[k], L.pattern.bounded k⟩ h3'
    rw [he, ← hr, hr', Fin.coe_divNat, Fin.coe_modNat]
    exact Nat.div_add_mod' _ _
  · rintro ⟨k, hk, hx⟩
    obtain ⟨o', n', hmem, hn', -, he⟩ := exists_of_mem_keptSources hk
    obtain ⟨hd, hm⟩ := divNat_modNat_of_val outerSel innerSel (hx.symm.trans he)
    obtain ⟨h1, h2, -⟩ := (mem_segment_selection_iff _ _ _ _).1 hmem
    refine ⟨k, (CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ k).2 ⟨?_, ?_, ?_⟩⟩
    · simp only [hd]; exact h1
    · simp only [hd]; exact h2
    · simp only [hm]; exact hn'.symm.trans (SparseVector.Lemmas.Pattern.val_getElem innerSel n').symm

/-- The kept linear positions of the submatrix, in increasing order, are the linear positions of the
sources, segment by segment in stored order: both lists are strictly increasing and have the same
members. -/
theorem map_val_keptPositions :
    (keptPositions (outerSel.nnz * innerSel.nnz) (storedInSubmatrix L outerSel innerSel)).map Fin.val =
      (keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel)).map (submatrixLinear L.pattern outerSel innerSel) := by
  refine List.Pairwise.eq_of_mem_iff ((pairwise_keptPositions _ _).map _ fun _ _ h => h)
    pairwise_map_keptSources fun r => ?_
  simp only [List.mem_map, mem_keptPositions, storedInSubmatrix_iff]
  constructor
  · rintro ⟨x, ⟨k, hk, he⟩, rfl⟩
    exact ⟨k, hk, he⟩
  · rintro ⟨k, hk, rfl⟩
    obtain ⟨o', n', -, -, -, he⟩ := exists_of_mem_keptSources hk
    have hlt : submatrixLinear L.pattern outerSel innerSel k < outerSel.nnz * innerSel.nnz := by
      rw [he]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right o'.2 n'.2
    exact ⟨⟨_, hlt⟩, ⟨k, hk, rfl⟩, rfl⟩

/-- The submatrix keeps one linear position per source. -/
theorem length_keptPositions_storedInSubmatrix :
    (keptPositions (outerSel.nnz * innerSel.nnz) (storedInSubmatrix L outerSel innerSel)).length =
      (keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel)).length := by
  simpa using congrArg List.length (map_val_keptPositions L outerSel innerSel)

/-- The kept linear position `t` is the linear position of the source `t`. -/
theorem val_getElem_keptPositions (t : Nat)
    (ht : t < (keptPositions (outerSel.nnz * innerSel.nnz) (storedInSubmatrix L outerSel innerSel)).length) :
    ((keptPositions (outerSel.nnz * innerSel.nnz) (storedInSubmatrix L outerSel innerSel))[t]).1 =
      submatrixLinear L.pattern outerSel innerSel ((keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel))[t]'
        (length_keptPositions_storedInSubmatrix L outerSel innerSel ▸ ht)) := by
  have e := List.getElem_of_eq (map_val_keptPositions L outerSel innerSel) (by simpa using ht)
  simpa using e

/-- The linear position of a source, modulo `innerSel.nnz`, is the rank of its inner index. -/
theorem submatrixLinear_mod {k : Fin L.pattern.nnz} (hk : k ∈ keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel)) :
    submatrixLinear L.pattern outerSel innerSel k % innerSel.nnz =
      (rank innerSel)[L.pattern.indices[k]]'(indices_lt_succ L.pattern k) := by
  obtain ⟨o', n', -, -, hr, he⟩ := exists_of_mem_keptSources hk
  rw [he, hr, Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt n'.2]

/-- The submatrix has one stored entry per source. -/
theorem nnz_submatrixFormula [Zero X] :
    (submatrixFormula L outerSel innerSel).pattern.nnz = (keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel)).length :=
  length_keptPositions_storedInSubmatrix L outerSel innerSel

/-- The inner index of the entry `t` of the submatrix is the rank in `innerSel` of the inner index of its
source. -/
theorem getElem_indices_submatrixFormula [Zero X] (t : Fin (submatrixFormula L outerSel innerSel).pattern.nnz) :
    (submatrixFormula L outerSel innerSel).pattern.indices[t] =
      (rank innerSel)[L.pattern.indices[(keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel))[t.1]'
        (nnz_submatrixFormula L outerSel innerSel ▸ t.2)]]'(indices_lt_succ _ _) := by
  refine (CompressedPattern.Lemmas.getElem_indices_ofLinear (submatrixLinearPattern L outerSel innerSel) t).trans ?_
  refine (congrArg (· % innerSel.nnz) (getElem_keptIndices _ _ ⟨t.1, t.2⟩)).trans ?_
  simp only [Fin.getElem_fin]
  rw [val_getElem_keptPositions]
  exact submatrixLinear_mod L outerSel innerSel (List.getElem_mem _)

/-- The value of the entry `t` of the submatrix is the value of its source: moved, never added. -/
theorem getElem_values_submatrixFormula [Zero X] (t : Fin (submatrixFormula L outerSel innerSel).pattern.nnz) :
    (submatrixFormula L outerSel innerSel).values[t] =
      L.values[(keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel))[t.1]'
        (nnz_submatrixFormula L outerSel innerSel ▸ t.2)] := by
  refine (Tensor.Lemmas.getElem_ofFn _ t).trans ?_
  have ht : t.1 < (keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel)).length :=
    nnz_submatrixFormula L outerSel innerSel ▸ t.2
  have hs := List.getElem_mem ht
  obtain ⟨o', n', hmem, hn', -, he⟩ := exists_of_mem_keptSources hs
  obtain ⟨h1, h2, -⟩ := (mem_segment_selection_iff _ _ _ _).1 hmem
  have key : ∀ r : Fin (outerSel.nnz * innerSel.nnz), r.1 = o'.1 * innerSel.nnz + n'.1 →
      L.get outerSel[r.divNat] innerSel[r.modNat] =
        L.values[(keptSources (pointerOffsets L.pattern) (indexMap L.pattern) (positionMap outerSel) (rankOffsets innerSel))[t.1]] := by
    intro r hr
    obtain ⟨hd, hm⟩ := divNat_modNat_of_val outerSel innerSel hr
    simp only [hd, hm]
    exact CompressedLayout.Lemmas.get_of_find_eq_some L _ _ _ ((CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ _).2
      ⟨h1, h2, hn'.symm.trans (SparseVector.Lemmas.Pattern.val_getElem innerSel n').symm⟩)
  exact key _ ((val_getElem_keptPositions L outerSel innerSel t.1 t.2).trans he)

/-- The pointer `o'` of the submatrix is the number of sources in the segments before `o'`. -/
theorem getElem_pointers_submatrixFormula [Zero X] (o' : Fin (outerSel.nnz + 1)) :
    (submatrixFormula L outerSel innerSel).pattern.pointers[o'] =
      ∑ o'' : Fin outerSel.nnz with o''.castSucc < o',
        (keptInSegment (pointerOffsets L.pattern) (indexMap L.pattern) (rankOffsets innerSel) outerSel[o'']).length := by
  change (Tensor.countOffsets outerSel.nnz
    (CompressedPattern.Internal.outerOfLinear (submatrixLinearPattern L outerSel innerSel))
    (CompressedPattern.Internal.bounded_outerOfLinear _))[o'] = _
  rw [Tensor.Lemmas.getElem_countOffsets]
  simp only [CompressedPattern.Internal.outerOfLinear, IndexArray.Lemmas.getElem_map]
  change (Finset.univ.filter fun k : Fin (keptPositions (outerSel.nnz * innerSel.nnz)
    (storedInSubmatrix L outerSel innerSel)).length =>
      (keptIndices _ (storedInSubmatrix L outerSel innerSel))[k] / innerSel.nnz < o'.1).card = _
  simp only [getElem_keptIndices, Fin.getElem_fin]
  rw [List.card_filter_getElem (P := fun x : Fin (outerSel.nnz * innerSel.nnz) => x.1 / innerSel.nnz < o'.1)]
  have e : ∀ l : List (Fin (outerSel.nnz * innerSel.nnz)),
      (l.filter fun x => decide (x.1 / innerSel.nnz < o'.1)).length =
        ((l.map Fin.val).filter fun r => decide (r / innerSel.nnz < o'.1)).length := by
    intro l
    rw [List.filter_map, List.length_map]
    rfl
  rw [e, map_val_keptPositions, List.filter_map, List.length_map, keptSources, List.filter_flatMap,
    List.length_flatMap, Finset.sum_filter, Fin.sum_univ_def]
  refine congrArg List.sum (List.map_congr_left fun o'' _ => ?_)
  rw [List.filter_congr (q := fun _ => decide (o''.castSucc < o')) fun k hk => ?_]
  · by_cases h : o''.castSucc < o' <;> simp [h]
  · obtain ⟨n', -, -, he⟩ := exists_of_mem_segment_selection hk
    have hpos : 0 < innerSel.nnz := Nat.lt_of_le_of_lt (Nat.zero_le _) n'.2
    have hd := ((Nat.div_mod_unique (a := o''.1 * innerSel.nnz + n'.1) (d := o''.1) (c := n'.1) hpos).2
      ⟨by rw [Nat.mul_comm]; omega, n'.2⟩).1
    simp [he, hd, Fin.lt_def]

end Internal

end CompressedLayout

end NumLean
