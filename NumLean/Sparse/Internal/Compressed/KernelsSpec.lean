/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Compressed.Kernels

/-!
# A result of the kernel of `compressByInner` is the formula

`Internal.compressByInnerKernel_eq` (`Kernels.lean`): on a store linked to the inner indices of `L`, a result of
`compressByInnerKernel` is `Internal.compressByInnerFormula L` (`Formula.lean`): the same number of entries (the
length of the kept positions), the same pointers (both count the inner indices), the same indices (the segments of
the stored positions along the sort) and the same values (gathered through the permutation). It is proved by
`eq_of_entries` and `linear_eq_keptPositions_of_sort` of `Formula.lean`.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {a b : Nat}

open SparseVector.Internal CompressedPattern CooTensor.Internal IndexInteger IndexArray.Internal Tensor
open NumLean.Tensor.Lemmas

variable {ι : Type} [IndexInteger ι]

/-- The pointers that two numbers `x, y ≤ N` give are equal when the positions below `N` below them
agree. -/
private theorem eq_of_lt_iff {x y N : Nat} (hx : x ≤ N) (hy : y ≤ N)
    (h : ∀ j, j < N → (j < x ↔ j < y)) : x = y := by
  rcases Nat.lt_trichotomy x y with c | c | c
  · exact absurd ((h x (by omega)).2 c) (Nat.lt_irrefl x)
  · exact c
  · exact absurd ((h y (by omega)).1 c) (Nat.lt_irrefl y)

/-- The kept positions of the formula, at a position `j` of the sort: the inner-major position of the
stored position `perm j`, so its quotient by `a` is the inner index and its remainder the segment. -/
private theorem kept_div_mod (L : CompressedLayout X a b) {σ : Fin L.pattern.nnz → Fin L.pattern.nnz}
    (hσ : Tensor.StableSortOf (fun k => L.pattern.indices.table[k]) σ) (j : Nat) (hj : j < L.pattern.nnz)
    (hj' : j < (keptPositions (b * a) (Internal.storedByInner L)).length) :
    ((keptPositions (b * a) (Internal.storedByInner L))[j]).divNat =
        ⟨L.pattern.indices.table[σ ⟨j, hj⟩], L.pattern.indices.bounded _⟩ ∧
      ((keptPositions (b * a) (Internal.storedByInner L))[j]).modNat = L.pattern.pointers.segmentOf (σ ⟨j, hj⟩) := by
  have e := List.getElem_of_eq (Internal.linear_eq_keptPositions_of_sort L hσ).symm hj'
  rw [List.getElem_ofFn] at e
  rw [e]
  exact Internal.divNat_modNat_toFin _ _

/-- A result of `compressByInnerKernel` is the formula: the same number of entries (the length of the kept
positions), the same pointers (both count the inner indices), the same indices (the segments of the stored
positions along the sort) and the same values (the stored values along the sort). -/
theorem Internal.compressByInnerKernel_eq [Zero X] (L : CompressedLayout X a b) (s : Store ι)
    (hs : size s = L.pattern.nnz) (hn : L.pattern.nnz < USize.size)
    (hx : Quot.mk _ (wrap s hs) = L.pattern.indices.table) {r : CompressedLayout X b a}
    (h : Internal.compressByInnerKernel L s hs hn hx = some r) : r = Internal.compressByInnerFormula L := by
  unfold Internal.compressByInnerKernel at h
  split at h
  · cases h
  · rename_i perm hperm
    injection h with h
    subst h
    have hσ := Internal.stableSortOf_radixSortAt? L s hs hx hperm
    have hlen := Internal.length_keptPositions_storedByInner L hσ
    refine Internal.eq_of_entries hlen.symm (fun t => ?_) (fun j => ?_) (fun j => ?_)
    · -- the pointers: both count the inner indices, the second along the sort
      show (Tensor.countOffsets b L.pattern.indices.table L.pattern.indices.bounded)[t] =
        (CompressedPattern.Internal.pointersOfLinear (Internal.patternByInner L))[t]
      refine eq_of_lt_iff ((Tensor.Lemmas.offsetsValid_countOffsets _ _ _).getElem_le t)
        (hlen ▸ (Tensor.Lemmas.offsetsValid_countOffsets _ _ _).getElem_le t) fun j hj => ?_
      have hj' : j < (Internal.patternByInner L).nnz := by
        show j < (keptPositions (b * a) (Internal.storedByInner L)).length
        rw [hlen]; exact hj
      have hkey : (CompressedPattern.Internal.outerOfLinear (Internal.patternByInner L))[(⟨j, hj'⟩ : Fin _)] =
          L.pattern.indices.table[perm.get ⟨j, hj⟩] := by
        rw [CompressedPattern.Internal.outerOfLinear, IndexArray.Lemmas.getElem_map]
        exact (congrArg (· / a) (getElem_keptIndices _ _ ⟨j, hj'⟩)).trans
          (congrArg Fin.val (kept_div_mod L hσ j hj hj').1)
      rw [Tensor.Lemmas.lt_countOffsets_iff_of_sort L.pattern.indices.bounded hσ t ⟨j, hj⟩, CompressedPattern.Internal.pointersOfLinear,
        Tensor.Lemmas.lt_countOffsets_iff (CompressedPattern.Internal.bounded_outerOfLinear _) (CompressedPattern.Internal.monotone_outerOfLinear _) t ⟨j, hj'⟩, hkey]
    · -- the indices: the segments of the stored positions along the sort
      rw [Tensor.Lemmas.LookupMap.getElem_table_comp, CompressedPattern.Internal.getElem_linearCompiled]
      refine Eq.trans ?_ (CompressedPattern.Internal.getElem_indices_ofLinear (Internal.patternByInner L) ⟨j.1, _⟩).symm
      refine Eq.trans ?_ (congrArg (· % a) (getElem_keptIndices _ _ ⟨j.1, _⟩)).symm
      simp only [Nat.mul_one, Nat.mul_zero, Nat.add_zero]
      exact (congrArg Fin.val (kept_div_mod L hσ j.1 j.2 _).2).symm
    · -- the values: the stored values along the sort
      rw [Tensor.Internal.getElem_gatherTensor]
      refine Eq.trans ?_ (Tensor.Lemmas.getElem_ofFn _ _).symm
      have hj' : j.1 < (keptPositions (b * a) (Internal.storedByInner L)).length := by
        rw [hlen]; exact j.2
      obtain ⟨hd, hm⟩ := kept_div_mod L hσ j.1 j.2 hj'
      have hv : L.get ((keptPositions (b * a) (Internal.storedByInner L))[(⟨j.1, hj'⟩ : Fin _)]).modNat
          ((keptPositions (b * a) (Internal.storedByInner L))[(⟨j.1, hj'⟩ : Fin _)]).divNat =
            L.values[perm.get ⟨j.1, j.2⟩] := by
        rw [Fin.getElem_fin, hd, hm]
        exact CompressedLayout.Lemmas.get_of_find_eq_some L _ _ _ ((CompressedPattern.Lemmas.find_eq_some_iff L.pattern _ _ _).2
          ⟨Tensor.Lemmas.Offsets.start_segmentOf_le L.pattern.pointers _, Tensor.Lemmas.Offsets.lt_finish_segmentOf L.pattern.pointers _, rfl⟩)
      exact hv.symm

end CompressedLayout

end NumLean
