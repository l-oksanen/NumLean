module

public import NumLean.Tensor.Internal.Compressed.SegmentLoop
public import NumLean.Storage.Internal.IndexArray.KernelsSpec

/-!
# The search for an inner index in one segment

`searchSegment` looks up the inner index `v` among the stored entries of the segment `o`, read from the
raw stores of the pointers (`sp`) and of the indices (`sx`) at `USize` positions: the search with a sentinel
`IndexArray.Internal.searchSorted` (the bisection `lowerBoundLoop`, then one comparison of the entry at the
lower bound with `v`) on `sp[o] ≤ k < min sp[o + 1] nx`. It is the inner search of the kernels that probe a
segment from their loops (the diagonal of a square compressed matrix, the transposed entry of the symmetry
check) and of the element read `A[i, j]` (`Tensor/Internal/Compressed/Get.lean`): it neither dispatches nor
allocates, so it answers a `USize`, with the sentinel `nx` (the number of stored entries) for an index that
is not stored. The entries are compared as `USize`s, so there is no truncation through `ofNat` into the
entry type and no `Nat` operation in the loop.

`toNat_searchSegment` is its specification on stores linked to a pattern `p` (`hlp`, `hlx`), when
`nOuter + 1`, `p.nnz` and `nInner` are below `USize.size`: the position that `p.find o v` finds, or `p.nnz`
if it finds none. The stored indices are below `nInner`, so `toUSize` is exact on them, and the search is
`findSortedFn` on their values (`toNat_searchSorted`); `find_eq_findSortedFn` writes `find` as the same
bisection.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

/-- The stored position of the inner index `v` in the segment `o`, read from the stores of the pointers
`sp` and of the indices `sx` with `nx` stored entries: `searchSorted` on `lo := sp[o] ≤ k < hi`, with
`hi := min sp[o + 1] nx`, so `r` if the lower bound `r` of `v` has `r < hi` and `sx[r] = v`, and the
sentinel `nx` otherwise. Neither dispatch nor allocation; `ho` asks that `sp[o + 1]` can be read. -/
@[inline] def searchSegment {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (sp : Store ι)
    (sx : Store κ) (nx : USize) (hnx : nx.toNat ≤ size sx) (o : USize) (ho : o.toNat + 1 < size sp)
    (v : USize) : USize :=
  let lo := toUSize (uget sp o (by omega))
  let hi := min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) ho))) nx
  searchSorted sx nx lo hi (Nat.le_trans (toNat_min_le _ _) hnx) v

/-- The answer of `searchSegment` is at most the sentinel `nx`, on every input: a found position is
below the clamped end of the segment. -/
theorem toNat_searchSegment_le {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (sp : Store ι)
    (sx : Store κ) (nx : USize) (hnx : nx.toNat ≤ size sx) (o : USize) (ho : o.toNat + 1 < size sp)
    (v : USize) : (searchSegment sp sx nx hnx o ho v).toNat ≤ nx.toNat := by
  unfold searchSegment searchSorted
  simp only
  split
  · rename_i hr
    have := USize.lt_iff_toNat_lt.mp hr
    have := toNat_min_le (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) ho))) nx
    split <;> omega
  · exact Nat.le_refl _

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- `find` is the bisection `findSortedFn` on the entries of the indices in the segment `o`: both find
exactly the positions of the segment with the index `n`, the indices being sorted there. -/
theorem find_eq_findSortedFn (o : Fin nOuter) (n : Nat) :
    p.find o n = findSortedFn p.nnz (p.start o) (p.stop o) (entry p.indices) n := by
  apply Option.ext
  intro k
  exact (CompressedPattern.Lemmas.find_eq_some_iff p o n k).trans
    (findSortedFn_eq_some_iff (f := entry p.indices) (p.sorted o) n k).symm

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {sp : Store ι} {hp : size sp = nOuter + 1}
  {sx : Store κ} {hx : size sx = p.nnz}

/-- The search in the segment `o` read from the stores, at a `USize` segment `o < nOuter` and a `USize`
value `v`: the position that `p.find o v` finds, or `p.nnz`. The form that a segment loop uses. -/
theorem toNat_searchSegment_of_lt (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = p.indices) (hnOuter : nOuter + 1 < USize.size)
    (hnInner : nInner < USize.size) {nx : USize} (hnx : nx.toNat = p.nnz) (hnxs : nx.toNat ≤ size sx)
    (o : USize) (ho : o.toNat < nOuter) (hos : o.toNat + 1 < size sp) (v : USize) :
    (searchSegment sp sx nx hnxs o hos v).toNat =
      match p.find ⟨o.toNat, ho⟩ v.toNat with
      | some k => k.1
      | none => p.nnz := by
  have hnnz : p.nnz < USize.size := hnx ▸ nx.toNat_lt_size
  -- the range of the segment
  have hno : (nOuter.toUSize).toNat = nOuter := USize.toNat_toUSize_of_lt _ (by omega)
  have hoo : o < nOuter.toUSize := USize.lt_iff_toNat_lt.mpr (by rw [hno]; exact ho)
  have hlo : (toUSize (uget sp o (by omega))).toNat = p.start ⟨o.toNat, ho⟩ :=
    toNat_toUSize_uget_pointers p hlp hnnz o _
  have hhi : (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) hos))) nx).toNat =
      p.stop ⟨o.toNat, ho⟩ :=
    toNat_min_toUSize_uget_pointers p hlp hno hnx hoo _
  -- `find` is the same search on the entries of the indices
  have h := toNat_searchSorted hlx (fun i => Nat.lt_trans (p.bounded i) hnInner) hnx
    (toUSize (uget sp o (by omega)))
    (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) hos))) nx)
    (Nat.le_trans (toNat_min_le _ _) hnxs) v
  rw [find_eq_findSortedFn, ← hlo, ← hhi]
  refine h.trans ?_
  -- the two `match`es are the statements' own matchers
  rcases findSortedFn p.nnz _ _ (entry p.indices) v.toNat with _ | k <;> rfl

/-- The pointer after the segment `o < nOuter`, at the position `o.toUSize + 1`, can be read from the
store of the pointers. -/
theorem toNat_toUSize_add_one_lt_size (hp : size sp = nOuter + 1) (hnOuter : nOuter + 1 < USize.size)
    (o : Fin nOuter) : o.1.toUSize.toNat + 1 < size sp := by
  rw [USize.toNat_toUSize_of_lt _ (by omega), hp]
  exact Nat.succ_lt_succ o.2

/-- **The search in a segment.** On stores linked to `p` (`hlp`, `hlx`), with `nx = nnz` and `nOuter + 1`,
`nnz` and `nInner` below `USize.size`, the search for the inner index `v` in the segment `o` answers the
position that `p.find o v` finds, or `p.nnz` if the segment does not store `v`. -/
theorem toNat_searchSegment (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = p.indices) (hnOuter : nOuter + 1 < USize.size)
    (hnInner : nInner < USize.size) {nx : USize} (hnx : nx.toNat = p.nnz) (o : Fin nOuter)
    (v : Fin nInner) :
    (searchSegment sp sx nx (hnx.trans hx.symm).le o.1.toUSize
        (toNat_toUSize_add_one_lt_size hp hnOuter o) v.1.toUSize).toNat =
      match p.find o v.1 with
      | some k => k.1
      | none => p.nnz := by
  have ho : o.1.toUSize.toNat < nOuter := by rw [USize.toNat_toUSize_of_lt _ (by omega)]; exact o.2
  have h := toNat_searchSegment_of_lt p hlp hlx hnOuter hnInner hnx (hnx.trans hx.symm).le
    o.1.toUSize ho (toNat_toUSize_add_one_lt_size hp hnOuter o) v.1.toUSize
  have eo : (⟨o.1.toUSize.toNat, ho⟩ : Fin nOuter) = o := Fin.ext (USize.toNat_toUSize_of_lt _ (by omega))
  rw [eo, USize.toNat_toUSize_of_lt _ (by omega)] at h
  exact h

end CompressedPattern.Internal

end NumLean
