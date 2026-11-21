module

public import NumLean.Tensor.Lookup
public import NumLean.Tensor.Internal.Compressed.SegmentLoop
public import NumLean.Storage.Internal.IndexArray.KernelsSpec

/-!
# The search for a value in one segment of `Offsets`

`searchSegment` looks up the value `v` among the values of the segment `s` of some `Offsets` over an `IndexArray` of
values (the stored inner indices of a compressed matrix), read from the raw stores of the offsets (`sp`) and of the values
(`sx`) at `USize` positions: the search with a sentinel `IndexArray.Internal.searchSorted` (the bisection
`lowerBoundLoop`, then one comparison of the entry at the lower bound with `v`) on `sp[s] ≤ k < min sp[s + 1] nx`. It
is the inner search of the kernels that probe a segment from their loops (the diagonal of a square compressed matrix, the
transposed entry of the symmetry check) and of the element read `A[i, j]` (`Tensor/Internal/Compressed/Get.lean`): it
neither dispatches nor allocates, so it answers a `USize`, with the sentinel `nx` (the number of values) for a value
that is not there. The entries are compared as `USize`s, so there is no truncation through `ofNat` into the entry type
and no `Nat` operation in the loop.

`toNat_searchSegment` is its specification on stores linked to `o : Offsets nSegments nValues` and `values : IndexArray
nValues` (`hlp`, `hlx`), when `nSegments + 1`, `nValues` and `nInner` are below `USize.size` and the values are below
`nInner`: the position that `values.findSorted (o.start s) (o.finish s) v` finds, or `nValues` if it finds none. The
values are below `nInner`, so `toUSize` is exact on them, and the search is `findSortedFn` on their entries
(`toNat_searchSorted`); `findSorted_eq_findSortedFn` writes `IndexArray.findSorted` as the same bisection. The offsets
need not be read as pointers of any pattern, and the values need not be sorted for this equation: `findSorted` is the
bisection on every input, and it finds the position of `v` in the segment when the values are sorted there.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Offsets.Internal

open IndexInteger IndexArray.Internal

/-- The stored position of the value `v` in the segment `o`, read from the stores of the offsets `sp` and of the
values `sx` with `nx` values: `searchSorted` on `lo := sp[o] ≤ k < hi`, with `hi := min sp[o + 1] nx`, so `r` if the
lower bound `r` of `v` has `r < hi` and `sx[r] = v`, and the sentinel `nx` otherwise. Neither dispatch nor allocation;
`ho` asks that `sp[o + 1]` can be read. -/
@[inline] def searchSegment {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (sp : Store ι)
    (sx : Store κ) (nx : USize) (hnx : nx.toNat ≤ size sx) (o : USize) (ho : o.toNat + 1 < size sp)
    (v : USize) : USize :=
  let lo := toUSize (IndexInteger.uget sp o (by omega))
  let hi := min (toUSize (IndexInteger.uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) ho))) nx
  searchSorted sx nx lo hi (Nat.le_trans (CompressedPattern.Internal.toNat_min_le _ _) hnx) v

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
    have := CompressedPattern.Internal.toNat_min_le
      (toUSize (IndexInteger.uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) ho))) nx
    split <;> omega
  · exact Nat.le_refl _

/-- `IndexArray.findSorted` is the bisection `findSortedFn` on the entries, on every input. -/
theorem findSorted_eq_findSortedFn {n : Nat} (values : IndexArray n) (start stop v : Nat) :
    values.findSorted start stop v = findSortedFn n start stop (entry values) v := by
  with_unfolding_all exact IndexArray.Internal.findSorted_eq values start stop v

/-- The offset `s + 1` of the segment `s < nSegments`, at the position `s.toUSize + 1`, can be read from the store of the
offsets. -/
theorem toNat_toUSize_add_one_lt_size {ι : Type} [IndexInteger ι] {nSegments : Nat} {sp : Store ι}
    (hp : size sp = nSegments + 1) (hnSegments : nSegments + 1 < USize.size) (s : Fin nSegments) :
    s.1.toUSize.toNat + 1 < size sp := by
  rw [USize.toNat_toUSize_of_lt _ (by omega), hp]
  exact Nat.succ_lt_succ s.2

variable {nSegments nValues nInner : Nat} {ι κ : Type} [IndexInteger ι] [IndexInteger κ]
  {sp : Store ι} {hp : size sp = nSegments + 1} {sx : Store κ} {hx : size sx = nValues}

/-- Through the link `hlp`, the offset `i` read as a `USize` is entry `i` of the offsets: the offsets are at most
`nValues`, which fits a `USize`. -/
theorem toNat_toUSize_uget_table (o : Offsets nSegments nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hnValues : nValues < USize.size) (i : USize)
    (hi : i.toNat < size sp) :
    (toUSize (IndexInteger.uget sp i hi)).toNat = o.table[i.toNat]'(hp ▸ hi) := by
  have he : toNat (IndexInteger.uget sp i hi) = o.table[i.toNat]'(hp ▸ hi) := toNat_uget_eq_entry hlp i hi
  have hle := o.valid.getElem_le ⟨i.toNat, hp ▸ hi⟩
  rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_of_le_of_lt hle hnValues), he]

/-- **The search in a segment.** On stores linked to `o` and `values` (`hlp`, `hlx`), with `nx = nValues`, `nSegments + 1`,
`nValues` and `nInner` below `USize.size` and the values below `nInner`, the search for `v` in the segment `s` answers
the position that `values.findSorted (o.start s) (o.finish s) v` finds, or `nValues` if it finds none. -/
theorem toNat_searchSegment (o : Offsets nSegments nValues) (values : IndexArray nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hlx : Quot.mk _ (wrap sx hx) = values)
    (hvalues : values.Bounded nInner) (hnSegments : nSegments + 1 < USize.size)
    (hnInner : nInner < USize.size) {nx : USize} (hnx : nx.toNat = nValues) (s : Fin nSegments)
    (v : Fin nInner) :
    (searchSegment sp sx nx (hnx.trans hx.symm).le s.1.toUSize
        (toNat_toUSize_add_one_lt_size hp hnSegments s) v.1.toUSize).toNat =
      match values.findSorted (o.start s) (o.finish s) v.1 with
      | some k => k.1
      | none => nValues := by
  have hnValues : nValues < USize.size := hnx ▸ nx.toNat_lt_size
  have hs : s.1.toUSize.toNat = s.1 := USize.toNat_toUSize_of_lt _ (by omega)
  have hlt : s.1.toUSize < nSegments.toUSize := USize.lt_iff_toNat_lt.mpr (by
    rw [hs, USize.toNat_toUSize_of_lt _ (by omega)]; exact s.2)
  have h1 : (s.1.toUSize + 1).toNat = s.1 + 1 := by
    rw [USize.toNat_add_one_of_lt hlt, hs]
  have hlo : (toUSize (IndexInteger.uget sp s.1.toUSize (by omega))).toNat = o.start s := by
    rw [toNat_toUSize_uget_table o hlp hnValues]
    simp only [hs]
    rfl
  have hnext : (toUSize (IndexInteger.uget sp (s.1.toUSize + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le s.1.toUSize)
      (toNat_toUSize_add_one_lt_size hp hnSegments s)))).toNat = o.finish s := by
    rw [toNat_toUSize_uget_table o hlp hnValues]
    simp only [h1]
    rfl
  have hhi : (min (toUSize (IndexInteger.uget sp (s.1.toUSize + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le s.1.toUSize)
      (toNat_toUSize_add_one_lt_size hp hnSegments s)))) nx).toNat = o.finish s := by
    have hle : toUSize (IndexInteger.uget sp (s.1.toUSize + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le s.1.toUSize)
        (toNat_toUSize_add_one_lt_size hp hnSegments s))) ≤ nx :=
      USize.le_iff_toNat_le.mpr (by rw [hnext, hnx]; exact o.valid.getElem_le s.succ)
    show (if _ ≤ nx then _ else nx).toNat = _
    simp only [hle, ↓reduceIte, hnext]
  have h := toNat_searchSorted hlx (fun i => Nat.lt_trans (hvalues i) hnInner) hnx
    (toUSize (IndexInteger.uget sp s.1.toUSize (by omega)))
    (min (toUSize (IndexInteger.uget sp (s.1.toUSize + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le s.1.toUSize)
      (toNat_toUSize_add_one_lt_size hp hnSegments s)))) nx)
    (Nat.le_trans (CompressedPattern.Internal.toNat_min_le _ _) (hnx.trans hx.symm).le) v.1.toUSize
  have hv : v.1.toUSize.toNat = v.1 := USize.toNat_toUSize_of_lt _ (Nat.lt_trans v.2 hnInner)
  rw [findSorted_eq_findSortedFn, ← hlo, ← hhi]
  refine h.trans ?_
  rw [hv]
  -- the two `match`es are the statements' own matchers
  rcases findSortedFn nValues _ _ (entry values) v.1 with _ | k <;> rfl

end Tensor.Offsets.Internal

end NumLean
