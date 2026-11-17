module

public import NumLean.Sparse.Internal.Compressed.SegmentLoop
public import NumLean.Storage.Internal.IndexArray.Kernels

/-!
# The search for an inner index in one segment

`searchSegment` looks up the inner index `v` among the stored entries of the segment `o`, read from the
raw stores of the pointers (`sp`) and of the indices (`sx`) at `USize` positions: the bisection
`IndexArray.Internal.lowerBoundLoop` on `sp[o] ≤ k < min sp[o + 1] nx`, then one comparison of the entry at
the lower bound with `v`. It is the inner search of the kernels that probe a segment from their loops
(the diagonal of a square compressed matrix, the transposed entry of the symmetry check): it neither
dispatches nor allocates, so it answers a `USize`, with the sentinel `nx` (the number of stored entries)
for an index that is not stored. The entries are compared as `USize`s, so there is no truncation through
`ofNat` into the entry type and no `Nat` operation in the loop.

`toNat_searchSegment` is its specification on stores linked to a pattern `p` (`hlp`, `hlx`), when
`nOuter + 1`, `p.nnz` and `nInner` are below `USize.size`: the position that `p.find o v` finds, or `p.nnz`
if it finds none. The stored indices are below `nInner`, so `toUSize` is exact on them, and the
bisection is `lowerBound` on their values (`toNat_lowerBoundLoop`); `find_eq_findSortedFn` writes `find`
as the same bisection (`findSortedFn`).
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

/-- The position `o + 1` of `USize`s is at most `o.toNat + 1`: it is that, or `0` if it wraps around. -/
theorem toNat_add_one_le (o : USize) : (o + 1).toNat ≤ o.toNat + 1 := by
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.mod_le _ _

/-- The stored position of the inner index `v` in the segment `o`, read from the stores of the pointers
`sp` and of the indices `sx` with `nx` stored entries: the bisection on `lo := sp[o] ≤ k < hi`, with
`hi := min sp[o + 1] nx`, for the first entry not below `v`, then `r` if `r < hi` and `sx[r] = v`, and the
sentinel `nx` otherwise. Neither dispatch nor allocation; `ho` asks that `sp[o + 1]` can be read. -/
@[inline] def searchSegment {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (sp : Store ι)
    (sx : Store κ) (nx : USize) (hnx : nx.toNat ≤ size sx) (o : USize) (ho : o.toNat + 1 < size sp)
    (v : USize) : USize :=
  let lo := toUSize (uget sp o (by omega))
  let hi := min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (toNat_add_one_le o) ho))) nx
  have hhi : hi.toNat ≤ size sx := Nat.le_trans (toNat_min_le _ _) hnx
  let r := lowerBoundLoop sx (fun e => decide (toUSize e < v)) lo hi hhi
  if hr : r < hi then
    if toUSize (uget sx r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hhi)) = v then r else nx
  else nx

/-- The answer of `searchSegment` is at most the sentinel `nx`, on every input: a found position is
below the clamped end of the segment. -/
theorem toNat_searchSegment_le {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (sp : Store ι)
    (sx : Store κ) (nx : USize) (hnx : nx.toNat ≤ size sx) (o : USize) (ho : o.toNat + 1 < size sp)
    (v : USize) : (searchSegment sp sx nx hnx o ho v).toNat ≤ nx.toNat := by
  unfold searchSegment
  simp only
  split
  · rename_i hr
    have := USize.lt_iff_toNat_lt.mp hr
    have := toNat_min_le (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (toNat_add_one_le o) ho))) nx
    split <;> omega
  · exact Nat.le_refl _

variable {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)

/-- `find` is the bisection `findSortedFn` on the entries of the indices in the segment `o`: both find
exactly the positions of the segment with the index `n`, the indices being sorted there. -/
theorem find_eq_findSortedFn (o : Fin nOuter) (n : Nat) :
    p.find o n = findSortedFn p.nnz (p.start o) (p.stop o) (entry p.indices) n := by
  apply Option.ext
  intro k
  exact (p.find_eq_some_iff o n k).trans
    (findSortedFn_eq_some_iff (f := entry p.indices) (p.sorted o) n k).symm

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {sp : Store ι} {hp : size sp = nOuter + 1}
  {sx : Store κ} {hx : size sx = p.nnz}

/-- The last step of `searchSegment`, at the lower bound `r` of the range ending at `hi = stop`: `r` if it
is in the range and its index is `v`, `nx = nnz` otherwise, which is `pickAt` on the entries. -/
theorem toNat_pickSegment (hlx : Quot.mk _ (wrap sx hx) = p.indices) (hnInner : nInner < USize.size)
    {nx : USize} (hnx : nx.toNat = p.nnz) {hi : USize} (hhi : hi.toNat ≤ size sx) {stop : Nat}
    (hstop : hi.toNat = stop) (r v : USize) :
    (if hr : r < hi then
        if toUSize (uget sx r (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hr) hhi)) = v then r
        else nx
      else nx).toNat =
      match pickAt p.nnz stop (entry p.indices) v.toNat r.toNat with
      | some k => k.1
      | none => p.nnz := by
  unfold pickAt
  by_cases hlt : r < hi
  · have hlt' := USize.lt_iff_toNat_lt.mp hlt
    have hrs : r.toNat < size sx := by omega
    have hrn : r.toNat < min stop p.nnz := by omega
    have hval : (toUSize (uget sx r hrs)).toNat = entry p.indices ⟨r.toNat, by omega⟩ := by
      rw [toNat_toUSize _ (Nat.lt_trans (toNat_uget_lt_of_entry_lt hlx p.bounded r hrs) hnInner),
        toNat_uget_eq_entry hlx]
    simp only [hlt, ↓reduceDIte, hrn]
    by_cases hv : toUSize (uget sx r hrs) = v
    · have hv' : entry p.indices ⟨r.toNat, by omega⟩ = v.toNat := by rw [← hval, hv]
      simp only [hv, ↓reduceIte, hv']
    · have hv' : ¬ entry p.indices ⟨r.toNat, by omega⟩ = v.toNat := fun h =>
        hv (USize.toNat_inj.mp (by rw [hval, h]))
      simp only [hv, ↓reduceIte, hv', hnx]
  · have hrn : ¬ r.toNat < min stop p.nnz := fun h => hlt (USize.lt_iff_toNat_lt.mpr (by omega))
    simp only [hlt, ↓reduceDIte, hrn, hnx]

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
  have hhi : (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (toNat_add_one_le o) hos))) nx).toNat =
      p.stop ⟨o.toNat, ho⟩ :=
    toNat_min_toUSize_uget_pointers p hlp hno hnx hoo _
  -- the bisection is `lowerBound` on the values of the indices
  have hentry : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) =
      (fun k => if h : k < p.nnz then entry p.indices ⟨k, h⟩ else 0) k.toNat := by
    intro k hk
    rw [toNat_uget_eq_entry hlx]
    simp only [show k.toNat < p.nnz by omega, ↓reduceDIte]
  have hb : ∀ (k : USize) (hk : k.toNat < size sx),
      decide (toUSize (uget sx k hk) < v) = decide (toNat (uget sx k hk) < v.toNat) := by
    intro k hk
    rw [decide_eq_decide, USize.lt_iff_toNat_lt,
      toNat_toUSize _ (Nat.lt_trans (toNat_uget_lt_of_entry_lt hlx p.bounded k hk) hnInner)]
  have hr := toNat_lowerBoundLoop sx (fun e => decide (toUSize e < v)) v.toNat hb
    (fun k => if h : k < p.nnz then entry p.indices ⟨k, h⟩ else 0) hentry
    (toUSize (uget sp o (by omega)))
    (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (toNat_add_one_le o) hos))) nx)
    (Nat.le_trans (toNat_min_le _ _) hnxs)
  have hr' : lowerBound (fun k => if h : k < p.nnz then entry p.indices ⟨k, h⟩ else 0) v.toNat
      (p.start ⟨o.toNat, ho⟩) (p.stop ⟨o.toNat, ho⟩) =
      (lowerBoundLoop sx (fun e => decide (toUSize e < v)) (toUSize (uget sp o (by omega)))
        (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (toNat_add_one_le o) hos))) nx)
        (Nat.le_trans (toNat_min_le _ _) hnxs)).toNat := by
    rw [← hlo, ← hhi]; exact hr.symm
  -- `find` is the same bisection, followed by the same last step
  rw [find_eq_findSortedFn, findSortedFn, Nat.min_eq_left (p.stop_le_nnz _), hr']
  exact toNat_pickSegment p hlx hnInner hnx (Nat.le_trans (toNat_min_le _ _) hnxs) hhi _ v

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
