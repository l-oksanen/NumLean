/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.CompressedLemmas
public import NumLean.Tensor.Internal.Offsets.SearchSegment
public import NumLean.Tensor.Internal.Compressed.Entry
public import NumLean.Storage.Internal.IndexArray.Fit
public import NumLean.Storage.Internal.IndexArray.Raw

/-!
# The read of one entry of a compressed layout, on machine words

`CompressedLayout.get L o n` (the meaning of `A[i, j]` of a `CsrMatrix` and of a `CscMatrix`) is the stored
value if `n` is stored in the segment `o`, found by `find`, and `0` otherwise. Its compiled form is
`getUSize L hfit o ho n hn`, at a `USize` segment `o` and a `USize` inner index `n` (the caller's
`IndexType.toUSize` of its indices), and `getUSize_eq` says that it is `L.get o n`:

* `getKernel`, on the stores `sp` of the pointers and `sx` of the indices: the search of the segment on `USize`
  positions over unboxed entries (`Tensor.Offsets.Internal.searchSegment`, with the sentinel `nnz`, no
  `Option`), then the value read `Tensor.Internal.entryAt` (`HasFlatRepr.uget` at the offset `r * nX`). It
  neither allocates nor converts a stored word to a `Nat`. The number of stored entries is a `USize` argument
  `nx` (`hnx : nx.toNat = nnz`), formed once by `getUSize` from `nnz` and passed down, so the kernel handles no
  `Nat`;
* `getInner` and `getUSize`: the two-input dispatch of `Storage/Internal/IndexArray/WithStorage.lean`, one match on
  the storage of the pointers whose branch is one call of `getInner`, one match on the storage of the indices
  whose branch is one call of `getKernel`, so nine kernels, one per pair of widths. `getKernel` is not `@[inline]`
  into `getInner`: the function of a match must be one call, or the three branches share one copy with the
  instance as an object and read through `app` (seen in the IR). The matches are
  `matchStorage`, with no size test: the sizes that the kernel needs are the hypothesis `hfit : GetFit …`,
  taken before the dispatch. All arguments are read, never consumed, so a caller that holds the layout
  borrowed does not count references to it.
* the function of each match is one call: `getUSize` passes the layout whole to `getInner`, which binds the
  values before its match and passes the arrays to `getKernel`. The kernel's meaning is `segmentEntry`, which
  `segmentEntry_eq` connects to `L.get`. No compiled copy takes a dimension of the matrix: neither the kernel,
  which does not mention them, nor `getInner`, whose unused parameters the compiler removes (which needs
  `matchStorage` to have no value argument, as its docstring says).

`getFit` decides `GetFit` for the callers, the sizes of the stores (the `nOuter + 1` pointers, the
`nnz` indices, the `nnz * nX` scalars of the values) by `fitsWord` (`IndexArray.Internal.fits`, the constant `true`
at run time), from which the bounds on `nOuter` and `nnz` follow; the inner dimension, the size of no store, by the
exact test `fitsUSize`, one machine comparison, which depends on the matrix only and so can be hoisted out of a
loop over the queries. This is the one comparison that remains.
Where the test fails the caller runs the `Nat` search of `CompressedLayout.get` (`SparseMatrix.getCold`).

## Who calls it

`SparseMatrix.getImpl` is the run-time body of `A[i, j]` for both orientations (`SparseMatrix.Lemmas.get_eq_getImpl`, `@[csimp]`). They convert the indices with `IndexType.toUSize` (the segment
index `i` and the inner index `j` of a CSR matrix, `j` and `i` of a CSC matrix), pass them to `getUSize` under
`getFit`, and read every argument without consuming it, so that a loop that indexes the matrix does not count
references to it. `getCold` is the body of `get` written out as more than one call, so that its specialisation stays
a call: a specialisation that is one call is inlined into the caller, and `CompressedLayout.get` takes the layout
owned. The index conversions `toFin` are in it, out of the caller. The IR is pinned by
`Tests/IR/SparseAccessIR.lean` (e).
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Zero X] {nOuter nInner : Nat}

/-- The sizes of the read of one entry fit a machine word: the outer dimension `nOuter` and the inner dimension
`nInner` are below `USize.size / 2` (the bound of `IndexType.toUSize_eq`; the `nOuter + 1` pointers are then
below `USize.size`), the `nnz` stored entries and the `nnz * nX` scalars of the values below `USize.size`. -/
def GetFit (nOuter nInner nnz nX : Nat) : Prop :=
  nOuter < USize.size / 2 ∧ nnz < USize.size ∧ nnz * nX < USize.size ∧ nInner < USize.size / 2

/-- Under `GetFit` the `nOuter + 1` pointers are fewer than `USize.size`. -/
theorem GetFit.pointers_lt {nOuter nInner nnz nX : Nat} (h : GetFit nOuter nInner nnz nX) :
    nOuter + 1 < USize.size := by
  have h1 := h.1
  have h0 : 0 < USize.size / 2 := by omega
  omega

/-- The test of `GetFit` in compiled code: `fitsWord` of the storage of the values and `fits` of the stores of the
pointers and of the indices (the constant `true` at run time), and `fitsUSize` of the inner dimension (one
comparison of scalars). -/
@[inline] def getFit (L : CompressedLayout X nOuter nInner) : Bool :=
  fitsUSize nInner && fitsWord L.values.data && fits L.pattern.pointers.table && fits L.pattern.indices.table

omit [Zero X] in
theorem getFit_spec {L : CompressedLayout X nOuter nInner} (h : getFit L = true) :
    GetFit nOuter nInner L.pattern.nnz nX := by
  simp only [getFit, Bool.and_eq_true] at h
  have hv := lt_usize_size_half_of_fitsWord h.1.1.2
  rw [L.values.size_data] at hv
  have hp := lt_usize_size_half_of_fits h.1.2
  have hx := lt_usize_size_half_of_fits h.2
  exact ⟨by omega, Nat.lt_trans hx (Nat.div_lt_self USize.size_pos (by decide)), Nat.lt_of_lt_of_le hv (Nat.div_le_self _ _),
    lt_usize_size_half_of_fitsUSize h.1.1.1⟩

/-- The entry that the search of the segment `o` finds, on the store `sp` of the pointers: the value of `vals`
at the position of `v` among the stored entries `lo ≤ k < hi` of `indices` (`findSortedFn` on their entries),
with `lo := sp[o]` and `hi := min sp[o + 1] nnz` as `USize`s, and `0` if `v` is not there. The meaning of
`getKernel`; `segmentEntry_eq` connects it to `CompressedLayout.get`. -/
def segmentEntry {ι : Type} [IndexInteger ι] {nnz : Nat} (indices : IndexArray nnz)
    (vals : Tensor X (Fin nnz)) (sp : Store ι) (o : USize) (ho : o.toNat + 1 < size sp) (v : USize) : X :=
  Tensor.Internal.entry vals
    (findSortedFn nnz (toUSize (uget sp o (by omega))).toNat
      (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) ho))) nnz.toUSize).toNat
      (entry indices) v.toNat)

/-- On the store `sp` of the pointers of `L` (linked by `hlp`), `segmentEntry` is the entry `L.get o v`. -/
theorem segmentEntry_eq {ι : Type} [IndexInteger ι] (L : CompressedLayout X nOuter nInner) {sp : Store ι}
    {hp : size sp = nOuter + 1} (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hnOuter : nOuter + 1 < USize.size) (hnnz : L.pattern.nnz < USize.size) (o : USize)
    (ho : o.toNat < nOuter) (hos : o.toNat + 1 < size sp) (v : USize) (hv : v.toNat < nInner) :
    segmentEntry L.pattern.indices.table L.values sp o hos v = L.get ⟨o.toNat, ho⟩ ⟨v.toNat, hv⟩ := by
  have hno : (nOuter.toUSize).toNat = nOuter := USize.toNat_toUSize_of_lt _ (by omega)
  have hoo : o < nOuter.toUSize := USize.lt_iff_toNat_lt.mpr (by rw [hno]; exact ho)
  have hlo : (toUSize (uget sp o (by omega))).toNat = L.pattern.pointers.start ⟨o.toNat, ho⟩ :=
    toNat_toUSize_uget_table L.pattern.pointers hlp hnnz o _
  have hhi : (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) hos)))
      L.pattern.nnz.toUSize).toNat = L.pattern.pointers.finish ⟨o.toNat, ho⟩ :=
    toNat_min_toUSize_uget_table L.pattern.pointers hlp hno (USize.toNat_toUSize_of_lt _ hnnz) hoo _
  unfold segmentEntry
  rw [hlo, hhi, ← findSorted_eq_findSortedFn, CompressedLayout.Lemmas.get_eq_entry]
  rfl

/-- The entry at the segment `o` and the inner index `v`, on the store `sp` of the pointers and the store `sx`
of the indices, with the stored values `vals`: `searchSegment` (the bisection of the segment on `USize`
positions, with the sentinel `nnz`), then `entryAt` of the values. `hnnz`, `hvals`: the sizes fit a `USize`.
It takes the arrays and not the layout: a compiled copy keeps as arguments the `Nat`s that its caller passes
on, so a kernel that took the layout would make `getInner` take the dimensions of the matrix, computed at
every read for a product index (`a * b`). -/
@[specialize] def getKernel {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nnz : Nat} (sp : Store ι)
    (sx : Store κ) (hx : size sx = nnz) (vals : Tensor X (Fin nnz)) (nx : USize) (hnx : nx.toNat = nnz)
    (hvals : nnz * nX < USize.size) (o : USize) (ho : o.toNat + 1 < size sp) (v : USize) : X :=
  Tensor.Internal.entryAt vals nx hnx hvals (searchSegment sp sx nx (by rw [hnx, hx]) o ho v)

/-- On a store `sx` linked to `indices` whose entries are below `USize.size` (`hb`), the kernel is
`segmentEntry`. -/
theorem getKernel_eq {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nnz : Nat} (indices : IndexArray nnz)
    (sp : Store ι) {sx : Store κ} {hx : size sx = nnz} (hlx : Quot.mk _ (wrap sx hx) = indices)
    (hb : ∀ i, entry indices i < USize.size) (vals : Tensor X (Fin nnz)) (nx : USize) (hnx : nx.toNat = nnz)
    (hvals : nnz * nX < USize.size) (o : USize) (ho : o.toNat + 1 < size sp) (v : USize) :
    getKernel sp sx hx vals nx hnx hvals o ho v = segmentEntry indices vals sp o ho v := by
  have hnnz : nnz < USize.size := hnx ▸ USize.toNat_lt_size nx
  have hnx' : nnz.toUSize = nx := USize.toNat_inj.mp (by rw [USize.toNat_toUSize_of_lt _ hnnz, hnx])
  subst hnx'
  have h := toNat_searchSorted hlx hb hnx (toUSize (uget sp o (by omega)))
    (min (toUSize (uget sp (o + 1) (Nat.lt_of_le_of_lt (USize.toNat_add_one_le o) ho))) nnz.toUSize)
    (Nat.le_trans (toNat_min_le _ _) (by rw [hnx, hx])) v
  refine Tensor.Internal.entryAt_eq vals _ hnx hvals _ _ (h.trans ?_)
  -- the two `match`es are the statements' own matchers
  rcases findSortedFn nnz _ _ (entry indices) v.toNat with _ | k <;> rfl

/-- On the stores of `L`, the kernel is the entry `L.get o v`. -/
theorem getKernel_eq_get {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (L : CompressedLayout X nOuter nInner)
    (hfit : GetFit nOuter nInner L.pattern.nnz nX) {sp : Store ι} {hp : size sp = nOuter + 1}
    {sx : Store κ} {hx : size sx = L.pattern.nnz} (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) (nx : USize) (hnx : nx.toNat = L.pattern.nnz)
    (o : USize) (ho : o.toNat < nOuter)
    (hos : o.toNat + 1 < size sp) (v : USize) (hv : v.toNat < nInner) :
    getKernel sp sx hx L.values nx hnx hfit.2.2.1 o hos v = L.get ⟨o.toNat, ho⟩ ⟨v.toNat, hv⟩ :=
  (getKernel_eq L.pattern.indices.table sp hlx (fun i => Nat.lt_trans (L.pattern.indices.bounded i) (Nat.lt_of_lt_of_le hfit.2.2.2 (Nat.div_le_self _ _))) L.values
    nx hnx hfit.2.2.1 o hos v).trans (segmentEntry_eq L hlp hfit.pointers_lt hfit.2.1 o ho hos v hv)

/-- The dispatch on the storage of the indices, on the store `sp` of the pointers (linked by `hlp`): one
`matchStorage`, whose function is one call of `getKernel`. The values are bound before the match, so that
the function stays one call (a projection there would make the three branches share one copy, compiled with
the instance as an object). -/
@[specialize] def getInner (L : CompressedLayout X nOuter nInner) (hfit : GetFit nOuter nInner L.pattern.nnz nX)
    (nx : USize) (hnx : nx.toNat = L.pattern.nnz) (o : USize) (ho : o.toNat < nOuter) (v : USize)
    (hv : v.toNat < nInner) {ι : Type} [IndexInteger ι]
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) : X :=
  let vals := L.values
  have hos : o.toNat + 1 < size sp := by rw [hp]; omega
  matchStorage L.pattern.indices.table (fun sx hx _ => getKernel sp sx hx vals nx hnx hfit.2.2.1 o hos v)
    (matchStorage_wd fun _ _ hlx => getKernel_eq_get L hfit hlp hlx nx hnx o ho hos v hv)

theorem getInner_eq (L : CompressedLayout X nOuter nInner) (hfit : GetFit nOuter nInner L.pattern.nnz nX)
    (nx : USize) (hnx : nx.toNat = L.pattern.nnz) (o : USize) (ho : o.toNat < nOuter) (v : USize) (hv : v.toNat < nInner) {ι : Type} [IndexInteger ι]
    (sp : Store ι) (hp : size sp = nOuter + 1) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table) :
    getInner L hfit nx hnx o ho v hv sp hp hlp = L.get ⟨o.toNat, ho⟩ ⟨v.toNat, hv⟩ :=
  matchStorage_eq _ _ (matchStorage_wd fun _ _ hlx => getKernel_eq_get L hfit hlp hlx nx hnx o ho _ v hv) _
    fun _ _ hlx => getKernel_eq_get L hfit hlp hlx nx hnx o ho _ v hv

/-- The entry of `L` at the `USize` segment `o` and the `USize` inner index `v`, the compiled form of
`L.get`: one match on the storage of the pointers, whose branch is one call of `getInner` (the match on the
storage of the indices and the kernel). -/
@[inline] def getUSize (L : CompressedLayout X nOuter nInner) (hfit : GetFit nOuter nInner L.pattern.nnz nX)
    (o : USize) (ho : o.toNat < nOuter) (v : USize) (hv : v.toNat < nInner) : X :=
  let nx := L.pattern.nnz.toUSize
  have hnx : nx.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  matchStorage L.pattern.pointers.table (fun sp hp hlp => getInner L hfit nx hnx o ho v hv sp hp hlp)
    (matchStorage_wd fun sp hp hlp => getInner_eq L hfit nx hnx o ho v hv sp hp hlp)

/-- `getUSize` is the entry `L.get o v`. -/
theorem getUSize_eq (L : CompressedLayout X nOuter nInner) (hfit : GetFit nOuter nInner L.pattern.nnz nX)
    (o : USize) (ho : o.toNat < nOuter) (v : USize) (hv : v.toNat < nInner) :
    getUSize L hfit o ho v hv = L.get ⟨o.toNat, ho⟩ ⟨v.toNat, hv⟩ :=
  matchStorage_eq _ _ (matchStorage_wd fun sp hp hlp => getInner_eq L hfit _ (USize.toNat_toUSize_of_lt _ hfit.2.1) o ho v hv sp hp hlp) _
    fun sp hp hlp => getInner_eq L hfit _ (USize.toNat_toUSize_of_lt _ hfit.2.1) o ho v hv sp hp hlp

end CompressedLayout.Internal

namespace CompressedPattern.Internal

/-- The start of the segment `o` as a `USize`, read at the `USize` position `o`: `pointers[o]` by the machine-word
read `IndexArray.Internal.uentry` (a word read and its `USize` conversion, no `Nat` formed). It is
`(p.pointers.start o).toUSize` (`ustart_eq`). -/
@[inline] def ustart {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner) (o : USize) (ho : o.toNat < nOuter) : USize :=
  IndexArray.Internal.uentry p.pointers.table o (Nat.lt_succ_of_lt ho)

/-- The position `o + 1` of the pointers, in `USize` arithmetic, is a position of the pointers: it is `o.toNat + 1`
or, where it wraps, `0`. -/
theorem toNat_add_one_lt {nOuter : Nat} (o : USize) (ho : o.toNat < nOuter) : (o + 1).toNat < nOuter + 1 := by
  rw [USize.toNat_add, USize.toNat_one]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) (Nat.succ_lt_succ ho)

/-- The end of the segment `o` as a `USize`, read at the `USize` position `o + 1` (a `USize` addition, no `Nat`
arithmetic): `pointers[o + 1]` by the machine-word read `IndexArray.Internal.uentry`. It is `(p.pointers.finish o).toUSize`
where `o + 1` does not wrap (`ustop_eq`). -/
@[inline] def ustop {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner) (o : USize) (ho : o.toNat < nOuter) : USize :=
  IndexArray.Internal.uentry p.pointers.table (o + 1) (toNat_add_one_lt o ho)

theorem ustart_eq {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner) (o : USize) (ho : o.toNat < nOuter) :
    ustart p o ho = (p.pointers.start ⟨o.toNat, ho⟩).toUSize :=
  IndexArray.Internal.uentry_eq_getElem _ _ _

theorem ustop_eq {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner) (o : USize) (ho : o.toNat < nOuter) (hU : o.toNat + 1 < USize.size) :
    ustop p o ho = (p.pointers.finish ⟨o.toNat, ho⟩).toUSize := by
  have e : (o + 1).toNat = o.toNat + 1 := by
    rw [USize.toNat_add, USize.toNat_one, Nat.mod_eq_of_lt hU]
  refine (IndexArray.Internal.uentry_eq_getElem _ _ _).trans ?_
  show (p.pointers.table.get ⟨(o + 1).toNat, _⟩).toUSize = (p.pointers.table.get _).toUSize
  congr 2
  exact Fin.ext e

end CompressedPattern.Internal


end NumLean
