module

public import NumLean.Tensor.Internal.Compressed.Kernels
public import NumLean.Tensor.Internal.CountOffsetsSpec
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Sparse.SparseVector.Pattern

/-!
# The submatrix kernel: the selection tables, the counts, the pointers and the fill

The submatrix of a compressed layout by a selection `outerSel` of its segments and a selection `innerSel`
of its inner indices (both patterns, `Formula.lean`) keeps, in the segment `outerSel[o']`, the stored
entries whose inner index is in `innerSel` (`CompressedPattern.Internal.keptInSegment`, `Segments.lean`).
Once per call, outside the loops:

* the selections as 64-bit tables (`selectionTable`): the words of `p.indices`, without a copy for a 64-bit
  storage, one widening pass otherwise (`IndexArray.toBuffer64Wrapping`). They do not depend on the storages
  of the layout, so the caller builds them before the dispatch (`Dispatch.lean`) and the kernel takes them;
* the rank table of `innerSel` (`rankTable`), the partial inverse of the column selection: `nInner + 1`
  entries, entry `j` the number of positions of `innerSel` below `j`, so the inner index `j` is selected
  exactly when `ranks[j] < ranks[j + 1]`, and then `ranks[j]` is its new index. It is
  `countOffsetsKernel` (`countLoop` and `prefixLoop`, `Tensor/Internal/Compressed/Kernels.lean`) on the words of
  `innerSel` at `μ := UInt64`, run without its size tests, which the size test of the call gives.

Then one pass over the selected segments counts the kept entries of each (`submatrixCountLoop`, with the
inner loop `submatrixSegmentCount`) into a `Buffer UInt64` of `outerSel.nnz` counters, and the exclusive
prefix sum of the counters is the pointers of the submatrix (`submatrixPointers`, the `prefixLoop` of
`countOffsets`), into a store of the output entry type `μ` that starts with `0`. A second pass over the
selected segments, of the same shape (`submatrixFillLoop`, with the inner loop `submatrixSegmentFill`), pushes
each kept stored position `k`, in stored order, to a `Buffer UInt64`: the source positions, the table of the
gathers (`submatrixFill`). The new inner indices are a gather through it, `ranks[sx[sources[t]]]`, each entry
written once (`submatrixIndices`), and so are the values. Every loop has one output.

The loops run on `USize` counters, with no `Nat` arithmetic. The segment `o := rows[o']` is read from the
table and its pointers `sp[o]`, `sp[o + 1]`, the end clamped to `nnz` as in the other segment loops; an
inner index `j := sx[k]` is below `nInner` by a hypothesis on the store of the indices (as in
`mirrorFoldKernel`), so `ranks[j]` and `ranks[j + 1]` are read without a check. Nothing panics. The
specification is `KernelSpec.lean`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal Tensor.Internal
open NumLean.Tensor.Lemmas

variable {ι κ μ : Type} [IndexInteger ι] [IndexInteger κ] [IndexInteger μ]

/-- The sizes that the loops of the submatrix kernel form as `USize`s fit: the `nOuter + 1` pointers, the
`nInner + 1` entries of the rank table and the `nnz` stored entries. The selections fit with them
(`outerSel.nnz ≤ nOuter`, `innerSel.nnz ≤ nInner`). The one size test of a call; the gather of the values
tests its own sizes (`Tensor.Internal.gatherAtKernel`). -/
def SubmatrixFit (nOuter nInner nnz : Nat) : Prop :=
  nOuter + 1 < USize.size ∧ nInner + 1 < USize.size ∧ nnz < USize.size

instance (nOuter nInner nnz : Nat) : Decidable (SubmatrixFit nOuter nInner nnz) := by
  unfold SubmatrixFit; infer_instance

/-! ### The selection tables -/

/-- The positions of a selection as 64-bit words: the words of `p.indices`, without a copy for a 64-bit
storage. A word is the position where the positions are below `2 ^ 64`. -/
@[inline] def selectionTable {n : Nat} (p : SparseVector.Pattern n) : Buffer UInt64 :=
  p.indices.toBuffer64Wrapping

/-- The rank table of the selection `p`: `n + 1` words, word `j` the number of positions of `p` below `j`
(`SparseVector.Pattern.Internal.rank p`). The two passes of `countOffsetsKernel` on the words `words` of `p`
(`selectionTable p`, built once by the caller, outside the dispatch), at the
output entry type `UInt64`: `countLoop`, then `prefixLoop` from `0`. Its size tests are the facts `hfit`
(`CountFit`, which `SubmatrixFit` gives), so it runs no test. -/
@[inline] def rankTable {n : Nat} (p : SparseVector.Pattern n) (words : Buffer UInt64)
    (hwords : words = selectionTable p) (hfit : CountFit n p.nnz) : { t : Buffer UInt64 // t.size = n + 1 } :=
  have hn : (p.nnz.toUSize).toNat ≤ size (ι := UInt64) words := by
    rw [USize.toNat_toUSize_of_lt _ hfit.2, hwords]; exact Nat.le_of_eq (IndexArray.Lemmas.size_toBuffer64Wrapping p.indices).symm
  let counts := countLoop (ι := UInt64) words p.nnz.toUSize hn n n.toUSize
    (USize.toNat_toUSize_of_lt _ hfit.1) (Buffer.replicate n (0 : UInt64)) (Buffer.Lemmas.size_replicate _ _) 0
  have hm : (n.toUSize).toNat ≤ counts.1.size := by rw [USize.toNat_toUSize_of_lt _ hfit.1, counts.2]
  have h1 : size (push (emptyWithCapacity (ι := UInt64) (n + 1)) (ofNatUSize 0 0)) = (0 : USize).toNat + 1 := by
    rw [size_push, size_emptyWithCapacity]; rfl
  ⟨prefixLoop counts.1 n.toUSize hm 0 0 (push (emptyWithCapacity (ι := UInt64) (n + 1)) (ofNatUSize 0 0)) h1, by
    have := congrArg List.length (toList_prefixLoop (μ := UInt64) counts.1 n.toUSize hm 0
      (push (emptyWithCapacity (ι := UInt64) (n + 1)) (ofNatUSize 0 0)) h1)
    rw [length_toList, List.length_append, length_toList, List.length_map, List.length_range, size_push,
      size_emptyWithCapacity, USize.toNat_toUSize_of_lt _ hfit.1] at this
    change size (ι := UInt64) _ = n + 1
    omega⟩

/-! ### The count per selected segment -/

/-- The number of the stored positions `k ≤ k' < stop` whose inner index `j := sx[k']` is selected,
`ranks[j] < ranks[j + 1]`, added to `c`. `hj`: every inner index of `sx` is below `ni`, and `ranks` has an entry
at `ni`, so both reads are in range. -/
@[specialize] def submatrixSegmentCount (sx : Store κ) (ranks : Buffer UInt64) (ni : USize)
    (hni : ni.toNat < ranks.size) (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (stop : USize) (hstop : stop.toNat ≤ size sx) (k : USize) (c : UInt64) : UInt64 :=
  if hk : k < stop then
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    have hjn := hj k hks
    have h0 : (toUSize (uget sx k hks)).toNat < ranks.size :=
      Nat.lt_trans (USize.lt_iff_toNat_lt.mp hjn) hni
    have h1 : (toUSize (uget sx k hks) + 1).toNat < ranks.size := by
      have := USize.lt_iff_toNat_lt.mp hjn
      rw [USize.toNat_add_one_of_lt hjn]; omega
    submatrixSegmentCount sx ranks ni hni hj stop hstop (k + 1)
      (if ranks.uget (toUSize (uget sx k hks)) h0 < ranks.uget (toUSize (uget sx k hks) + 1) h1 then c + 1
        else c)
  else
    c
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The counts of the selected segments `o' ≤ o'' < no`: counter `o''` is the number of kept entries of the
segment `o := rows[o'']` (`submatrixSegmentCount` from `sp[o]` to `min sp[o + 1] nx`). `sp` holds the
pointers and `sx` the `nx` inner indices; `hrows`: every selected segment is below `nseg`, and `sp` has an
entry at `nseg`. -/
@[specialize] def submatrixCountLoop (sp : Store ι) (sx : Store κ) (rows ranks : Buffer UInt64)
    (nseg ni nx no : USize) (hnseg : nseg.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hno : no.toNat ≤ rows.size) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (hnx : nx.toNat ≤ size sx)
    (m : Nat) (hm : no.toNat = m) (o' : USize) (counts : { c : Buffer UInt64 // c.size = m }) :
    { c : Buffer UInt64 // c.size = m } :=
  if ho : o' < no then
    have ho' : o'.toNat < rows.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp ho) hno
    have hos := hrows o' ho'
    have h0 : (rows.uget o' ho').toUSize.toNat < size sp :=
      Nat.lt_trans (USize.lt_iff_toNat_lt.mp hos) hnseg
    have h1 : ((rows.uget o' ho').toUSize + 1).toNat < size sp := by
      have := USize.lt_iff_toNat_lt.mp hos
      rw [USize.toNat_add_one_of_lt hos]; omega
    let next := toUSize (uget sp ((rows.uget o' ho').toUSize + 1) h1)
    let stop := if next ≤ nx then next else nx
    have hstop : stop.toNat ≤ size sx := by
      dsimp only [stop]
      split
      · exact Nat.le_trans (USize.le_iff_toNat_le.mp (by assumption)) hnx
      · exact hnx
    have hc : o'.toNat < counts.1.size := by
      rw [counts.2, ← hm]; exact USize.lt_iff_toNat_lt.mp ho
    submatrixCountLoop sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx m hm (o' + 1)
      ⟨counts.1.uset o'
        (submatrixSegmentCount sx ranks ni hni hj stop hstop (toUSize (uget sp (rows.uget o' ho').toUSize h0)) 0)
        hc, by rw [Buffer.Lemmas.size_uset]; exact counts.2⟩
  else
    counts
termination_by no.toNat - o'.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The counters of the `m` selected segments: `submatrixCountLoop` from `0` on `m` counters at `0`. -/
@[inline] def submatrixCounts (sp : Store ι) (sx : Store κ) (rows ranks : Buffer UInt64)
    (nseg ni nx no : USize) (hnseg : nseg.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hno : no.toNat ≤ rows.size) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (hnx : nx.toNat ≤ size sx)
    (m : Nat) (hm : no.toNat = m) : { c : Buffer UInt64 // c.size = m } :=
  submatrixCountLoop sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx m hm 0
    ⟨Buffer.replicate m 0, Buffer.Lemmas.size_replicate _ _⟩

/-! ### The pointers -/

/-- The pointers of the submatrix from the counters `s < m` of the selected segments: `0`, then the running
totals (`prefixLoop`), into a store of the entry type `μ` with room for `cap` entries. -/
@[inline] def submatrixPointers (μ : Type) [IndexInteger μ] (counts : Buffer UInt64) (m : USize)
    (hm : m.toNat ≤ counts.size) (cap : Nat) : Store μ :=
  prefixLoop counts m hm 0 0 (push (emptyWithCapacity (ι := μ) cap) (ofNatUSize 0 0))
    (by rw [size_push, size_emptyWithCapacity]; rfl)

/-! ### The source positions and the new inner indices -/

/-- The kept stored positions `k ≤ k' < stop` (those whose inner index `j := sx[k']` has
`ranks[j] < ranks[j + 1]`), in stored order: push the source position `k'` to `sources`. The reads are those
of `submatrixSegmentCount`. -/
@[specialize] def submatrixSegmentFill (sx : Store κ) (ranks : Buffer UInt64) (ni : USize)
    (hni : ni.toNat < ranks.size) (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (stop : USize) (hstop : stop.toNat ≤ size sx) (k : USize) (sources : Buffer UInt64) : Buffer UInt64 :=
  if hk : k < stop then
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    have hjn := hj k hks
    have h0 : (toUSize (uget sx k hks)).toNat < ranks.size :=
      Nat.lt_trans (USize.lt_iff_toNat_lt.mp hjn) hni
    have h1 : (toUSize (uget sx k hks) + 1).toNat < ranks.size := by
      have := USize.lt_iff_toNat_lt.mp hjn
      rw [USize.toNat_add_one_of_lt hjn]; omega
    submatrixSegmentFill sx ranks ni hni hj stop hstop (k + 1)
      (if ranks.uget (toUSize (uget sx k hks)) h0 < ranks.uget (toUSize (uget sx k hks) + 1) h1 then
        sources.push k.toUInt64
      else sources)
  else
    sources
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The source positions of the selected segments `o' ≤ o'' < no`: `submatrixSegmentFill` over the segment
`o := rows[o'']`, from `sp[o]` to `min sp[o + 1] nx`, segment after segment. The reads are those of
`submatrixCountLoop`. -/
@[specialize] def submatrixFillLoop (sp : Store ι) (sx : Store κ) (rows ranks : Buffer UInt64)
    (nseg ni nx no : USize) (hnseg : nseg.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hno : no.toNat ≤ rows.size) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (hnx : nx.toNat ≤ size sx)
    (o' : USize) (sources : Buffer UInt64) : Buffer UInt64 :=
  if ho : o' < no then
    have ho' : o'.toNat < rows.size := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp ho) hno
    have hos := hrows o' ho'
    have h0 : (rows.uget o' ho').toUSize.toNat < size sp :=
      Nat.lt_trans (USize.lt_iff_toNat_lt.mp hos) hnseg
    have h1 : ((rows.uget o' ho').toUSize + 1).toNat < size sp := by
      have := USize.lt_iff_toNat_lt.mp hos
      rw [USize.toNat_add_one_of_lt hos]; omega
    let next := toUSize (uget sp ((rows.uget o' ho').toUSize + 1) h1)
    let stop := if next ≤ nx then next else nx
    have hstop : stop.toNat ≤ size sx := by
      dsimp only [stop]
      split
      · exact Nat.le_trans (USize.le_iff_toNat_le.mp (by assumption)) hnx
      · exact hnx
    submatrixFillLoop sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx (o' + 1)
      (submatrixSegmentFill sx ranks ni hni hj stop hstop (toUSize (uget sp (rows.uget o' ho').toUSize h0))
        sources)
  else
    sources
termination_by no.toNat - o'.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The source positions of the submatrix (64-bit words): `submatrixFillLoop` from `0` into an empty buffer with
room for `cap` entries, the total count. -/
@[inline] def submatrixFill (sp : Store ι) (sx : Store κ) (rows ranks : Buffer UInt64) (nseg ni nx no : USize)
    (hnseg : nseg.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rows.size), (rows.uget o' h).toUSize < nseg)
    (hno : no.toNat ≤ rows.size) (hni : ni.toNat < ranks.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni) (hnx : nx.toNat ≤ size sx)
    (cap : Nat) : Buffer UInt64 :=
  submatrixFillLoop sp sx rows ranks nseg ni nx no hnseg hrows hno hni hj hnx 0 (Buffer.emptyWithCapacity cap)

/-- The new inner indices (entry type `μ`): a gather through the source positions, entry `t` the rank
`ranks[sx[sources[t]]]` of the inner index of the source `t`, each entry written once (`ofUFn`). `hs`: every
source is below `nx ≤ size sx`. -/
@[inline] def submatrixIndices (μ : Type) [IndexInteger μ] (sx : Store κ) (ranks : Buffer UInt64) (ni : USize)
    (hni : ni.toNat < ranks.size) (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < ni)
    (nx : USize) (hnx : nx.toNat ≤ size sx) (sources : Buffer UInt64)
    (hs : ∀ (t : USize) (ht : t.toNat < sources.size), (sources.uget t ht).toUSize < nx) : Store μ :=
  ofUFn sources.size fun t ht =>
    have hk : (sources.uget t ht).toUSize.toNat < size sx :=
      Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (hs t ht)) hnx
    have h0 : (toUSize (uget sx (sources.uget t ht).toUSize hk)).toNat < ranks.size :=
      Nat.lt_trans (USize.lt_iff_toNat_lt.mp (hj _ hk)) hni
    ofNatUSize (ranks.uget (toUSize (uget sx (sources.uget t ht).toUSize hk)) h0).toUSize.toNat
      (ranks.uget (toUSize (uget sx (sources.uget t ht).toUSize hk)) h0).toUSize

end CompressedPattern.Internal

end NumLean
