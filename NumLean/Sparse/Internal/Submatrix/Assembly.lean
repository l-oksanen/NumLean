/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.Internal.Submatrix.KernelsSpec
public import NumLean.Sparse.Internal.Compressed.Formula
public import NumLean.Sparse.CompressedLemmas
public import NumLean.Tensor.Internal.Gather.TensorGather

/-!
# The submatrix kernel: assembly and its result

`submatrixKernel` composes the passes of `Kernels.lean` on the stores of the pointers and of the indices of a
layout `L`, after the one size test `SelectFit`: the selection table of `outerSel` and the rank table of
`innerSel`, the counts of the selected segments, the pointers (their prefix sum), the fill of the source
positions, and two gathers through them: the new inner indices (`selectInner`) and the values
(`Tensor.Internal.gatherTensor` through the lookup map of the source buffer, wrapped as a 64-bit `IndexArray`
without a copy, as `compressByInnerKernel` gathers through its permutation). The `USize` sizes are bound once, before
the loops.

The facts of the new pattern are proofs, not checks: the arrays are those of
`CompressedLayout.Internal.submatrixFormula` entry by entry (`selectPointers_eq_formula`,
`getElem_indices_of_fill`, from the loop specifications of `KernelsSpec.lean`), so they satisfy the invariant of
the formula's pattern (`CompressedPattern.Lemmas.offsets_of_eq`, `bounded_of_entries`, `sorted_of_entries`). The source positions are below `nnz`
(`toNat_uget_sources_lt`), the bound of the gather. The rank table runs without its size tests
(`rankTable`, under `CountFit`, which the size test gives), so the kernel returns `none` only where
`SelectFit` fails. A result of the kernel is the formula
(`submatrixKernel_eq`, by `eq_of_entries`).
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern

variable {nOuter nInner : Nat}

/-- A table equal to the pointers of a pattern `P` is valid offsets of `nnz` entries. -/
theorem Lemmas.offsets_of_eq (P : CompressedPattern nOuter nInner) {k : Nat} (pointers : IndexArray (nOuter + 1))
    (hk : k = P.nnz) (hp : pointers = P.pointers.table) :
    pointers.OffsetsValid k ∧ pointers[nOuter] = k := by
  subst hk hp
  exact ⟨P.pointers.valid, P.pointers.getElem_last⟩

/-- An array equal entry by entry to the indices of a pattern `P` is bounded by `nInner`. -/
theorem Lemmas.bounded_of_entries (P : CompressedPattern nOuter nInner) {k : Nat} (indices : IndexArray k)
    (hk : k = P.nnz) (hi : ∀ j : Fin k, indices[j] = P.indices.table[(⟨j.1, hk ▸ j.2⟩ : Fin P.nnz)]) :
    indices.Bounded nInner := fun j => by
  rw [hi j]
  exact P.indices.bounded _

/-- Offsets and a lookup map equal entry by entry to the pointers and the indices of a pattern `P` are sorted in
every segment. -/
theorem Lemmas.sorted_of_entries (P : CompressedPattern nOuter nInner) {k : Nat} (pointers : Tensor.Offsets nOuter k)
    (indices : Tensor.LookupMap k nInner) (hk : k = P.nnz) (hp : pointers.table = P.pointers.table)
    (hi : ∀ j : Fin k, indices.table[j] = P.indices.table[(⟨j.1, hk ▸ j.2⟩ : Fin P.nnz)]) :
    SortedSegments pointers indices := by
  obtain ⟨n, ⟨pt, pv, pl⟩, ⟨it, ib⟩, hs⟩ := P
  obtain ⟨pt', pv', pl'⟩ := pointers
  obtain ⟨it', ib'⟩ := indices
  simp only at hk hp hi
  subst hk
  have e1 : pt' = pt := hp
  subst e1
  have e2 : it' = it := IndexArray.Lemmas.ext hi
  subst e2
  exact hs

end CompressedPattern

namespace CompressedLayout.Internal

universe u

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] {nOuter nInner : Nat}

open IndexInteger IndexArray.Internal CompressedPattern.Internal Tensor.Internal Tensor.Offsets.Internal SparseVector.Pattern.Internal
open NumLean.Tensor.Lemmas

/-! ### The proofs that the kernel passes to the loops -/

/-- The words `w` of a selection `p` (`hw`) have one word per position. -/
theorem size_selectionTable_of_eq {n : Nat} (p : SparseVector.Pattern n) (w : Buffer UInt64)
    (hw : w = selectionTable p) : w.size = p.nnz := by
  subst hw; exact IndexArray.Lemmas.size_toBuffer64Wrapping p.indices.table

/-- The words `w` of a selection `p` (`hw`), read as `USize`s, are below `n`. -/
theorem toUSize_uget_selectionTable_lt {n : Nat} (p : SparseVector.Pattern n) (hn : n < USize.size)
    (w : Buffer UInt64) (hw : w = selectionTable p) (o' : USize) (h : o'.toNat < w.size) :
    (w.uget o' h).toUSize < n.toUSize := by
  subst hw
  have hU := USize.size_le
  have hsz : (selectionTable p).size = p.nnz := IndexArray.Lemmas.size_toBuffer64Wrapping p.indices.table
  have e := toNat_get_selectionTable p hn o'.toNat h
  have hb : p.indices.table[o'.toNat]'(hsz ▸ h) < n := p.indices.bounded _
  apply USize.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_toUSize, Buffer.Lemmas.uget_eq_get, e, USize.toNat_toUSize_of_lt _ hn]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hb

/-- Through the link `hlx`, the entries of a store of an array bounded by `b < USize.size`, read as
`USize`s, are below `b`. -/
theorem toUSize_uget_lt_of_bounded {κ : Type} [IndexInteger κ] {m : Nat} {x : IndexArray m} {sx : Store κ}
    {hx : size sx = m} (hlx : Quot.mk _ (wrap sx hx) = x) {b : Nat} (hb : x.Bounded b) (hbU : b < USize.size)
    (k : USize) (hk : k.toNat < size sx) : toUSize (uget sx k hk) < b.toUSize := by
  have h := toNat_uget_lt_of_entry_lt hlx hb k hk
  apply USize.lt_iff_toNat_lt.mpr
  rw [toNat_toUSize _ (by omega), USize.toNat_toUSize_of_lt _ hbU]
  exact h

/-! ### The arrays of the kernel are those of the formula -/

/-- The words `w` of a selection `p` (`hw`) are its positions (`toNat_get_selectionTable`), in the form of
the loop specifications. -/
theorem toNat_get_selectionTable_of_fit {n : Nat} (p : SparseVector.Pattern n) (hn : n < USize.size)
    (w : Buffer UInt64) (hw : w = selectionTable p) (o' : Nat) (h : o' < p.nnz) :
    (w.get o' (by rw [size_selectionTable_of_eq p w hw]; exact h)).toNat = p.indices.table[o'] := by
  subst hw
  exact toNat_get_selectionTable p hn o' _

/-- **The pointers.** On the stores of `L` (linked by `hlp` and `hlx`), from the counts of the selected
segments (`hcounts`), the pointer store of `selectPointers` is the pointers of the formula. `μ` holds the values up
to `nnz` (`hμ`). -/
theorem selectPointers_eq_formula [Zero X] {ι κ μ : Type} [IndexInteger ι] [IndexInteger κ]
    [IndexInteger μ] (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) {sp : Store ι} {hp : size sp = nOuter + 1} {sx : Store κ}
    {hx : size sx = L.pattern.nnz} (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) (hfit : SelectFit nOuter nInner L.pattern.nnz)
    (rowsW colsW : Buffer UInt64) (hrowsW : rowsW = selectionTable outerSel)
    (hcolsW : colsW = selectionTable innerSel) (hc : CountFit nInner innerSel.nnz)
    (hμ : ∀ v, v < L.pattern.nnz + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (hnseg : nOuter.toUSize.toNat < size sp)
    (hrows : ∀ (o' : USize) (h : o'.toNat < rowsW.size),
      (rowsW.uget o' h).toUSize < nOuter.toUSize)
    (hno : outerSel.nnz.toUSize.toNat ≤ rowsW.size)
    (hni : nInner.toUSize.toNat < (rankTable innerSel colsW hcolsW hc).1.size)
    (hj : ∀ (k : USize) (hk : k.toNat < size sx), toUSize (uget sx k hk) < nInner.toUSize)
    (hnx : L.pattern.nnz.toUSize.toNat ≤ size sx) (hm : outerSel.nnz.toUSize.toNat = outerSel.nnz)
    (counts : { c : Buffer UInt64 // c.size = outerSel.nnz })
    (hcounts : selectCounts sp sx rowsW (rankTable innerSel colsW hcolsW hc).1 nOuter.toUSize
      nInner.toUSize
      L.pattern.nnz.toUSize outerSel.nnz.toUSize hnseg hrows hno hni hj hnx outerSel.nnz hm = counts)
    (hm2 : outerSel.nnz.toUSize.toNat ≤ counts.1.size) (cap : Nat)
    (hps : size (selectPointers μ counts.1 outerSel.nnz.toUSize hm2 cap) = outerSel.nnz + 1) :
    (Quot.mk _ (wrap (selectPointers μ counts.1 outerSel.nnz.toUSize hm2 cap) hps) :
        IndexArray (outerSel.nnz + 1)) = (submatrixFormula L outerSel innerSel).pattern.pointers.table := by
  have hnO : nOuter < USize.size := by have := hfit.1; omega
  have hsel : outerSel.nnz + 1 < USize.size := by have := SparseVector.Lemmas.Pattern.nnz_le outerSel; have := hfit.1; omega
  have hcount := toNat_get_selectCounts L.pattern.pointers L.pattern.indices
    outerSel.indices (rankOffsets innerSel) hlp hlx hfit.2.2
    (by have := hfit.2.1; omega) rowsW (size_selectionTable_of_eq outerSel rowsW hrowsW)
    (toNat_get_selectionTable_of_fit outerSel hnO rowsW hrowsW) (rankTable innerSel colsW hcolsW hc).1
    (rankTable innerSel colsW hcolsW hc).2 (toNat_get_rankTable innerSel colsW hcolsW hc) nOuter.toUSize
    nInner.toUSize L.pattern.nnz.toUSize outerSel.nnz.toUSize
    (USize.toNat_toUSize_of_lt _ hnO) (USize.toNat_toUSize_of_lt _ hfit.2.2) hnseg hrows hno hni hj hnx hm counts hcounts
  refine IndexArray.Lemmas.ext fun i => ?_
  show (wrap _ hps).get i = _
  rw [get_wrap_eq_toNat_uget _ hps hsel i]
  exact toNat_uget_selectPointers L outerSel innerSel counts.1 outerSel.nnz.toUSize hm hm2 hcount
    hfit.2.2 hμ cap i _

/-- The store of the new inner indices, wrapped, has the inner indices of the formula, from the facts of
`selectInner_eq_formula`. -/
theorem getElem_indices_of_fill [Zero X] {μ : Type} [IndexInteger μ] (L : CompressedLayout X nOuter nInner)
    (outerSel : SparseVector.Pattern nOuter) (innerSel : SparseVector.Pattern nInner)
    (hnnz : L.pattern.nnz < USize.size) (s : Store μ)
    (hs : size s = (submatrixFormula L outerSel innerSel).pattern.nnz)
    (he : ∀ (t : Fin (submatrixFormula L outerSel innerSel).pattern.nnz) (ht : t.1.toUSize.toNat < size s),
      toNat (uget s t.1.toUSize ht) = (submatrixFormula L outerSel innerSel).pattern.indices.table[t])
    (j : Fin (size s)) :
    (show IndexArray (size s) from Quot.mk _ (wrap s rfl))[j] =
      (submatrixFormula L outerSel innerSel).pattern.indices.table[(⟨j.1, by rw [← hs]; exact j.2⟩ :
        Fin (submatrixFormula L outerSel innerSel).pattern.nnz)] := by
  have hle : (submatrixFormula L outerSel innerSel).pattern.nnz ≤ L.pattern.nnz := by
    rw [nnz_submatrixFormula]; exact length_keptSources_le L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)
      (SparseVector.Lemmas.Pattern.getElem_injective outerSel)
  show (wrap s rfl).get j = _
  rw [get_wrap_eq_toNat_uget s rfl (by omega) j]
  exact he ⟨j.1, by rw [← hs]; exact j.2⟩ _

/-- The source positions of the fill, read at any position of their buffer, are below `nnz`: the bound of the
gather of the values. -/
theorem toNat_uget_sources_lt (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) (b : Buffer UInt64)
    (hb : b.size = (keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)).length)
    (he : ∀ (t : Nat) (ht : t < (keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)).length)
      (hu : t.toUSize.toNat < b.size),
      (b.uget t.toUSize hu).toNat = ((keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel))[t]).1 ∧
        (b.uget t.toUSize hu).toNat < L.pattern.nnz)
    (k : USize) (hk : k.toNat < size (ι := UInt64) b) : toNat (uget (ι := UInt64) b k hk) < L.pattern.nnz := by
  have e : k.toNat.toUSize = k := USize.toNat_inj.mp (USize.toNat_toUSize_of_lt _ k.toNat_lt_size)
  have h2 := (he k.toNat (by rw [← hb]; exact hk) (by rw [e]; exact hk)).2
  simp only [e] at h2
  exact h2

/-- Entry `j` of the source buffer wrapped as an `IndexArray` (`IndexArray.ofBuffer`, no copy) is the source position
`(keptSources …)[j]`: the entry read by `uget` at `j.toUSize` is that position (`he`), and the number of sources
is at most `nnz`, which fits a `USize`. -/
theorem getElem_ofBuffer_sources (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) (b : Buffer UInt64)
    (hb : b.size = (keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)).length)
    (he : ∀ (t : Nat) (ht : t < (keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)).length)
      (hu : t.toUSize.toNat < b.size),
      (b.uget t.toUSize hu).toNat = ((keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel))[t]).1 ∧
        (b.uget t.toUSize hu).toNat < L.pattern.nnz)
    (hnnz : L.pattern.nnz < USize.size) {m : Nat} (hm : b.size = m) (j : Fin m) :
    (IndexArray.ofBuffer b hm)[j] =
      ((keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel))[j.1]'(by have := j.2; omega)).1 := by
  have hlen := length_keptSources_le L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)
      (SparseVector.Lemmas.Pattern.getElem_injective outerSel)
  have hmn : m < USize.size := by omega
  have hj : j.1 < (keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)).length := by have := j.2; omega
  show IndexArray.Internal.entry (Quot.mk _ (wrap (ι := UInt64) b hm)) j = _
  rw [entry_eq_toNat_uget rfl hmn j]
  exact (he j.1 hj _).1

/-- The source positions, read as `USize`s, are below `nnz`: the bound of the gather of the new inner
indices. -/
theorem toUSize_uget_sources_lt (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) (b : Buffer UInt64)
    (hb : b.size = (keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)).length)
    (he : ∀ (t : Nat) (ht : t < (keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel)).length)
      (hu : t.toUSize.toNat < b.size),
      (b.uget t.toUSize hu).toNat = ((keptSources L.pattern.pointers L.pattern.indices outerSel.indices (rankOffsets innerSel))[t]).1 ∧
        (b.uget t.toUSize hu).toNat < L.pattern.nnz)
    (hnnz : L.pattern.nnz < USize.size) (t : USize) (ht : t.toNat < b.size) :
    (b.uget t ht).toUSize < L.pattern.nnz.toUSize := by
  have h := toNat_uget_sources_lt L outerSel innerSel b hb he t ht
  apply USize.lt_iff_toNat_lt.mpr
  rw [UInt64.toNat_toUSize, USize.toNat_toUSize_of_lt _ hnnz]
  exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) h

/-! ### The kernel -/

/-- **The submatrix kernel.** On the stores `sp` of the pointers and `sx` of the indices of `L` (linked by `hlp`
and `hlx`), after the one size test `SelectFit`: the selection table of `outerSel` and the rank table of
`innerSel`, the counts of the selected segments (`selectCounts`), the pointers (`selectPointers`), the
source positions (`selectSources`, with the capacity of the last pointer), and the new inner indices
(`selectInner`) and the values gathered through them. The facts of the new pattern are proofs: its arrays are those
of `submatrixFormula` entry by entry. `μ` is the entry type of the new pointers and indices, which holds the
values up to `nnz` (`hμ`) and up to `innerSel.nnz` (`hμ'`). `none` where the size test fails. -/
@[specialize] def submatrixKernel [Zero X] {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (μ : Type)
    [IndexInteger μ] (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) (rowsW colsW : Buffer UInt64)
    (hrowsW : rowsW = selectionTable outerSel) (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < L.pattern.nnz + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (hμ' : ∀ v, v < innerSel.nnz + 1 → toNat (ofNatUSize v v.toUSize : μ) = v) :
    Option (CompressedLayout X outerSel.nnz innerSel.nnz) :=
  if hfit : SelectFit nOuter nInner L.pattern.nnz then
    have hnO : nOuter < USize.size := by have := hfit.1; omega
    have hnI : nInner < USize.size := by have := hfit.2.1; omega
    have hselO : outerSel.nnz < USize.size := Nat.lt_of_le_of_lt (SparseVector.Lemmas.Pattern.nnz_le outerSel) hnO
    have hc : CountFit nInner innerSel.nnz := ⟨hnI, Nat.lt_of_le_of_lt (SparseVector.Lemmas.Pattern.nnz_le innerSel) hnI⟩
    let ranks := rankTable innerSel colsW hcolsW hc
    -- the machine words of the sizes, computed once, outside the loops
    let nseg := nOuter.toUSize
    let ni := nInner.toUSize
    let nx := L.pattern.nnz.toUSize
    let no := outerSel.nnz.toUSize
    have hm : no.toNat = outerSel.nnz := USize.toNat_toUSize_of_lt _ hselO
    have hnseg : nseg.toNat < size sp := by rw [USize.toNat_toUSize_of_lt _ hnO, hp]; omega
    have hno : no.toNat ≤ rowsW.size :=
      Nat.le_of_eq (hm.trans (size_selectionTable_of_eq outerSel rowsW hrowsW).symm)
    have hni : ni.toNat < ranks.1.size := by rw [ranks.2, USize.toNat_toUSize_of_lt _ hnI]; omega
    have hnx : nx.toNat ≤ size sx := by rw [USize.toNat_toUSize_of_lt _ hfit.2.2, hx]
    let counts := selectCounts sp sx rowsW ranks.1 nseg ni nx no hnseg
      (toUSize_uget_selectionTable_lt outerSel hnO rowsW hrowsW) hno hni
      (toUSize_uget_lt_of_bounded hlx L.pattern.indices.bounded hnI) hnx outerSel.nnz hm
    have hm2 : no.toNat ≤ counts.1.size := by rw [counts.2, hm]
    let ptrs := selectPointers μ counts.1 no hm2 (outerSel.nnz + 1)
    have hps : size ptrs = outerSel.nnz + 1 := by rw [size_selectPointers, hm]
    have hlast : no.toNat < size ptrs := by rw [hps, hm]; omega
    let sources := selectSources sp sx rowsW ranks.1 nseg ni nx no hnseg
      (toUSize_uget_selectionTable_lt outerSel hnO rowsW hrowsW) hno hni
      (toUSize_uget_lt_of_bounded hlx L.pattern.indices.bounded hnI) hnx (toNat (uget ptrs no hlast))
    have hf := selectSources_eq_formula L outerSel innerSel hlp hlx hfit.2.2 hnI rowsW
      (size_selectionTable_of_eq outerSel rowsW hrowsW)
      (toNat_get_selectionTable_of_fit outerSel hnO rowsW hrowsW) ranks.1
      ranks.2 (toNat_get_rankTable innerSel colsW hcolsW hc) nseg ni nx no (USize.toNat_toUSize_of_lt _ hnO)
      (USize.toNat_toUSize_of_lt _ hfit.2.2) hnseg (toUSize_uget_selectionTable_lt outerSel hnO rowsW hrowsW) hno hni
      (toUSize_uget_lt_of_bounded hlx L.pattern.indices.bounded hnI) hnx hm (toNat (uget ptrs no hlast))
    have hsrc := toUSize_uget_sources_lt L outerSel innerSel sources hf.1 hf.2 hfit.2.2
    let indices := selectInner μ sx ranks.1 ni hni (toUSize_uget_lt_of_bounded hlx L.pattern.indices.bounded hnI)
      nx hnx sources hsrc
    have hi := selectInner_eq_formula L outerSel innerSel hlx hfit.2.2 hnI ranks.1 ranks.2
      (toNat_get_rankTable innerSel colsW hcolsW hc) ni hni
      (toUSize_uget_lt_of_bounded hlx L.pattern.indices.bounded hnI) nx hnx
      sources hf.1 (fun t ht hu => (hf.2 t ht hu).1) hsrc hμ'
    have hs : size (ι := UInt64) sources = size indices :=
      hf.1.trans ((nnz_submatrixFormula L outerSel innerSel).symm.trans hi.1.symm)
    let map : Tensor.LookupMap (size indices) L.pattern.nnz :=
      ⟨IndexArray.ofBuffer sources hs, fun i => by
        rw [getElem_ofBuffer_sources L outerSel innerSel sources hf.1 hf.2 hfit.2.2 hs i]
        exact Fin.isLt _⟩
    have hptr := selectPointers_eq_formula L outerSel innerSel hlp hlx hfit rowsW colsW hrowsW hcolsW hc hμ hnseg
      (toUSize_uget_selectionTable_lt outerSel hnO rowsW hrowsW) hno hni
      (toUSize_uget_lt_of_bounded hlx L.pattern.indices.bounded hnI) hnx hm counts rfl hm2 _ hps
    have hent := getElem_indices_of_fill L outerSel innerSel hfit.2.2 indices hi.1 hi.2
    let offs : Tensor.Offsets outerSel.nnz (size indices) :=
      ⟨Quot.mk _ (wrap ptrs hps),
        (CompressedPattern.Lemmas.offsets_of_eq (submatrixFormula L outerSel innerSel).pattern _ hi.1 hptr).1,
        (CompressedPattern.Lemmas.offsets_of_eq (submatrixFormula L outerSel innerSel).pattern _ hi.1 hptr).2⟩
    let idxMap : Tensor.LookupMap (size indices) innerSel.nnz :=
      ⟨Quot.mk _ (wrap indices rfl),
        CompressedPattern.Lemmas.bounded_of_entries (submatrixFormula L outerSel innerSel).pattern _ hi.1 hent⟩
    some ⟨⟨size indices, offs, idxMap,
      CompressedPattern.Lemmas.sorted_of_entries (submatrixFormula L outerSel innerSel).pattern offs idxMap hi.1
        hptr hent⟩,
      Tensor.Internal.gatherTensor L.values map⟩
  else none

/-! ### A result of the kernel is the formula -/

/-- **A result of the kernel is the formula.** The same number of entries (the sources), the same pointers
(the prefix sums of the counts), the same inner indices (the ranks of the inner indices of the sources) and the
same values (the stored values at the sources). -/
theorem submatrixKernel_eq [Zero X] {ι κ : Type} [IndexInteger ι] [IndexInteger κ] (μ : Type)
    [IndexInteger μ] (L : CompressedLayout X nOuter nInner) (outerSel : SparseVector.Pattern nOuter)
    (innerSel : SparseVector.Pattern nInner) (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers.table)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices.table) (rowsW colsW : Buffer UInt64)
    (hrowsW : rowsW = selectionTable outerSel) (hcolsW : colsW = selectionTable innerSel)
    (hμ : ∀ v, v < L.pattern.nnz + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    (hμ' : ∀ v, v < innerSel.nnz + 1 → toNat (ofNatUSize v v.toUSize : μ) = v)
    {r : CompressedLayout X outerSel.nnz innerSel.nnz}
    (h : submatrixKernel μ L outerSel innerSel sp hp sx hx hlp hlx rowsW colsW hrowsW hcolsW hμ hμ' = some r) :
    r = submatrixFormula L outerSel innerSel := by
  unfold submatrixKernel at h
  split at h
  · rename_i hfit
    dsimp only at h
    injection h with h
    subst h
    have hnO : nOuter < USize.size := by have := hfit.1; omega
    have hnI : nInner < USize.size := by have := hfit.2.1; omega
    have hc : CountFit nInner innerSel.nnz := ⟨hnI, Nat.lt_of_le_of_lt (SparseVector.Lemmas.Pattern.nnz_le innerSel) hnI⟩
    have hF := selectSources_eq_formula L outerSel innerSel hlp hlx hfit.2.2 hnI
      rowsW (size_selectionTable_of_eq outerSel rowsW hrowsW)
      (toNat_get_selectionTable_of_fit outerSel hnO rowsW hrowsW) (rankTable innerSel colsW hcolsW hc).1
      (rankTable innerSel colsW hcolsW hc).2
      (toNat_get_rankTable innerSel colsW hcolsW hc)
      nOuter.toUSize nInner.toUSize L.pattern.nnz.toUSize outerSel.nnz.toUSize (USize.toNat_toUSize_of_lt _ hnO)
      (USize.toNat_toUSize_of_lt _ hfit.2.2)
    have hI := selectInner_eq_formula (μ := μ) L outerSel innerSel hlx hfit.2.2 hnI
      (rankTable innerSel colsW hcolsW hc).1 (rankTable innerSel colsW hcolsW hc).2
      (toNat_get_rankTable innerSel colsW hcolsW hc)
    have hm : outerSel.nnz.toUSize.toNat = outerSel.nnz :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (SparseVector.Lemmas.Pattern.nnz_le outerSel) hnO)
    refine eq_of_entries
      (hI _ _ _ _ _ _ (hF _ _ _ _ _ _ hm _).1 (fun t ht hu => ((hF _ _ _ _ _ _ hm _).2 t ht hu).1) _ hμ').1
      (fun i => ?_) (fun j => ?_) (fun j => ?_)
    · exact congrArg (fun x : IndexArray (outerSel.nnz + 1) => x[i])
        (selectPointers_eq_formula L outerSel innerSel hlp hlx hfit rowsW colsW hrowsW hcolsW hc hμ
          _ _ _ _ _ _ _ _ rfl _ _ _)
    · exact getElem_indices_of_fill L outerSel innerSel hfit.2.2 _
        (hI _ _ _ _ _ _ (hF _ _ _ _ _ _ hm _).1 (fun t ht hu => ((hF _ _ _ _ _ _ hm _).2 t ht hu).1) _ hμ').1
        (hI _ _ _ _ _ _ (hF _ _ _ _ _ _ hm _).1 (fun t ht hu => ((hF _ _ _ _ _ _ hm _).2 t ht hu).1) _ hμ').2 j
    · refine (Tensor.Internal.getElem_gatherTensor _ _ j).trans ?_
      rw [getElem_values_submatrixFormula]
      refine congrArg (fun k => L.values[k]) (Fin.ext ?_)
      exact getElem_ofBuffer_sources L outerSel innerSel _ (hF _ _ _ _ _ _ hm _).1 (hF _ _ _ _ _ _ hm _).2
        hfit.2.2 _ j
  · cases h

end CompressedLayout.Internal

end NumLean
