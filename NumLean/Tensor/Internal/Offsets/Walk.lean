/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Offsets.SearchSegment
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops

/-!
# The segment walk over `Offsets` and a `LookupMap`

The kernels that visit the values of the segments of some `Offsets`, each value with its entry of a `LookupMap` (the
pointers and the inner indices of a compressed matrix), share one shape, the walk, written here once as
`segmentWalk`. Its users, each with its `load` and its `step`:

* the scatter forms of the segmented products (the product of the transpose of a compressed matrix with a
  vector or a matrix, and their block forms): `load s` reads the entry of the input at the segment `s` (or the
  offset of its block), the step adds the stored value times it to the output at the inner index;
* the row forms of the segmented products with a matrix operand, whose `load s` is the offset of the block of
  the output of the segment `s`;
* the mirrored fold of the symmetry check: `load s := s`, the step `f acc vals[k] w` with `w` read at the
  search of `s` in the segment of the inner index.

Two kernels have the shape and keep loops of their own, recorded exceptions:

* `Tensor.Ragged.Internal.segmentGatherDotKernel` (`Tensor/Internal/Ragged/DotKernels.lean`), the kernel of
  `Ragged.segmentGatherDot`, the scalar row form of the segmented product: its sum stays in a register, where the
  walk's state, the output, would be read and written at every stored value (about 10 to 25 % slower in the `spmv`
  benchmark). Its specification uses `segmentLoop_eq_foldl`, the outer-loop theorem below, so that theorem and the lemmas of its
  statement (`toUSize_lt_of_lt`, `toNat_toUSize_finish_le`, `succ_lt_size_table`) are public;
* `Tensor.Offsets.Internal.positionsLoop` (`Tensor/Internal/Offsets/Positions/Kernels.lean`): it tests the end of a
  segment instead of clamping it, so that the start of every segment is the number of entries it has pushed, the
  count of `pushAt`.

**The walk.** An outer `USize` loop runs over the segments `o < no`, with the offsets in the store `sp`; `cur` is the
start of the segment `o`. It reads `next := toUSize sp[o + 1]` and clamps it to the number `nx` of values,
`stop := if next ≤ nx then next else nx` (which is `min next nx` at `USize`), so that every read of `sx` is in range
whatever the offsets, with no `lcProof`; the clamp never acts on valid offsets. For the segment it reads
`x := load o` once, then the inner loop `segmentWalkSegment` runs over `cur ≤ k < stop` and applies
`step k j hk hj x s` at every value, `j := toUSize sx[k]` its entry of the map, bounded by `hb`. The outer loop goes
on at `o + 1` from `next`. `segmentWalkStart` starts it at the segment `0` from `cur = toUSize sp[0]`. A kernel gives
its `load` (the segment's entry of the input, or the segment itself) and its `step` (one update of the state, often a
subtype carrying the size of the output), all `@[specialize]`, so the walk is compiled for them.

**What it computes.** On the stores of `o : Offsets nSegments nValues` and of the table of
`map : LookupMap nValues nInner` (`hlp`, `hlx`), with `no = nSegments`, `nx = nValues` and `nInner` below
`USize.size`:

* `segmentWalk_eq_foldl`: the walk is the `Fin.foldl` over the segments `s` of `o.foldSegment s` of `step` at the
  position `k`, its entry `map.get k` and `x = load s`. It is `segmentLoop_eq_foldl` for the outer loop and
  `rangeLoop_eq_foldl` (in `NumLean/Loop/Internal/RcoNative.lean`) for the inner one;
* `obs_segmentWalk_eq_foldSegment` (row form): if every step changes only the slot of its segment, the slot `q`
  after the walk is `o.foldSegment q`; `obs_segmentWalk_eq_foldl_foldSegment` (scatter form): if every step changes
  only the slot of its entry of the map, the slot `q` is the fold over the segments of `o.foldSegment` restricted to
  the positions `k` with `map.get k = q`. Both are `Fin.obs_foldl_eq_foldl` (in `NumLean/Mathlib/Data/Fin/Foldl.lean`)
  twice; a kernel's specification needs only its step lemma.

A kernel runs the walk under a size test (`if h : fit then some (segmentWalkStart …) else none`); that a result
`some y` has passed the test is core's `Option.dite_none_right_eq_some`, so no fit lemma of its own is needed.

The reads of the table that these proofs need (`toNat_toUSize_uget_table`, `toNat_min_toUSize_uget_table`, …) are
those of `Tensor/Internal/Offsets/SearchSegment.lean`, shared with the search in a segment. The outer loop, stated
once for any loop given by its unfolding equation, is `segmentLoop_eq_foldl`: from the segment `0` and
`cur = o.table[0]` it is the `Fin.foldl nSegments` of its body at `cur = o.start s` and `stop = o.finish s`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Offsets.Internal

open IndexInteger IndexArray.Internal

/-! ### The loop over the segments -/

section SegmentWalkLoops

variable {σ : Type _} {ι : Type} [IndexInteger ι] {nSegments nValues : Nat}
  (o : Offsets nSegments nValues) {sp : Store ι} {hp : size sp = nSegments + 1}

/-- Through the link `hlp`, the first offset read as a `USize` is `0`. -/
private theorem toUSize_uget_table_zero (hlp : Quot.mk _ (wrap sp hp) = o.table)
    (hnValues : nValues < USize.size) (h0 : (0 : USize).toNat < size sp) : toUSize (uget sp 0 h0) = 0 := by
  apply USize.toNat_inj.mp
  rw [toNat_toUSize_uget_table o hlp hnValues 0 h0]
  simp only [USize.toNat_zero]
  exact Tensor.Lemmas.Offsets.getElem_zero o

/-- The segment `s < nSegments` as a `USize` is below `ns = nSegments`. -/
theorem toUSize_lt_of_lt {ns : USize} (hns : ns.toNat = nSegments) {s : Nat} (hs : s < nSegments) :
    s.toUSize < ns := by
  have := ns.toNat_lt_size
  apply USize.lt_iff_toNat_lt.mpr
  rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega

/-- The end of a segment of `o` as a `USize` is at most `nx = nValues`. -/
theorem toNat_toUSize_finish_le {nx : USize} (hnx : nx.toNat = nValues) (s : Fin nSegments) :
    (o.finish s).toUSize.toNat ≤ nx.toNat := by
  have := nx.toNat_lt_size
  have := Tensor.Lemmas.Offsets.finish_le o s
  rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega

/-- The body of the segment `j`, at its start and end, and nothing from `nSegments` on. -/
private def guardedBody {ns nx : USize} (hns : ns.toNat = nSegments) (hnx : nx.toNat = nValues)
    (body : (s : USize) → s < ns → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ) (j : Nat)
    (st : σ) : σ :=
  if h : j < nSegments then
    body j.toUSize (toUSize_lt_of_lt hns h) (o.start ⟨j, h⟩).toUSize (o.finish ⟨j, h⟩).toUSize
      (toNat_toUSize_finish_le o hnx ⟨j, h⟩) st
  else st

/-- A body does not depend on how its segment, start and end are written. -/
private theorem body_congr {ns nx : USize}
    (body : (s : USize) → s < ns → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    {s s' cur cur' stop stop' : USize} (es : s = s') (ec : cur = cur') (et : stop = stop') (hs : s < ns)
    (hs' : s' < ns) (ht : stop.toNat ≤ nx.toNat) (ht' : stop'.toNat ≤ nx.toNat) (st : σ) :
    body s hs cur stop ht st = body s' hs' cur' stop' ht' st := by
  subst es ec et; rfl

/-- The loop from the segment `s`, `cur` being its start, is the fold of the guarded bodies of the
segments `s, s + 1, …, nSegments - 1`. -/
private theorem segmentLoop_eq_foldl_guarded (hlp : Quot.mk _ (wrap sp hp) = o.table)
    {ns nx : USize} (hns : ns.toNat = nSegments) (hnx : nx.toNat = nValues) (loop : USize → USize → σ → σ)
    (body : (s : USize) → s < ns → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    (hloop : ∀ (s cur : USize) (st : σ), loop s cur st =
      if hs : s < ns then
        loop (s + 1) (toUSize (uget sp (s + 1) (succ_lt_size_table hns hp hs)))
          (body s hs cur (min (toUSize (uget sp (s + 1) (succ_lt_size_table hns hp hs))) nx)
            (toNat_min_le _ _) st)
      else st)
    (s cur : USize) (hss : s.toNat ≤ nSegments) (hcur : cur.toNat = o.table[s.toNat]'(by omega))
    (st : σ) :
    loop s cur st =
      Fin.foldl (nSegments - s.toNat) (fun st t => guardedBody o hns hnx body (s.toNat + t.1) st) st := by
  have hnValues : nValues < USize.size := hnx ▸ nx.toNat_lt_size
  rw [hloop]
  by_cases hs : s < ns
  · have hs' := USize.lt_iff_toNat_lt.mp hs
    have h1 := USize.toNat_add_one_of_lt hs
    have hs1 := succ_lt_size_table hns hp hs
    have hnext := toNat_toUSize_uget_table_succ o hlp hnValues hns hs hs1
    have hstop := toNat_min_toUSize_uget_table o hlp hns hnx hs hs1
    simp only [hs, ↓reduceDIte]
    rw [segmentLoop_eq_foldl_guarded hlp hns hnx loop body hloop (s + 1) _ (by omega)
      (by rw [hnext, Tensor.Lemmas.Offsets.finish_eq]; simp only [h1]; rfl), h1]
    obtain ⟨m, hm⟩ : ∃ m, nSegments - s.toNat = m + 1 := ⟨nSegments - s.toNat - 1, by omega⟩
    rw [hm, Fin.foldl_succ, show nSegments - (s.toNat + 1) = m by omega]
    congr 1
    · funext st t
      simp only [Fin.val_succ, show s.toNat + 1 + t.1 = s.toNat + (t.1 + 1) by omega]
    · have hlt : s.toNat < nSegments := by omega
      have hsz := Tensor.Lemmas.Offsets.finish_le o ⟨s.toNat, hlt⟩
      simp only [guardedBody, Fin.val_zero, Nat.add_zero, hlt, ↓reduceDIte]
      refine body_congr body (by rw [Nat.toUSize_eq]; exact USize.ofNat_toNat.symm) ?_ ?_ _ _ _ _ st
      · apply USize.toNat_inj.mp
        rw [hcur, USize.toNat_toUSize_of_lt _
          (by have := Tensor.Lemmas.Offsets.start_le o ⟨s.toNat, hlt⟩; omega)]
        rfl
      · apply USize.toNat_inj.mp
        rw [hstop, USize.toNat_toUSize_of_lt _ (by omega)]
  · have : ¬ s.toNat < ns.toNat := fun h => hs (USize.lt_iff_toNat_lt.mpr h)
    simp only [hs, ↓reduceDIte, show nSegments - s.toNat = 0 by omega, Fin.foldl_zero]
termination_by nSegments - s.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hs
  have := USize.lt_iff_toNat_lt.mp hs
  omega

/-- **A segment loop is a fold over the segments.** The outer loop of a kernel over the segments
`s < ns = nSegments` of `o`, with the offsets in the store `sp` (linked by `hlp`) and `nx = nValues`, given by its
unfolding equation `hloop`: the body of the segment `s` runs from `cur` to the clamped end `min sp[s + 1] nx`, and the
loop goes on from `sp[s + 1]`. From `s = 0` and `cur = sp[0]` it is the `Fin.foldl` of the bodies at
`cur = o.start s` and `stop = o.finish s`. -/
theorem segmentLoop_eq_foldl (hlp : Quot.mk _ (wrap sp hp) = o.table) {ns nx : USize}
    (hns : ns.toNat = nSegments) (hnx : nx.toNat = nValues) (loop : USize → USize → σ → σ)
    (body : (s : USize) → s < ns → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    (hloop : ∀ (s cur : USize) (st : σ), loop s cur st =
      if hs : s < ns then
        loop (s + 1) (toUSize (uget sp (s + 1) (succ_lt_size_table hns hp hs)))
          (body s hs cur (min (toUSize (uget sp (s + 1) (succ_lt_size_table hns hp hs))) nx)
            (toNat_min_le _ _) st)
      else st)
    (h0 : (0 : USize).toNat < size sp) (st : σ) :
    loop 0 (toUSize (uget sp 0 h0)) st =
      Fin.foldl nSegments (fun st s => body s.1.toUSize (toUSize_lt_of_lt hns s.2) (o.start s).toUSize
        (o.finish s).toUSize (toNat_toUSize_finish_le o hnx s) st) st := by
  have hnValues : nValues < USize.size := hnx ▸ nx.toNat_lt_size
  rw [segmentLoop_eq_foldl_guarded o hlp hns hnx loop body hloop 0 _ (Nat.zero_le _)
    (by rw [toUSize_uget_table_zero o hlp hnValues h0]; simp only [USize.toNat_zero];
        exact (Tensor.Lemmas.Offsets.getElem_zero o).symm)]
  simp only [USize.toNat_zero, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext st s
  simp only [guardedBody, Fin.val_cast, s.2, ↓reduceDIte]

end SegmentWalkLoops

/-! ### The walk -/

section Walk

variable {σ X : Type _} {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nOuter nInner nnz : Nat}

/-- The inner loop of the walk: the stored positions `k ≤ k' < stop` of one segment, in order, the state
`s` becoming `step k' j hk hj x s` with the inner index `j := toUSize sx[k']`. `sx` holds the `nnz` inner
indices, each below `nInner` (`hb`). -/
@[specialize] def segmentWalkSegment (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) (x : X) (stop : USize)
    (hstop : stop.toNat ≤ size sx) (k : USize) (s : σ) : σ :=
  if hk : k < stop then
    have hks : k.toNat < size sx := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    segmentWalkSegment sx hx hb step x stop hstop (k + 1)
      (step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks) x s)
  else
    s
termination_by stop.toNat - k.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt hk
  have := USize.lt_iff_toNat_lt.mp hk
  omega

/-- The walk from the segment `o` on, `cur` being the start of the segment `o`: for every segment
`o ≤ o' < no`, `next := toUSize sp[o' + 1]`, the inner loop `segmentWalkSegment` with `x := load o'` over
`cur ≤ k < stop`, `stop := if next ≤ nx then next else nx`, and the walk goes on from `next`. `sp` holds the
offsets and `sx` the `nx` inner indices; `no ≤ nOuter`, and `load` gets `o' < nOuter` as a proof. -/
@[specialize] def segmentWalk (sp : Store ι) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) (no nx : USize)
    (hno : no.toNat < size sp) (hnoO : no.toNat ≤ nOuter) (hnx : nx.toNat ≤ size sx) (o cur : USize)
    (s : σ) : σ :=
  if ho : o < no then
    have ho' := USize.lt_iff_toNat_lt.mp ho
    have h1 : (o + 1).toNat < size sp := by rw [USize.toNat_add_one_of_lt ho]; omega
    let next := toUSize (uget sp (o + 1) h1)
    let stop := if next ≤ nx then next else nx
    have hstop : stop.toNat ≤ nx.toNat := by
      dsimp only [stop]
      split
      · exact USize.le_iff_toNat_le.mp (by assumption)
      · exact Nat.le_refl _
    segmentWalk sp sx hx hb load step no nx hno hnoO hnx (o + 1) next
      (segmentWalkSegment sx hx hb step (load o (by omega)) stop (Nat.le_trans hstop hnx) cur s)
  else
    s
termination_by no.toNat - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- The walk from its start: the segment `0`, from `cur = toUSize sp[0]` (the first offset, `0` for valid
offsets). -/
@[inline] def segmentWalkStart (sp : Store ι) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) (no nx : USize)
    (hno : no.toNat < size sp) (hnoO : no.toNat ≤ nOuter) (hnx : nx.toNat ≤ size sx) (s : σ) : σ :=
  segmentWalk sp sx hx hb load step no nx hno hnoO hnx 0
    (toUSize (uget sp 0 (Nat.lt_of_le_of_lt (Nat.zero_le _) hno))) s

/-- A step does not depend on how its position and its inner index are written. -/
private theorem step_congr (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ)
    {k k' j j' : USize} (ek : k = k') (ej : j = j') (hk : k.toNat < nnz) (hk' : k'.toNat < nnz)
    (hj : j.toNat < nInner) (hj' : j'.toNat < nInner) (x : X) (s : σ) :
    step k j hk hj x s = step k' j' hk' hj' x s := by
  subst ek ej; rfl

variable {nSegments nValues : Nat}

/-- **The walk is the fold of its steps over the segments.** On the store `sp` of the offsets `o` and the store `sx`
of the table of `map` (linked by `hlp` and `hlx`), with `ns = nSegments` segments, `nx = nValues` values and entries
of the map that fit a `USize` (`hnInner`), the walk from its start is the `Fin.foldl` over the segments `s` of
`o.foldSegment s` of `step` at the position `k`, its entry `map.get k` and `x = load s`. -/
theorem segmentWalk_eq_foldl (o : Offsets nSegments nValues) (map : LookupMap nValues nInner) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (s : USize) → s.toNat < nSegments → X)
    (step : (k j : USize) → k.toNat < nValues → j.toNat < nInner → X → σ → σ) {ns nx : USize}
    (hns : ns.toNat = nSegments) (hnx : nx.toNat = nValues) (hnInner : nInner < USize.size) (init : σ) :
    segmentWalkStart sp sx hx hb load step ns nx (by rw [hns, hp]; exact Nat.lt_succ_self _)
        (Nat.le_of_eq hns) (by rw [hnx, hx]) init =
      Fin.foldl nSegments (fun st s => o.foldSegment s st fun st k =>
        step k.1.toUSize (map.get k).1.toUSize
          (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nx.toNat_lt_size))
          (USize.toNat_toUSize_lt_of_lt (map.get k).2 hnInner)
          (load s.1.toUSize (USize.toNat_toUSize_lt_of_lt s.2 (hns ▸ ns.toNat_lt_size))) st) init := by
  have hnValues : nValues < USize.size := hnx ▸ nx.toNat_lt_size
  have hnsO : ns.toNat ≤ nSegments := Nat.le_of_eq hns
  have hnxs : nx.toNat ≤ size sx := by rw [hnx, hx]
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  refine (segmentLoop_eq_foldl o hlp hns hnx
    (fun s cur st => segmentWalk sp sx hx hb load step ns nx (by rw [hns, hp]; exact Nat.lt_succ_self _)
      hnsO hnxs s cur st)
    (fun s hs cur stop hstop st => segmentWalkSegment sx hx hb step
      (load s (by have := USize.lt_iff_toNat_lt.mp hs; omega)) stop (Nat.le_trans hstop hnxs) cur st)
    (fun s cur st => by rw [segmentWalk]; rfl) h0 init).trans ?_
  congr 1
  funext st s
  unfold Offsets.foldSegment
  -- the segment `s`: its positions, a range loop
  have hstart : (o.start s).toUSize.toNat = o.start s :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (Tensor.Lemmas.Offsets.start_le o s) hnValues)
  have hfinish : (o.finish s).toUSize.toNat = o.finish s :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (Tensor.Lemmas.Offsets.finish_le o s) hnValues)
  have hn : (o.finish s).toUSize.toNat - (o.start s).toUSize.toNat = o.segmentLength s := by
    rw [hstart, hfinish]; rfl
  have hst : (o.finish s).toUSize.toNat ≤ size sx :=
    Nat.le_trans (toNat_toUSize_finish_le o hnx s) hnxs
  refine (rangeLoop_eq_foldl (o.finish s).toUSize
    (fun k st => segmentWalkSegment sx hx hb step
      (load s.1.toUSize (by have := USize.lt_iff_toNat_lt.mp (toUSize_lt_of_lt hns s.2); omega))
      (o.finish s).toUSize hst k st)
    (fun k hk st =>
      have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hst
      step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks)
        (load s.1.toUSize (by have := USize.lt_iff_toNat_lt.mp (toUSize_lt_of_lt hns s.2); omega)) st)
    (fun k st => by rw [segmentWalkSegment]) _ hn st).trans ?_
  congr 1
  funext st t
  -- the position `start s + t` and its entry of the map
  have hK : ((o.start s).toUSize.toNat + t.1).toUSize = (o.segmentIndex s t).1.toUSize := by
    rw [hstart]; rfl
  have hks : ((o.start s).toUSize.toNat + t.1).toUSize.toNat < size sx := by
    rw [hK, hx]; exact USize.toNat_toUSize_lt_of_lt (o.segmentIndex s t).2 hnValues
  have hKn : ((o.start s).toUSize.toNat + t.1).toUSize.toNat = (o.segmentIndex s t).1 := by
    rw [hK]; exact USize.toNat_toUSize_of_lt _ (Nat.lt_trans (o.segmentIndex s t).2 hnValues)
  have he := toNat_uget_eq_entry hlx _ hks
  have hj : toUSize (uget sx ((o.start s).toUSize.toNat + t.1).toUSize hks) =
      (map.get (o.segmentIndex s t)).1.toUSize := by
    have hi : toNat (uget sx ((o.start s).toUSize.toNat + t.1).toUSize hks) =
        (map.get (o.segmentIndex s t)).1 := by
      rw [he]
      show entry map.table _ = entry map.table (o.segmentIndex s t)
      exact congrArg _ (Fin.ext hKn)
    apply USize.toNat_inj.mp
    rw [toNat_toUSize _ (by rw [hi]; exact Nat.lt_trans (map.get _).2 hnInner), hi,
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (map.get _).2 hnInner)]
  exact step_congr step hK hj _ _ _ _ _ st

/-- **The slot of a segment (row form).** If the step at a position `k`, in the segment `s` (whose `load s` it
gets), changes only the slot `s` of the state, by `f` with the position `k` (`hstep`), then the slot `q` after the
walk is `o.foldSegment q` of `f`, from the slot `q` of the start state. The hypotheses are those of
`segmentWalk_eq_foldl`. -/
theorem obs_segmentWalk_eq_foldSegment {α : Type _} (o : Offsets nSegments nValues)
    (map : LookupMap nValues nInner) (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ)
    (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = o.table)
    (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (s : USize) → s.toNat < nSegments → X)
    (step : (k j : USize) → k.toNat < nValues → j.toNat < nInner → X → σ → σ) {ns nx : USize}
    (hns : ns.toNat = nSegments) (hnx : nx.toNat = nValues) (hnInner : nInner < USize.size)
    (obs : Fin nSegments → σ → α) (f : α → Fin nValues → α)
    (hstep : ∀ (s : Fin nSegments) (k : Fin nValues) (st : σ) (q : Fin nSegments),
      obs q (step k.1.toUSize (map.get k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nx.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (map.get k).2 hnInner)
        (load s.1.toUSize (USize.toNat_toUSize_lt_of_lt s.2 (hns ▸ ns.toNat_lt_size))) st) =
        if s = q then f (obs q st) k else obs q st)
    (init : σ) (q : Fin nSegments) :
    obs q (segmentWalkStart sp sx hx hb load step ns nx (by rw [hns, hp]; exact Nat.lt_succ_self _)
        (Nat.le_of_eq hns) (by rw [hnx, hx]) init) =
      o.foldSegment q (obs q init) f := by
  rw [segmentWalk_eq_foldl o map sp hp sx hx hlp hlx hb load step hns hnx hnInner init]
  -- the segment `s` changes the slot `q` only if `s = q`, by its fold
  refine (Fin.obs_foldl_eq_foldl _ (obs q) id (fun s acc => o.foldSegment s acc f) q (fun s st => ?_)
    init).trans (Fin.foldl_update_of_eq id _ q (obs q init) q Function.injective_id rfl)
  rw [Offsets.foldSegment, Fin.obs_foldl_eq_foldl _ (obs q) (fun _ => s)
    (fun t acc => f acc (o.segmentIndex s t)) q (fun t st => hstep s (o.segmentIndex s t) st q) st]
  by_cases hsq : s = q
  · subst hsq
    simp only [id, ↓reduceIte]
    rfl
  · rw [ite_eq_right (show ¬ id s = q from hsq)]
    exact Fin.foldl_update_of_forall_ne _ _ _ _ (fun _ => hsq)

/-- **The slot of an entry of the map (scatter form).** If the step at a position `k`, in the segment `s` (whose
`load s` it gets), changes only the slot `map.get k` of the state, by `f` with `s` and `k` (`hstep`), then the slot
`q` after the walk is the fold over the segments `s` of `o.foldSegment s` of `f` at the positions `k` with
`map.get k = q`, from the slot `q` of the start state. The hypotheses are those of `segmentWalk_eq_foldl`. -/
theorem obs_segmentWalk_eq_foldl_foldSegment {α : Type _} (o : Offsets nSegments nValues)
    (map : LookupMap nValues nInner) (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ)
    (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = o.table)
    (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (s : USize) → s.toNat < nSegments → X)
    (step : (k j : USize) → k.toNat < nValues → j.toNat < nInner → X → σ → σ) {ns nx : USize}
    (hns : ns.toNat = nSegments) (hnx : nx.toNat = nValues) (hnInner : nInner < USize.size)
    (obs : Fin nInner → σ → α) (f : α → Fin nSegments → Fin nValues → α)
    (hstep : ∀ (s : Fin nSegments) (k : Fin nValues) (st : σ) (q : Fin nInner),
      obs q (step k.1.toUSize (map.get k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nx.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (map.get k).2 hnInner)
        (load s.1.toUSize (USize.toNat_toUSize_lt_of_lt s.2 (hns ▸ ns.toNat_lt_size))) st) =
        if map.get k = q then f (obs q st) s k else obs q st)
    (init : σ) (q : Fin nInner) :
    obs q (segmentWalkStart sp sx hx hb load step ns nx (by rw [hns, hp]; exact Nat.lt_succ_self _)
        (Nat.le_of_eq hns) (by rw [hnx, hx]) init) =
      Fin.foldl nSegments (fun acc s => o.foldSegment s acc fun acc' k =>
        if map.get k = q then f acc' s k else acc') (obs q init) := by
  rw [segmentWalk_eq_foldl o map sp hp sx hx hlp hlx hb load step hns hnx hnInner init]
  -- every segment changes the slot `q` by its fold over the positions whose entry is `q`
  refine (Fin.obs_foldl_eq_foldl _ (obs q) (fun _ => ()) (fun s acc =>
    o.foldSegment s acc fun acc' k => if map.get k = q then f acc' s k else acc') () (fun s st => ?_)
    init).trans ?_
  · rw [Offsets.foldSegment, Fin.obs_foldl_eq_foldl _ (obs q) (fun t => map.get (o.segmentIndex s t))
      (fun t acc => f acc s (o.segmentIndex s t)) q (fun t st => hstep s (o.segmentIndex s t) st q) st]
    simp only [↓reduceIte]
    rfl
  · simp only [↓reduceIte]

end Walk

end Tensor.Offsets.Internal

end NumLean
