module

public import NumLean.Tensor.CompressedLemmas
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Loop.Internal.RcoNative
public import NumLean.Loop.Range.RcoLoops

/-!
# The segment walk of the compressed kernels

The kernels over a compressed pattern share one shape, the walk, written here once as `segmentWalk`. Its users,
each with its `load` and its `step`:

* `scatterProductKernel` (`Sparse/Internal/Product/ScatterKernels.lean`): `load o := x[o]`, the
  step `out[j] += vals[k] * xo`;
* `rowMatrixKernel` and `scatterMatrixKernel` (`MatrixKernels.lean`): `load o :=` the block offset of the segment,
  the step `addScaledBlock`;
* `blockProductKernel` and `blockScatterKernel` (`Sparse/Internal/BlockProduct/`): the block steps;
* `mirrorFoldKernel` (`Sparse/Internal/Symmetry/Kernels.lean`): `load o := o`, the step
  `f acc vals[k] w` with `w` read at the search of `o` in the segment `j`.

Two kernels have the shape and keep loops of their own, recorded exceptions:

* the scalar row kernel `segmentProductKernel` (`segmentProductLoop`, `segmentDotLoop`): its sum stays in a
  register, where the walk's state, the output, would be read and written at every stored entry (about 10 to
  25 % slower in the `spmv` benchmark; see `Sparse/Internal/Product/RowKernels.lean`). Its
  specification (`getElem_segmentProductKernel`) uses `segmentLoop_eq_foldl`, the outer-loop theorem below, so
  that theorem and the lemmas of its statement (`toUSize_lt_of_lt`, `toNat_toUSize_stop_le`,
  `succ_lt_size_pointers`) are public;
* `Tensor.Offsets.Internal.positionsLoop` (`Tensor/Internal/Offsets/Positions/Kernels.lean`): it tests the end of a segment instead of clamping it, so that the start of
  every segment is the number of entries it has pushed, the count of `pushAt`.

**The walk.** An outer `USize` loop runs over the segments `o < no`, with the pointers in the store `sp`;
`cur` is the start of the segment `o`. It reads `next := toUSize sp[o + 1]` and clamps it to the number `nx` of
stored positions, `stop := if next ≤ nx then next else nx` (which is `min next nx` at `USize`), so that every
read of `sx` is in range whatever the pointers, with no `lcProof`; the clamp never acts on the pointers of a
pattern. For the segment it reads `x := load o` once, then the inner loop `segmentWalkSegment` runs over
`cur ≤ k < stop` and applies `step k j hk hj x s` at every stored position, `j := toUSize sx[k]` its inner
index, bounded by `hb`. The outer loop goes on at `o + 1` from `next`. `segmentWalkStart` starts it at the
segment `0` from `cur = toUSize sp[0]`. A product gives its `load` (the segment's entry of the input, or
the segment itself) and its `step` (one update of the state, often a subtype carrying the size of the
output), all `@[specialize]`, so the walk is compiled for them.

**What it computes.** On the stores of a pattern (`hlp`, `hlx`), with `no = nOuter`, `nx = nnz` and inner
indices that fit a `USize`:

* `segmentWalk_eq_foldl`: the walk is the `Fin.foldl` over the segments of the `Fin.foldl` of `step` over
  the stored positions `start o + t` of the segment, with the inner index and `x = load o`, the order of
  `CompressedLayout.foldStored`. It is `segmentLoop_eq_foldl` for the outer loop and `rangeLoop_eq_foldl`
  (in `NumLean/Loop/Internal/RcoNative.lean`) for the inner one;
* `obs_segmentWalk_eq_foldSegment` (row form): if every step changes only the slot of its segment, the slot
  `q` after the walk is `L.foldSegment q`; `obs_segmentWalk_eq_foldInner` (scatter form): if every step
  changes only the slot of its inner index, it is `L.foldInner q`. Both are `Fin.obs_foldl_eq_foldl` (in
  `NumLean/Mathlib/Data/Fin/Foldl.lean`) twice; a product's specification needs only its step lemma.

A kernel runs the walk under a size test (`if h : fit then some (segmentWalkStart …) else none`); that a
result `some y` has passed the test is core's `Option.dite_none_right_eq_some`, so no fit lemma of its own
is needed.

The facts that these proofs need, stated once for any loop given by its unfolding equation:

* the pointer facts through the link `hlp : Quot.mk _ (wrap sp hp) = p.pointers` of a store `sp` with the
  pointers of `p`: the read `toNat_toUSize_uget_pointers`, the clamped end of a segment
  `toNat_min_toUSize_uget_pointers` (`p.stop o`, the clamp returns the pointer since the pointers are at most
  `nnz`); the first pointer and the unclamped end (`p.stop o`, the next `cur`) are private lemmas;
* `segmentLoop_eq_foldl`: the outer loop from `o = 0` and `cur = pointers[0]` is the `Fin.foldl nOuter` of
  its body at `cur = p.start o` and `stop = p.stop o`.
-/

@[expose] public section

namespace NumLean

namespace CompressedPattern.Internal

open IndexInteger IndexArray.Internal

/-! ### The pointers through their link -/

section Pointers

variable {ι : Type} [IndexInteger ι] {nOuter nInner : Nat} (p : CompressedPattern nOuter nInner)
  {sp : Store ι} {hp : size sp = nOuter + 1}

/-- Through the link `hlp`, the pointer `i` read as a `USize` is `p.pointers[i]`: the pointers are at most
`nnz`, which fits a `USize`. -/
theorem toNat_toUSize_uget_pointers (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hnnz : p.nnz < USize.size) (i : USize) (hi : i.toNat < size sp) :
    (toUSize (uget sp i hi)).toNat = p.pointers[i.toNat]'(hp ▸ hi) := by
  have he : toNat (uget sp i hi) = p.pointers[i.toNat]'(hp ▸ hi) := toNat_uget_eq_entry hlp i hi
  have hle := IndexArray.Lemmas.OffsetsValid.le_nValues p.pointersValid ⟨i.toNat, hp ▸ hi⟩
  rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_of_le_of_lt hle hnnz), he]

/-- Through the link `hlp`, the first pointer read as a `USize` is `0`. -/
private theorem toUSize_uget_pointers_zero (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hnnz : p.nnz < USize.size) (h0 : (0 : USize).toNat < size sp) : toUSize (uget sp 0 h0) = 0 := by
  apply USize.toNat_inj.mp
  rw [toNat_toUSize_uget_pointers p hlp hnnz 0 h0]
  simp only [USize.toNat_zero]
  exact IndexArray.Lemmas.OffsetsValid.zero p.pointersValid

/-- The pointer `o + 1` of the segment `o < nOuter` can be read from the store. -/
theorem succ_lt_size_pointers {no : USize} (hno : no.toNat = nOuter) (hp : size sp = nOuter + 1)
    {o : USize} (ho : o < no) : (o + 1).toNat < size sp := by
  have := USize.lt_iff_toNat_lt.mp ho
  rw [USize.toNat_add_one_of_lt ho, hp]; omega

/-- Through the link `hlp`, the pointer `o + 1` of a segment `o < no = nOuter`, read as a `USize`, is the
end of the segment `o`, which is the start of the segment `o + 1`, the next `cur` of a segment loop. -/
private theorem toNat_toUSize_uget_pointers_succ (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    (hnnz : p.nnz < USize.size) {no : USize} (hno : no.toNat = nOuter) {o : USize} (ho : o < no)
    (h1 : (o + 1).toNat < size sp) :
    (toUSize (uget sp (o + 1) h1)).toNat = p.stop ⟨o.toNat, hno ▸ USize.lt_iff_toNat_lt.mp ho⟩ := by
  rw [toNat_toUSize_uget_pointers p hlp hnnz _ h1, CompressedPattern.Lemmas.stop_eq]
  simp only [USize.toNat_add_one_of_lt ho]

/-- The end of a segment, clamped to `nx = nnz` as the kernels do, is at most `nx`. -/
theorem toNat_min_le (next nx : USize) : (min next nx).toNat ≤ nx.toNat := by
  show (if next ≤ nx then next else nx).toNat ≤ nx.toNat
  split
  · exact USize.le_iff_toNat_le.mp (by assumption)
  · exact Nat.le_refl _

/-- Through the link `hlp`, the end of the segment `o < no = nOuter` clamped to `nx = nnz` is
`p.stop o`: the pointers are at most `nnz`, so the clamp returns the pointer. -/
theorem toNat_min_toUSize_uget_pointers (hlp : Quot.mk _ (wrap sp hp) = p.pointers) {no nx : USize}
    (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz) {o : USize} (ho : o < no)
    (h1 : (o + 1).toNat < size sp) :
    (min (toUSize (uget sp (o + 1) h1)) nx).toNat =
      p.stop ⟨o.toNat, hno ▸ USize.lt_iff_toNat_lt.mp ho⟩ := by
  have hnext := toNat_toUSize_uget_pointers_succ p hlp (hnx ▸ nx.toNat_lt_size) hno ho h1
  have hle : toUSize (uget sp (o + 1) h1) ≤ nx :=
    USize.le_iff_toNat_le.mpr (by rw [hnext, hnx]; exact CompressedPattern.Lemmas.stop_le_nnz p _)
  show (if toUSize (uget sp (o + 1) h1) ≤ nx then _ else nx).toNat = _
  simp only [hle, ↓reduceIte, hnext]

end Pointers

/-! ### The loop over the segments -/

section SegmentLoop

variable {σ : Type _} {ι : Type} [IndexInteger ι] {nOuter nInner : Nat}
  (p : CompressedPattern nOuter nInner) {sp : Store ι} {hp : size sp = nOuter + 1}

/-- The segment `o < nOuter` as a `USize` is below `no = nOuter`. -/
theorem toUSize_lt_of_lt {no : USize} (hno : no.toNat = nOuter) {o : Nat} (ho : o < nOuter) :
    o.toUSize < no := by
  have := no.toNat_lt_size
  apply USize.lt_iff_toNat_lt.mpr
  rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega

/-- The end of a segment as a `USize` is at most `nx = nnz`. -/
theorem toNat_toUSize_stop_le {nx : USize} (hnx : nx.toNat = p.nnz) (o : Fin nOuter) :
    (p.stop o).toUSize.toNat ≤ nx.toNat := by
  have := nx.toNat_lt_size
  have := CompressedPattern.Lemmas.stop_le_nnz p o
  rw [USize.toNat_toUSize_of_lt _ (by omega)]; omega

/-- The body of the segment `j`, at its start and end, and nothing from `nOuter` on. -/
private def guardedBody {no nx : USize} (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz)
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ) (j : Nat)
    (s : σ) : σ :=
  if h : j < nOuter then
    body j.toUSize (toUSize_lt_of_lt hno h) (p.start ⟨j, h⟩).toUSize (p.stop ⟨j, h⟩).toUSize
      (toNat_toUSize_stop_le p hnx ⟨j, h⟩) s
  else s

/-- A body does not depend on how its segment, start and end are written. -/
private theorem body_congr {no nx : USize}
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    {o o' cur cur' stop stop' : USize} (eo : o = o') (ec : cur = cur') (es : stop = stop') (ho : o < no)
    (ho' : o' < no) (hs : stop.toNat ≤ nx.toNat) (hs' : stop'.toNat ≤ nx.toNat) (s : σ) :
    body o ho cur stop hs s = body o' ho' cur' stop' hs' s := by
  subst eo ec es; rfl

/-- The loop from the segment `o`, `cur` being its start, is the fold of the guarded bodies of the
segments `o, o + 1, …, nOuter - 1`. -/
private theorem segmentLoop_eq_foldl_guarded (hlp : Quot.mk _ (wrap sp hp) = p.pointers)
    {no nx : USize} (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz) (loop : USize → USize → σ → σ)
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    (hloop : ∀ (o cur : USize) (s : σ), loop o cur s =
      if ho : o < no then
        loop (o + 1) (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          (body o ho cur (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx)
            (toNat_min_le _ _) s)
      else s)
    (o cur : USize) (hoo : o.toNat ≤ nOuter) (hcur : cur.toNat = p.pointers[o.toNat]'(by omega))
    (s : σ) :
    loop o cur s =
      Fin.foldl (nOuter - o.toNat) (fun s t => guardedBody p hno hnx body (o.toNat + t.1) s) s := by
  have hnnz : p.nnz < USize.size := hnx ▸ nx.toNat_lt_size
  rw [hloop]
  by_cases ho : o < no
  · have ho' := USize.lt_iff_toNat_lt.mp ho
    have h1 := USize.toNat_add_one_of_lt ho
    have hs1 := succ_lt_size_pointers hno hp ho
    have hnext := toNat_toUSize_uget_pointers_succ p hlp hnnz hno ho hs1
    have hstop := toNat_min_toUSize_uget_pointers p hlp hno hnx ho hs1
    simp only [ho, ↓reduceDIte]
    rw [segmentLoop_eq_foldl_guarded hlp hno hnx loop body hloop (o + 1) _ (by omega)
      (by rw [hnext, CompressedPattern.Lemmas.stop_eq]; simp only [h1]), h1]
    obtain ⟨m, hm⟩ : ∃ m, nOuter - o.toNat = m + 1 := ⟨nOuter - o.toNat - 1, by omega⟩
    rw [hm, Fin.foldl_succ, show nOuter - (o.toNat + 1) = m by omega]
    congr 1
    · funext s t
      simp only [Fin.val_succ, show o.toNat + 1 + t.1 = o.toNat + (t.1 + 1) by omega]
    · have hlt : o.toNat < nOuter := by omega
      have hsz := CompressedPattern.Lemmas.stop_le_nnz p ⟨o.toNat, hlt⟩
      simp only [guardedBody, Fin.val_zero, Nat.add_zero, hlt, ↓reduceDIte]
      refine body_congr body (by rw [Nat.toUSize_eq]; exact USize.ofNat_toNat.symm) ?_ ?_ _ _ _ _ s
      · apply USize.toNat_inj.mp
        rw [hcur, USize.toNat_toUSize_of_lt _ (by have := CompressedPattern.Lemmas.start_le_nnz p ⟨o.toNat, hlt⟩; omega)]
        rfl
      · apply USize.toNat_inj.mp
        rw [hstop, USize.toNat_toUSize_of_lt _ (by omega)]
  · have : ¬ o.toNat < no.toNat := fun h => ho (USize.lt_iff_toNat_lt.mpr h)
    simp only [ho, ↓reduceDIte, show nOuter - o.toNat = 0 by omega, Fin.foldl_zero]
termination_by nOuter - o.toNat
decreasing_by
  have := USize.toNat_add_one_of_lt ho
  have := USize.lt_iff_toNat_lt.mp ho
  omega

/-- **A segment loop is a fold over the segments.** The outer loop of a compressed kernel over the
segments `o < no = nOuter` of `p`, with the pointers in the store `sp` (linked by `hlp`) and `nx = nnz`,
given by its unfolding equation `hloop`: the body of the segment `o` runs from `cur` to the clamped end
`min sp[o + 1] nx`, and the loop goes on from `sp[o + 1]`. From `o = 0` and `cur = sp[0]` it is the
`Fin.foldl` of the bodies at `cur = p.start o` and `stop = p.stop o`. -/
theorem segmentLoop_eq_foldl (hlp : Quot.mk _ (wrap sp hp) = p.pointers) {no nx : USize}
    (hno : no.toNat = nOuter) (hnx : nx.toNat = p.nnz) (loop : USize → USize → σ → σ)
    (body : (o : USize) → o < no → (cur stop : USize) → stop.toNat ≤ nx.toNat → σ → σ)
    (hloop : ∀ (o cur : USize) (s : σ), loop o cur s =
      if ho : o < no then
        loop (o + 1) (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          (body o ho cur (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx)
            (toNat_min_le _ _) s)
      else s)
    (h0 : (0 : USize).toNat < size sp) (s : σ) :
    loop 0 (toUSize (uget sp 0 h0)) s =
      Fin.foldl nOuter (fun s o => body o.1.toUSize (toUSize_lt_of_lt hno o.2) (p.start o).toUSize
        (p.stop o).toUSize (toNat_toUSize_stop_le p hnx o) s) s := by
  have hnnz : p.nnz < USize.size := hnx ▸ nx.toNat_lt_size
  rw [segmentLoop_eq_foldl_guarded p hlp hno hnx loop body hloop 0 _ (Nat.zero_le _)
    (by rw [toUSize_uget_pointers_zero p hlp hnnz h0]; simp only [USize.toNat_zero];
        exact (IndexArray.Lemmas.OffsetsValid.zero p.pointersValid).symm)]
  simp only [USize.toNat_zero, Nat.sub_zero, Nat.zero_add]
  congr 1
  funext s o
  simp only [guardedBody, Fin.val_cast, o.2, ↓reduceDIte]

end SegmentLoop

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
pointers and `sx` the `nx` inner indices; `no ≤ nOuter`, and `load` gets `o' < nOuter` as a proof. -/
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

/-- The walk from its start: the segment `0`, from `cur = toUSize sp[0]` (the first pointer, `0` for the
pointers of a pattern). -/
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

universe u

variable {V : Type u} {Vs K : Type} {nV : Nat} [HasDefaultFlatRepr V Vs] [ArrayType Vs K]
  [HasFlatRepr V Vs nV]

/-- **The walk is the fold of its steps in the order of `foldStored`.** On the stores `sp` of the pointers and
`sx` of the inner indices of the pattern of `L` (linked by `hlp` and `hlx`), with `no = nOuter` segments,
`nx = nnz` positions and inner indices that fit a `USize` (`hnInner`), the walk from its start is the
`Fin.foldl` over the segments `o` of the `Fin.foldl` over the stored positions `start o + t` of the segment
of `step` at that position, its inner index and `x = load o`. -/
theorem segmentWalk_eq_foldl (L : CompressedLayout V nOuter nInner) (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = L.pattern.nnz) (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers)
    (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < L.pattern.nnz → j.toNat < nInner → X → σ → σ) {no nx : USize}
    (hno : no.toNat = nOuter) (hnx : nx.toNat = L.pattern.nnz) (hnInner : nInner < USize.size) (s : σ) :
    segmentWalkStart sp sx hx hb load step no nx (by rw [hno, hp]; exact Nat.lt_succ_self _)
        (Nat.le_of_eq hno) (by rw [hnx, hx]) s =
      Fin.foldl nOuter (fun s o => Fin.foldl (L.pattern.segmentLength o) (fun s t =>
        step (L.segmentPosition o t).1.toUSize (L.innerIndex (L.segmentPosition o t)).1.toUSize
          (USize.toNat_toUSize_lt_of_lt (L.segmentPosition o t).2 (hnx ▸ nx.toNat_lt_size))
          (USize.toNat_toUSize_lt_of_lt (L.innerIndex (L.segmentPosition o t)).2 hnInner)
          (load o.1.toUSize (USize.toNat_toUSize_lt_of_lt o.2 (hno ▸ no.toNat_lt_size))) s) s) s := by
  have hnnz : L.pattern.nnz < USize.size := hnx ▸ nx.toNat_lt_size
  have hnoO : no.toNat ≤ nOuter := Nat.le_of_eq hno
  have hnxs : nx.toNat ≤ size sx := by rw [hnx, hx]
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  refine (segmentLoop_eq_foldl L.pattern hlp hno hnx
    (fun o cur s => segmentWalk sp sx hx hb load step no nx (by rw [hno, hp]; exact Nat.lt_succ_self _)
      hnoO hnxs o cur s)
    (fun o ho cur stop hstop s => segmentWalkSegment sx hx hb step
      (load o (by have := USize.lt_iff_toNat_lt.mp ho; omega)) stop (Nat.le_trans hstop hnxs) cur s)
    (fun o cur s => by rw [segmentWalk]; rfl) h0 s).trans ?_
  congr 1
  funext s o
  -- the segment `o`: its stored positions, a range loop
  have hstart : (L.pattern.start o).toUSize.toNat = L.pattern.start o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (CompressedPattern.Lemmas.start_le_nnz L.pattern o) hnnz)
  have hstop : (L.pattern.stop o).toUSize.toNat = L.pattern.stop o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (CompressedPattern.Lemmas.stop_le_nnz L.pattern o) hnnz)
  have hn : (L.pattern.stop o).toUSize.toNat - (L.pattern.start o).toUSize.toNat =
      L.pattern.segmentLength o := by
    rw [hstart, hstop]; rfl
  have hst : (L.pattern.stop o).toUSize.toNat ≤ size sx :=
    Nat.le_trans (toNat_toUSize_stop_le L.pattern hnx o) hnxs
  refine (rangeLoop_eq_foldl (L.pattern.stop o).toUSize
    (fun k s => segmentWalkSegment sx hx hb step
      (load o.1.toUSize (by have := USize.lt_iff_toNat_lt.mp (toUSize_lt_of_lt hno o.2); omega))
      (L.pattern.stop o).toUSize hst k s)
    (fun k hk s =>
      have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hst
      step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks)
        (load o.1.toUSize (by have := USize.lt_iff_toNat_lt.mp (toUSize_lt_of_lt hno o.2); omega)) s)
    (fun k s => by rw [segmentWalkSegment]) _ hn s).trans ?_
  congr 1
  funext s t
  -- the position `start o + t` and its inner index
  have hK : ((L.pattern.start o).toUSize.toNat + t.1).toUSize = (L.segmentPosition o t).1.toUSize := by
    rw [hstart]; rfl
  have hks : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat < size sx := by
    rw [hK, hx]; exact USize.toNat_toUSize_lt_of_lt (L.segmentPosition o t).2 hnnz
  have hKn : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat = (L.segmentPosition o t).1 := by
    rw [hK]; exact USize.toNat_toUSize_of_lt _ (Nat.lt_trans (L.segmentPosition o t).2 hnnz)
  have he := toNat_uget_eq_entry hlx _ hks
  have hj : toUSize (uget sx ((L.pattern.start o).toUSize.toNat + t.1).toUSize hks) =
      (L.innerIndex (L.segmentPosition o t)).1.toUSize := by
    have hi : toNat (uget sx ((L.pattern.start o).toUSize.toNat + t.1).toUSize hks) =
        (L.innerIndex (L.segmentPosition o t)).1 := by
      rw [he]
      show entry L.pattern.indices _ = entry L.pattern.indices (L.segmentPosition o t)
      exact congrArg _ (Fin.ext hKn)
    apply USize.toNat_inj.mp
    rw [toNat_toUSize _ (by rw [hi]; exact Nat.lt_trans (L.innerIndex _).2 hnInner), hi,
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (L.innerIndex _).2 hnInner)]
  exact step_congr step hK hj _ _ _ _ _ s

/-- **The slot of a segment (row form).** If the step at a stored position `k`, in the segment `o` (whose
`load o` it gets), changes only the slot `o` of the state, by `f` with the inner index and the value of `k`
(`hstep`), then the slot `q` after the walk is `L.foldSegment q` of `f`, from the slot `q` of the start
state. The hypotheses are those of `segmentWalk_eq_foldl`. -/
theorem obs_segmentWalk_eq_foldSegment {α : Type _} (L : CompressedLayout V nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < L.pattern.nnz → j.toNat < nInner → X → σ → σ) {no nx : USize}
    (hno : no.toNat = nOuter) (hnx : nx.toNat = L.pattern.nnz) (hnInner : nInner < USize.size)
    (obs : Fin nOuter → σ → α) (f : α → Fin nInner → V → α)
    (hstep : ∀ (o : Fin nOuter) (k : Fin L.pattern.nnz) (s : σ) (q : Fin nOuter),
      obs q (step k.1.toUSize (L.innerIndex k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nx.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hnInner)
        (load o.1.toUSize (USize.toNat_toUSize_lt_of_lt o.2 (hno ▸ no.toNat_lt_size))) s) =
        if o = q then f (obs q s) (L.innerIndex k) L.values[k] else obs q s)
    (s : σ) (q : Fin nOuter) :
    obs q (segmentWalkStart sp sx hx hb load step no nx (by rw [hno, hp]; exact Nat.lt_succ_self _)
        (Nat.le_of_eq hno) (by rw [hnx, hx]) s) =
      L.foldSegment q (obs q s) f := by
  rw [segmentWalk_eq_foldl L sp hp sx hx hlp hlx hb load step hno hnx hnInner s]
  -- the segment `o` changes the slot `q` only if `o = q`, by its fold
  refine (Fin.obs_foldl_eq_foldl _ (obs q) id (fun o acc => L.foldSegment o acc f) q (fun o s => ?_) s).trans
    (Fin.foldl_update_of_eq id _ q (obs q s) q Function.injective_id rfl)
  rw [Fin.obs_foldl_eq_foldl _ (obs q) (fun _ => o)
    (fun t acc => f acc (L.innerIndex (L.segmentPosition o t)) L.values[L.segmentPosition o t]) q
    (fun t s => hstep o (L.segmentPosition o t) s q) s]
  by_cases hoq : o = q
  · subst hoq
    simp only [id, ↓reduceIte]
    rfl
  · rw [ite_eq_right (show ¬ id o = q from hoq)]
    exact Fin.foldl_update_of_forall_ne _ _ _ _ (fun _ => hoq)

/-- **The slot of an inner index (scatter form).** If the step at a stored position `k`, in the segment `o`
(whose `load o` it gets), changes only the slot of its inner index, by `f` with `o` and the value of `k`
(`hstep`), then the slot `q` after the walk is `L.foldInner q` of `f`, from the slot `q` of the start state.
The hypotheses are those of `segmentWalk_eq_foldl`. -/
theorem obs_segmentWalk_eq_foldInner {α : Type _} (L : CompressedLayout V nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < L.pattern.nnz → j.toNat < nInner → X → σ → σ) {no nx : USize}
    (hno : no.toNat = nOuter) (hnx : nx.toNat = L.pattern.nnz) (hnInner : nInner < USize.size)
    (obs : Fin nInner → σ → α) (f : α → Fin nOuter → V → α)
    (hstep : ∀ (o : Fin nOuter) (k : Fin L.pattern.nnz) (s : σ) (q : Fin nInner),
      obs q (step k.1.toUSize (L.innerIndex k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nx.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hnInner)
        (load o.1.toUSize (USize.toNat_toUSize_lt_of_lt o.2 (hno ▸ no.toNat_lt_size))) s) =
        if L.innerIndex k = q then f (obs q s) o L.values[k] else obs q s)
    (s : σ) (q : Fin nInner) :
    obs q (segmentWalkStart sp sx hx hb load step no nx (by rw [hno, hp]; exact Nat.lt_succ_self _)
        (Nat.le_of_eq hno) (by rw [hnx, hx]) s) =
      L.foldInner q (obs q s) f := by
  rw [segmentWalk_eq_foldl L sp hp sx hx hlp hlx hb load step hno hnx hnInner s]
  -- every segment changes the slot `q` by its fold over the stored index `q`
  refine (Fin.obs_foldl_eq_foldl _ (obs q) (fun _ => ()) (fun o acc =>
    L.foldSegment o acc fun acc' n' v => if n' = q then f acc' o v else acc') () (fun o s => ?_) s).trans ?_
  · rw [Fin.obs_foldl_eq_foldl _ (obs q) (fun t => L.innerIndex (L.segmentPosition o t))
      (fun t acc => f acc o L.values[L.segmentPosition o t]) q
      (fun t s => hstep o (L.segmentPosition o t) s q) s]
    simp only [↓reduceIte]
    rfl
  · simp only [↓reduceIte]
    rfl

end Walk

end CompressedPattern.Internal

end NumLean
