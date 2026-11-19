module

public import NumLean.Sparse

@[expose] public section

/-! Compile-time tests: every segment loop of the compressed kernels, and the walk
`CompressedPattern.Internal.segmentWalk`, has the unfolding equation of
`CompressedPattern.Internal.segmentLoop_eq_foldl`, and every loop over the stored positions of one
segment, and the inner loop `segmentWalkSegment` of the walk, the one of `rangeLoop_eq_foldl`. Each
`example` is the hypothesis `hloop` of the lemma at one loop, with the step or the body of that loop
written out, and is proved by unfolding the loop once. -/

namespace NumLean.Tests.CompressedSegmentLoop

open IndexInteger IndexArray.Internal CompressedLayout.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι]
  [IndexInteger κ]

/-! ### The loops over the stored positions of a segment: `rangeLoop_eq_foldl` -/

section Range

variable (sx : Store κ) (vals : Rs) (stop : USize) (hstop : stop.toNat ≤ size sx)
  (hv : stop.toNat ≤ ArrayType.size vals)

example (xs : Rs)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ArrayType.size xs) :
    ∀ (k : USize) (acc : R), segmentDotLoop sx vals xs stop hstop hv hb k acc =
      if hk : k < stop then
        segmentDotLoop sx vals xs stop hstop hv hb (k + 1)
          (acc + ArrayType.uget vals k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv) *
            ArrayType.uget xs _ (hb k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop)))
      else acc := by
  intro k acc; rw [segmentDotLoop]

example (xo : R) (m : Nat)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < m) :
    ∀ (k : USize) (s : { y : Rs // ArrayType.size y = m }),
      scatterSegmentLoop sx vals xo stop hstop hv m hb k s.1 s.2 =
        if hk : k < stop then
          (fun s : { y : Rs // ArrayType.size y = m } =>
            scatterSegmentLoop sx vals xo stop hstop hv m hb (k + 1) s.1 s.2)
          (have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
           have hj : (toUSize (uget sx k hks)).toNat < ArrayType.size s.1 := by rw [s.2]; exact hb k hks
           ⟨ArrayType.uset s.1 (toUSize (uget sx k hks)) (ArrayType.uget s.1 _ hj +
              ArrayType.uget vals k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv) * xo) hj,
            by rw [ArrayType.size_uset]; exact s.2⟩)
        else s := by
  intro k s; rw [scatterSegmentLoop]

example (bs : Rs) (nL dst : USize) (nj nOut : Nat) (hbs : ArrayType.size bs = nj * nL.toNat)
    (hnj : nj * nL.toNat < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nj)
    (hdst : dst.toNat + nL.toNat ≤ nOut) (hm : nOut < USize.size) :
    ∀ (k : USize) (s : { y : Rs // ArrayType.size y = nOut }),
      rowAxpyLoop sx vals bs nL dst stop nj nOut hstop hv hbs hnj hb hdst hm k s.1 s.2 =
        if hk : k < stop then
          (fun s : { y : Rs // ArrayType.size y = nOut } =>
            rowAxpyLoop sx vals bs nL dst stop nj nOut hstop hv hbs hnj hb hdst hm (k + 1) s.1 s.2)
          (have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
           have hj := USize.toNat_mul_block (toUSize (uget sx k hks)) nL nj (hb k hks) hnj
           addScaledBlock (ArrayType.uget vals k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv)) bs
             (toUSize (uget sx k hks) * nL) dst nL nOut (by rw [hbs]; exact hj.2) (by rw [hbs]; exact hnj)
             hdst hm s.1 s.2)
        else s := by
  intro k s; rw [rowAxpyLoop]

example (bs : Rs) (nL src : USize) (ni nM : Nat) (hsrc : src.toNat + nL.toNat ≤ ArrayType.size bs)
    (hbs : ArrayType.size bs < USize.size) (hnM : ni * nL.toNat = nM) (hm : nM < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ni) :
    ∀ (k : USize) (s : { y : Rs // ArrayType.size y = nM }),
      scatterAxpyLoop sx vals bs nL src stop ni nM hstop hv hsrc hbs hnM hm hb k s.1 s.2 =
        if hk : k < stop then
          (fun s : { y : Rs // ArrayType.size y = nM } =>
            scatterAxpyLoop sx vals bs nL src stop ni nM hstop hv hsrc hbs hnM hm hb (k + 1) s.1 s.2)
          (have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
           have hj := USize.toNat_mul_block (toUSize (uget sx k hks)) nL ni (hb k hks) (hnM ▸ hm)
           addScaledBlock (ArrayType.uget vals k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv)) bs
             src (toUSize (uget sx k hks) * nL) nL nM hsrc hbs (hnM ▸ hj.2) hm s.1 s.2)
        else s := by
  intro k s; rw [scatterAxpyLoop]

example {Ks : Type} [ArrayType Ks R] {nnz nInner nOuter : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j o : USize) → k.toNat < nnz → j.toNat < nInner → o.toNat < nOuter → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N })
    (o : USize) (ho : o.toNat < nOuter) :
    ∀ (k : USize) (s : { y : Ks // ArrayType.size y = N }),
      blockSegmentLoop sx hx hb N step o ho stop hstop k s.1 s.2 =
        if hk : k < stop then
          (fun s : { y : Ks // ArrayType.size y = N } =>
            blockSegmentLoop sx hx hb N step o ho stop hstop (k + 1) s.1 s.2)
          (have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
           step k (toUSize (uget sx k hks)) o (hx ▸ hks) (hb k hks) ho s.1 s.2)
        else s := by
  intro k s; rw [blockSegmentLoop]

example {Ks X : Type} [ArrayType Ks R] {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N }) (xo : X) :
    ∀ (k : USize) (s : { y : Ks // ArrayType.size y = N }),
      blockScatterSegmentLoop sx hx hb N step xo stop hstop k s.1 s.2 =
        if hk : k < stop then
          (fun s : { y : Ks // ArrayType.size y = N } =>
            blockScatterSegmentLoop sx hx hb N step xo stop hstop (k + 1) s.1 s.2)
          (have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
           step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks) xo s.1 s.2)
        else s := by
  intro k s; rw [blockScatterSegmentLoop]

example {σ X : Type} {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) (x : X) :
    ∀ (k : USize) (s : σ), segmentWalkSegment sx hx hb step x stop hstop k s =
      if hk : k < stop then
        segmentWalkSegment sx hx hb step x stop hstop (k + 1)
          (have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
           step k (toUSize (uget sx k hks)) (hx ▸ hks) (hb k hks) x s)
      else s := by
  intro k s; rw [segmentWalkSegment]

end Range

/-! ### The loops over the segments: `segmentLoop_eq_foldl` -/

section Segments

variable {nOuter : Nat} (sp : Store ι) (hp : size sp = nOuter + 1) (sx : Store κ) (vals : Rs)
  (no nx : USize) (hno : no.toNat = nOuter) (hnx : nx.toNat ≤ size sx)
  (hnv : nx.toNat ≤ ArrayType.size vals)

/-- The bound `no < size sp` that the kernels take, from the number of segments. -/
theorem no_lt_size {nOuter : Nat} (sp : Store ι) (hp : size sp = nOuter + 1) (no : USize)
    (hno : no.toNat = nOuter) : no.toNat < size sp := by
  rw [hno, hp]; exact Nat.lt_succ_self _

example (xs : Rs)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ArrayType.size xs) :
    ∀ (o cur : USize) (s : { y : Rs // ArrayType.size y = no.toNat }),
      segmentProductLoop sp sx vals xs no nx (no_lt_size sp hp no hno) hnx hnv hb o cur s.1 s.2 =
        if ho : o < no then
          (fun (cur : USize) (s : { y : Rs // ArrayType.size y = no.toNat }) =>
            segmentProductLoop sp sx vals xs no nx (no_lt_size sp hp no hno) hnx hnv hb (o + 1) cur s.1 s.2)
          (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
            (⟨ArrayType.uset s.1 o (segmentDotLoop sx vals xs stop (Nat.le_trans hstop hnx)
                (Nat.le_trans hstop hnv) hb cur 0) (by rw [s.2]; exact USize.lt_iff_toNat_lt.mp ho),
              by rw [ArrayType.size_uset]; exact s.2⟩ : { y : Rs // ArrayType.size y = no.toNat }))
            (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [segmentProductLoop]; rfl

example (xs : Rs) (hxs : no.toNat ≤ ArrayType.size xs) (m : Nat)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < m) :
    ∀ (o cur : USize) (s : { y : Rs // ArrayType.size y = m }),
      scatterProductLoop sp sx vals xs no nx (no_lt_size sp hp no hno) hnx hnv hxs m hb o cur s.1 s.2 =
        if ho : o < no then
          (fun (cur : USize) (s : { y : Rs // ArrayType.size y = m }) =>
            scatterProductLoop sp sx vals xs no nx (no_lt_size sp hp no hno) hnx hnv hxs m hb (o + 1) cur s.1
              s.2)
          (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
            scatterSegmentLoop sx vals (ArrayType.uget xs o
                (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp ho) hxs)) stop
              (Nat.le_trans hstop hnx) (Nat.le_trans hstop hnv) m hb cur s.1 s.2)
            (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [scatterProductLoop]; rfl

example (bs : Rs) (nL : USize) (nj nO : Nat) (hbs : ArrayType.size bs = nj * nL.toNat)
    (hnj : nj * nL.toNat < USize.size) (hnO : no.toNat * nL.toNat = nO) (hm : nO < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nj) :
    ∀ (o cur : USize) (s : { y : Rs // ArrayType.size y = nO }),
      rowMatrixLoop sp sx vals bs no nx nL nj nO (no_lt_size sp hp no hno) hnx hnv hbs hnj hnO hm hb o cur
        s.1 s.2 =
        if ho : o < no then
          (fun (cur : USize) (s : { y : Rs // ArrayType.size y = nO }) =>
            rowMatrixLoop sp sx vals bs no nx nL nj nO (no_lt_size sp hp no hno) hnx hnv hbs hnj hnO hm hb
              (o + 1) cur s.1 s.2)
          (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
            rowAxpyLoop sx vals bs nL (o * nL) stop nj nO (Nat.le_trans hstop hnx)
              (Nat.le_trans hstop hnv) hbs hnj hb
              (hnO ▸ (USize.toNat_mul_block o nL no.toNat (USize.lt_iff_toNat_lt.mp ho) (hnO ▸ hm)).2) hm cur
              s.1 s.2)
            (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [rowMatrixLoop]; rfl

example (bs : Rs) (nL : USize) (ni nM : Nat) (hbs : ArrayType.size bs = no.toNat * nL.toNat)
    (hnoL : no.toNat * nL.toNat < USize.size) (hnM : ni * nL.toNat = nM) (hm : nM < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < ni) :
    ∀ (o cur : USize) (s : { y : Rs // ArrayType.size y = nM }),
      scatterMatrixLoop sp sx vals bs no nx nL ni nM (no_lt_size sp hp no hno) hnx hnv hbs hnoL hnM hm hb o
        cur s.1 s.2 =
        if ho : o < no then
          (fun (cur : USize) (s : { y : Rs // ArrayType.size y = nM }) =>
            scatterMatrixLoop sp sx vals bs no nx nL ni nM (no_lt_size sp hp no hno) hnx hnv hbs hnoL hnM hm
              hb (o + 1) cur s.1 s.2)
          (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
            scatterAxpyLoop sx vals bs nL (o * nL) stop ni nM (Nat.le_trans hstop hnx)
              (Nat.le_trans hstop hnv)
              (by rw [hbs]; exact (USize.toNat_mul_block o nL no.toNat (USize.lt_iff_toNat_lt.mp ho) hnoL).2)
              (by rw [hbs]; exact hnoL) hnM hm hb cur s.1 s.2)
            (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [scatterMatrixLoop]; rfl

example {Ks : Type} [ArrayType Ks R] {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j o : USize) → k.toNat < nnz → j.toNat < nInner → o.toNat < nOuter → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N }) :
    ∀ (o cur : USize) (s : { y : Ks // ArrayType.size y = N }),
      blockProductLoop sp sx hx hb N step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx o cur
        s.1 s.2 =
        if ho : o < no then
          (fun (cur : USize) (s : { y : Ks // ArrayType.size y = N }) =>
            blockProductLoop sp sx hx hb N step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx
              (o + 1) cur s.1 s.2)
          (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
            blockSegmentLoop sx hx hb N step o (by have := USize.lt_iff_toNat_lt.mp ho; omega) stop
              (Nat.le_trans hstop hnx) cur s.1 s.2)
            (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [blockProductLoop]; rfl

example {Ks X : Type} [ArrayType Ks R] {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N }) :
    ∀ (o cur : USize) (s : { y : Ks // ArrayType.size y = N }),
      blockScatterLoop sp sx hx hb N load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx o
        cur s.1 s.2 =
        if ho : o < no then
          (fun (cur : USize) (s : { y : Ks // ArrayType.size y = N }) =>
            blockScatterLoop sp sx hx hb N load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno)
              hnx (o + 1) cur s.1 s.2)
          (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
          ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
            blockScatterSegmentLoop sx hx hb N step (load o (by have := USize.lt_iff_toNat_lt.mp ho; omega)) stop
              (Nat.le_trans hstop hnx) cur s.1 s.2)
            (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [blockScatterLoop]; rfl

example {σ X : Type} {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (load : (o : USize) → o.toNat < nOuter → X)
    (step : (k j : USize) → k.toNat < nnz → j.toNat < nInner → X → σ → σ) :
    ∀ (o cur : USize) (s : σ),
      segmentWalk sp sx hx hb load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx o cur s =
        if ho : o < no then
          segmentWalk sp sx hx hb load step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx (o + 1)
            (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho)))
            ((fun (stop : USize) (hstop : stop.toNat ≤ nx.toNat) =>
              segmentWalkSegment sx hx hb step (load o (by have := USize.lt_iff_toNat_lt.mp ho; omega)) stop
                (Nat.le_trans hstop hnx) cur s)
              (min (toUSize (uget sp (o + 1) (succ_lt_size_pointers hno hp ho))) nx) (toNat_min_le _ _))
        else s := by
  intro o cur s; rw [segmentWalk]; rfl

/-- The lemmas applied: the block row kernel from `pointers[0]` is the fold over the segments of the
inner loop at `p.start o` and `p.stop o`, and the inner loop is a fold over its stored positions. -/
example {Ks : Type} [ArrayType Ks R] {nInner nnz : Nat} (p : CompressedPattern nOuter nInner)
    (hlp : Quot.mk _ (wrap sp hp) = p.pointers) (hnxe : nx.toNat = p.nnz) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j o : USize) → k.toNat < nnz → j.toNat < nInner → o.toNat < nOuter → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N })
    (h0 : (0 : USize).toNat < size sp) (s : { y : Ks // ArrayType.size y = N }) :
    blockProductLoop sp sx hx hb N step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx 0
        (toUSize (uget sp 0 h0)) s.1 s.2 =
      Fin.foldl nOuter (fun s o => blockSegmentLoop sx hx hb N step o.1.toUSize
        (by have := USize.lt_iff_toNat_lt.mp (toUSize_lt_of_lt hno o.2); omega) (p.stop o).toUSize
        (Nat.le_trans (toNat_toUSize_stop_le p hnxe o) hnx) (p.start o).toUSize s.1 s.2) s :=
  segmentLoop_eq_foldl p hlp hno hnxe
    (fun o cur (s : { y : Ks // ArrayType.size y = N }) =>
      blockProductLoop sp sx hx hb N step no nx (no_lt_size sp hp no hno) (Nat.le_of_eq hno) hnx o cur
        s.1 s.2)
    (fun o ho cur stop hstop s => blockSegmentLoop sx hx hb N step o (by have := USize.lt_iff_toNat_lt.mp ho; omega)
      stop (Nat.le_trans hstop hnx) cur s.1 s.2)
    (fun o cur s => by rw [blockProductLoop]; rfl) h0 s

example {Ks : Type} [ArrayType Ks R] {nnz nInner : Nat} (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner) (N : Nat)
    (step : (k j o : USize) → k.toNat < nnz → j.toNat < nInner → o.toNat < nOuter → (out : Ks) →
      ArrayType.size out = N → { y : Ks // ArrayType.size y = N })
    (o : USize) (ho : o.toNat < nOuter) (stop : USize) (hstop : stop.toNat ≤ size sx) (start : USize)
    (s : { y : Ks // ArrayType.size y = N }) :
    blockSegmentLoop sx hx hb N step o ho stop hstop start s.1 s.2 =
      Fin.foldl (stop.toNat - start.toNat) (fun s t =>
        have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp (toUSize_add_lt start stop rfl t.2)) hstop
        step (start.toNat + t.1).toUSize (toUSize (uget sx (start.toNat + t.1).toUSize hks)) o
          (hx ▸ hks) (hb _ hks) ho s.1 s.2) s :=
  rangeLoop_eq_foldl stop
    (fun k (s : { y : Ks // ArrayType.size y = N }) => blockSegmentLoop sx hx hb N step o ho stop hstop k
      s.1 s.2)
    (fun k hk s =>
      have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
      step k (toUSize (uget sx k hks)) o (hx ▸ hks) (hb k hks) ho s.1 s.2)
    (fun k s => by rw [blockSegmentLoop]) start rfl s

end Segments

end NumLean.Tests.CompressedSegmentLoop
