module

public import NumLean.Sparse.Internal.SparseMatrixProduct.MatrixKernels
public import NumLean.Sparse.Internal.SparseMatrixProduct.KernelsSpec

/-!
# What the kernels of the products with a dense matrix compute

`get_addScaledBlock` is the component law of the block operation of the products with a dense matrix:
component `dst + c` (`c < w`) of the result is `out[dst + c] + a * vals[src + c]`, and every other
component is unchanged. It is an instance of `SparseVector.Internal.get_blockLoop`, as `get_axpyBlock`
is, with the sum the other way round.

On the stores of the pointers and of the indices of a layout `L` (linked by `hlp` and `hlx`), the entry
`(o, l)` of a result of `rowMatrixKernel`, at the flat position `o * nL + l`, is
`L.foldSegment o 0 fun acc j v => acc + v * B[j * nL + l]` (`getElem_rowMatrixKernel`). The statement is
exact for every `R` with `Zero`, `Add` and `Mul` and no laws. The proof uses the shared lemmas of
`Internal/Compressed/SegmentLoop.lean`:

* `rowMatrixLoop` from `pointers[0]` is the `Fin.foldl` over the segments of its body
  (`segmentLoop_eq_foldl`). The body of the segment `k` changes only the block `k * nL` of the output,
  so the entry `o * nL + l` is changed by the segment `o` alone (`obs_foldl_eq_foldl`, then
  `SparseVector.Internal.foldl_update_of_eq`; `SparseVector.Internal.mem_block_iff` places the entry in
  its block);
* in the segment, `rowAxpyLoop` is the `Fin.foldl` of its steps over the stored positions
  (`rangeLoop_eq_foldl`), and every step adds `v * B[j * nL + l]` to the entry by `get_addScaledBlock`,
  with `v` the stored value and `j` the stored index, read through `toNat_uget_eq_entry hlx`
  (`get_rowAxpyLoop`).

The `USize` block offsets are exact by `USize.toNat_mul_block` and the size test of the kernel
(`fit_of_rowMatrixKernel_eq_some`).

On the same stores, the entry `(n, l)` of a result of `scatterMatrixKernel`, at the flat position
`n * nL + l`, is `L.foldInner n 0 fun acc o v => acc + v * B[o * nL + l]` (`getElem_scatterMatrixKernel`):
the entry receives its additions in increasing stored position, from `0`, the stored value on the left.
The entry is observed through `ArrayType.get`:

* `scatterMatrixLoop` from `pointers[0]` is the `Fin.foldl` over the segments of its body
  (`segmentLoop_eq_foldl`), and every body changes the entry by its fold (`obs_foldl_eq_foldl` with one
  slot), which gives `foldInner`;
* in the segment `o`, `scatterAxpyLoop` is the `Fin.foldl` of its steps (`rangeLoop_eq_foldl`); the step at
  a stored position adds `v * B[o * nL + l]` to the row of its stored index by `get_addScaledBlock`, and
  to no other row, the rows being disjoint (`SparseVector.Internal.mem_block_iff`), so the entry changes
  only where the stored index is `n` (`obs_foldl_eq_foldl`, in `get_scatterAxpyLoop`). No distinctness
  of the stored indices is used.
-/

@[expose] public section

namespace NumLean

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Add R] [Mul R]
  {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {nOuter nInner : Nat}

omit [HasDefaultFlatRepr R Rs] in
/-- **The component law of `addScaledBlock`.** Component `dst + c` (`c < w`) of the result is
`out[dst + c] + a * vals[src + c]`; every other component is that of `out`. -/
theorem get_addScaledBlock (a : R) (vals : Rs) (src dst w : USize) (m : Nat)
    (hsrc : src.toNat + w.toNat ≤ ArrayType.size vals) (hv : ArrayType.size vals < USize.size)
    (hdst : dst.toNat + w.toNat ≤ m) (hm : m < USize.size) (out : Rs)
    (hout : ArrayType.size out = m) (i : Nat) (hi : i < m) :
    ArrayType.get (addScaledBlock a vals src dst w m hsrc hv hdst hm out hout).1 i
        (by rw [(addScaledBlock a vals src dst w m hsrc hv hdst hm out hout).2]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + w.toNat then
        ArrayType.get out i (by omega) +
          a * ArrayType.get vals (src.toNat + (i - dst.toNat)) (by omega)
      else ArrayType.get out i (by omega) :=
  SparseVector.Internal.get_blockLoop (fun v o => o + a * v) vals src dst w m hsrc hv hdst hm
    (fun j s => addScaledBlock.loop a vals src dst w m hsrc hv hdst hm j s.1 s.2)
    (fun j s => by rw [addScaledBlock.loop]) out hout i hi

/-- The inner loop of the row kernel with a dense matrix over the segment `o` of `L`, from `p.start o`
to `p.stop o`, on the store `sx` of the indices (linked by `hlx`), the rows of `bs` (`nL` entries each)
and the block at `dst` of the output `out`: component `dst + c` (`c < nL`) of the result is the fold
over the segment that adds `v * bs[j * nL + c]` from `out[dst + c]`, and every other component is that
of `out`. The proofs of the bounds are any proofs; `hnnz` and `hnI` are the fit of the kernel. -/
theorem get_rowAxpyLoop (L : CompressedLayout R nOuter nInner) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hnnz : L.pattern.nnz < USize.size) (hnI : nInner < USize.size) (bs : Rs) (nL dst : USize)
    (nOut : Nat) (o : Fin nOuter) (hstop : (L.pattern.stop o).toUSize.toNat ≤ size sx)
    (hv : (L.pattern.stop o).toUSize.toNat ≤ ArrayType.size L.values.data)
    (hbs : ArrayType.size bs = nInner * nL.toNat) (hnj : nInner * nL.toNat < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (hdst : dst.toNat + nL.toNat ≤ nOut) (hm : nOut < USize.size) (out : Rs)
    (hout : ArrayType.size out = nOut) (i : Nat) (hi : i < nOut) :
    ArrayType.get (rowAxpyLoop sx L.values.data bs nL dst (L.pattern.stop o).toUSize nInner nOut hstop
        hv hbs hnj hb hdst hm (L.pattern.start o).toUSize out hout).1 i
        (by rw [Subtype.property (p := fun y : Rs => ArrayType.size y = nOut)]; exact hi) =
      if h : dst.toNat ≤ i ∧ i < dst.toNat + nL.toNat then
        L.foldSegment o (ArrayType.get out i (by omega)) fun acc j v =>
          acc + v * ArrayType.get bs (j.1 * nL.toNat + (i - dst.toNat))
            (by rw [hbs]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 (by omega))
      else ArrayType.get out i (by omega) := by
  have hstart : (L.pattern.start o).toUSize.toNat = L.pattern.start o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.start_le_nnz o) hnnz)
  have hstop' : (L.pattern.stop o).toUSize.toNat = L.pattern.stop o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.stop_le_nnz o) hnnz)
  have hn : (L.pattern.stop o).toUSize.toNat - (L.pattern.start o).toUSize.toNat =
      L.pattern.segmentLength o := by
    rw [hstart, hstop']; rfl
  -- the loop, its state, its step and the observation of the component `i`
  let σ := { z : Rs // ArrayType.size z = nOut }
  let loop : USize → σ → σ := fun k s =>
    rowAxpyLoop sx L.values.data bs nL dst (L.pattern.stop o).toUSize nInner nOut hstop hv hbs hnj hb
      hdst hm k s.1 s.2
  let step : (k : USize) → k < (L.pattern.stop o).toUSize → σ → σ := fun k hk s =>
    have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    have hj := USize.toNat_mul_block (toUSize (uget sx k hks)) nL nInner (hb k hks) hnj
    addScaledBlock (ArrayType.uget L.values.data k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv)) bs
      (toUSize (uget sx k hks) * nL) dst nL nOut (by rw [hbs]; exact hj.2) (by rw [hbs]; exact hnj)
      hdst hm s.1 s.2
  let obs : σ → R := fun s => ArrayType.get s.1 i (by rw [s.2]; exact hi)
  change obs (loop (L.pattern.start o).toUSize ⟨out, hout⟩) = _
  rw [rangeLoop_eq_foldl (L.pattern.stop o).toUSize loop step
    (fun k s => by simp only [loop, step]; rw [rowAxpyLoop]) _ hn ⟨out, hout⟩]
  split
  · rename_i h
    -- every step adds the product of its stored value with the entry of `bs` in the row of its index
    let gs : Fin (L.pattern.segmentLength o) → R → R := fun t acc =>
      acc + L.values[L.segmentPosition o t] *
        ArrayType.get bs ((L.innerIndex (L.segmentPosition o t)).1 * nL.toNat + (i - dst.toNat))
          (by rw [hbs]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right (L.innerIndex _).2 (by omega))
    have hstep : ∀ (t : Fin (L.pattern.segmentLength o)) (s : σ),
        obs (step ((L.pattern.start o).toUSize.toNat + t.1).toUSize
          (toUSize_add_lt (L.pattern.start o).toUSize (L.pattern.stop o).toUSize hn t.2) s) =
          if (fun _ => ()) t = () then gs t (obs s) else obs s := by
      intro t s
      have hK : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat = L.pattern.start o + t.1 := by
        have := L.pattern.start_add_segmentLength_le o
        rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
      have hpos : (L.segmentPosition o t).1 = L.pattern.start o + t.1 := rfl
      have hks : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat < size sx := by
        rw [hK, hx]; exact (L.segmentPosition o t).2
      have he := toNat_uget_eq_entry hlx _ hks
      have hj : (toUSize (uget sx ((L.pattern.start o).toUSize.toNat + t.1).toUSize hks)).toNat =
          (L.innerIndex (L.segmentPosition o t)).1 := by
        rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_trans (L.pattern.bounded _) hnI), he]
        show entry L.pattern.indices _ = entry L.pattern.indices (L.segmentPosition o t)
        exact congrArg _ (Fin.ext (hK.trans hpos.symm))
      have hjb := (USize.toNat_mul_block _ nL nInner (hb _ hks) hnj).1
      rw [ite_eq_left rfl]
      simp only [obs, step, gs]
      rw [get_addScaledBlock (hi := hi), dite_eq_left h, ArrayType.uget_eq]
      congr 2
      · rw [Tensor.getElem_eq_get_data L.values _
          (by rw [L.values.size_data, Nat.mul_one]; exact (L.segmentPosition o t).2)]
        exact ArrayType.get_congr _ (hK.trans hpos.symm) _ _
      · exact ArrayType.get_congr _ (by rw [hjb, hj]) _ _
    rw [obs_foldl_eq_foldl _ obs (fun _ => ()) gs () hstep ⟨out, hout⟩]
    simp only [↓reduceIte]
    rfl
  · rename_i h
    have hstep : ∀ (t : Fin (L.pattern.segmentLength o)) (s : σ),
        obs (step ((L.pattern.start o).toUSize.toNat + t.1).toUSize
          (toUSize_add_lt (L.pattern.start o).toUSize (L.pattern.stop o).toUSize hn t.2) s) =
          if (fun _ => false) t = true then (fun _ (acc : R) => acc) t (obs s) else obs s := by
      intro t s
      rw [ite_eq_right Bool.false_ne_true]
      simp only [obs, step]
      rw [get_addScaledBlock (hi := hi), dite_eq_right h]
    rw [obs_foldl_eq_foldl _ obs (fun _ => false) (fun _ acc => acc) true hstep ⟨out, hout⟩,
      SparseVector.Internal.foldl_update_of_forall_ne _ _ _ _ (fun _ => Bool.false_ne_true)]

/-- The inner loop of the scatter kernel with a dense matrix over the segment `o` of `L`, from
`p.start o` to `p.stop o`, on the store `sx` of the indices (linked by `hlx`), the block at `src` of `bs`
(`nL` entries) and the output `out` (`nInner` rows of `nL` entries): component `n * nL + c` (`c < nL`) of
the result is the fold over the segment that adds `v * bs[src + c]` where the stored index is `n`, from
`out[n * nL + c]`. Every step adds its block to the row of its index, and the rows are disjoint
(`SparseVector.Internal.mem_block_iff`). The proofs of the bounds are any proofs; `hnnz` and `hnI` are the
fit of the kernel. -/
theorem get_scatterAxpyLoop (L : CompressedLayout R nOuter nInner) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hnnz : L.pattern.nnz < USize.size) (hnI : nInner < USize.size) (bs : Rs) (nL src : USize)
    (nM : Nat) (o : Fin nOuter) (hstop : (L.pattern.stop o).toUSize.toNat ≤ size sx)
    (hv : (L.pattern.stop o).toUSize.toNat ≤ ArrayType.size L.values.data)
    (hsrc : src.toNat + nL.toNat ≤ ArrayType.size bs) (hbs : ArrayType.size bs < USize.size)
    (hnM : nInner * nL.toNat = nM) (hm : nM < USize.size)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (out : Rs) (hout : ArrayType.size out = nM) (n : Fin nInner) (c : Nat) (hc : c < nL.toNat) :
    ArrayType.get (scatterAxpyLoop sx L.values.data bs nL src (L.pattern.stop o).toUSize nInner nM hstop
        hv hsrc hbs hnM hm hb (L.pattern.start o).toUSize out hout).1 (n.1 * nL.toNat + c)
        (by
          rw [Subtype.property (p := fun y : Rs => ArrayType.size y = nM), ← hnM]
          exact Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 hc) =
      L.foldSegment o
        (ArrayType.get out (n.1 * nL.toNat + c)
          (by rw [hout, ← hnM]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 hc))
        fun acc n' v => if n' = n then acc + v * ArrayType.get bs (src.toNat + c) (by omega) else acc := by
  have hi : n.1 * nL.toNat + c < nM := by rw [← hnM]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 hc
  have hstart : (L.pattern.start o).toUSize.toNat = L.pattern.start o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.start_le_nnz o) hnnz)
  have hstop' : (L.pattern.stop o).toUSize.toNat = L.pattern.stop o :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.stop_le_nnz o) hnnz)
  have hn : (L.pattern.stop o).toUSize.toNat - (L.pattern.start o).toUSize.toNat =
      L.pattern.segmentLength o := by
    rw [hstart, hstop']; rfl
  -- the loop, its state, its step and the observation of the component `n * nL + c`
  let σ := { z : Rs // ArrayType.size z = nM }
  let loop : USize → σ → σ := fun k s =>
    scatterAxpyLoop sx L.values.data bs nL src (L.pattern.stop o).toUSize nInner nM hstop hv hsrc hbs
      hnM hm hb k s.1 s.2
  let step : (k : USize) → k < (L.pattern.stop o).toUSize → σ → σ := fun k hk s =>
    have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hstop
    have hj := USize.toNat_mul_block (toUSize (uget sx k hks)) nL nInner (hb k hks) (hnM ▸ hm)
    addScaledBlock (ArrayType.uget L.values.data k (Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hk) hv)) bs
      src (toUSize (uget sx k hks) * nL) nL nM hsrc hbs (hnM ▸ hj.2) hm s.1 s.2
  let obs : σ → R := fun s => ArrayType.get s.1 (n.1 * nL.toNat + c) (by rw [s.2]; exact hi)
  let g : Fin (L.pattern.segmentLength o) → R → R := fun t acc =>
    acc + L.values[L.segmentPosition o t] * ArrayType.get bs (src.toNat + c) (by omega)
  -- the step at the stored position `t` adds to the row of its index, and to no other row
  have hstep : ∀ (t : Fin (L.pattern.segmentLength o)) (s : σ),
      obs (step ((L.pattern.start o).toUSize.toNat + t.1).toUSize
        (toUSize_add_lt (L.pattern.start o).toUSize (L.pattern.stop o).toUSize hn t.2) s) =
        if L.innerIndex (L.segmentPosition o t) = n then g t (obs s) else obs s := by
    intro t s
    have hK : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat = L.pattern.start o + t.1 := by
      have := L.pattern.start_add_segmentLength_le o
      rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
    have hpos : (L.segmentPosition o t).1 = L.pattern.start o + t.1 := rfl
    have hks : ((L.pattern.start o).toUSize.toNat + t.1).toUSize.toNat < size sx := by
      rw [hK, hx]; exact (L.segmentPosition o t).2
    have he := toNat_uget_eq_entry hlx _ hks
    have hj : (toUSize (uget sx ((L.pattern.start o).toUSize.toNat + t.1).toUSize hks)).toNat =
        (L.innerIndex (L.segmentPosition o t)).1 := by
      rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_trans (L.pattern.bounded _) hnI), he]
      show entry L.pattern.indices _ = entry L.pattern.indices (L.segmentPosition o t)
      exact congrArg _ (Fin.ext (hK.trans hpos.symm))
    have hjb := (USize.toNat_mul_block _ nL nInner (hb _ hks) (hnM ▸ hm)).1
    rw [hj] at hjb
    simp only [obs, step, g]
    rw [get_addScaledBlock (hi := hi)]
    by_cases h : L.innerIndex (L.segmentPosition o t) = n
    · rw [dite_eq_left (by rw [hjb, h]; omega), ite_eq_left h, ArrayType.uget_eq]
      congr 2
      · rw [Tensor.getElem_eq_get_data L.values _
          (by rw [L.values.size_data, Nat.mul_one]; exact (L.segmentPosition o t).2)]
        exact ArrayType.get_congr _ (hK.trans hpos.symm) _ _
      · exact ArrayType.get_congr _ (by rw [hjb, h]; omega) _ _
    · rw [dite_eq_right (fun hm' => h (Fin.ext
        ((SparseVector.Internal.mem_block_iff nL.toNat n.1 _ c hc).1 (by rw [hjb] at hm'; exact hm')))),
        ite_eq_right h]
  change obs (loop (L.pattern.start o).toUSize ⟨out, hout⟩) = _
  rw [rangeLoop_eq_foldl (L.pattern.stop o).toUSize loop step
      (fun k s => by simp only [loop, step]; rw [scatterAxpyLoop]) _ hn ⟨out, hout⟩,
    obs_foldl_eq_foldl _ obs (fun t => L.innerIndex (L.segmentPosition o t)) g n hstep ⟨out, hout⟩]
  rfl

variable [Zero R]

/-- A result of `rowMatrixKernel` has passed the size test: the pointers, the stored entries, the width
`nL` and the numbers of entries of `B` and of the output fit a `USize`. -/
theorem fit_of_rowMatrixKernel_eq_some {nL nnz : Nat} (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (B : Tensor R (Fin (nInner * nL))) {y : Tensor R (Fin (nOuter * nL))}
    (hy : rowMatrixKernel sp hp sx hx hb vals B = some y) : MatrixProductFit nOuter nInner nL nnz := by
  unfold rowMatrixKernel at hy
  split at hy
  · assumption
  · cases hy

/-- **The row kernel with a dense matrix computes the fold.** On the stores `sp` of the pointers and
`sx` of the indices of `L` (linked by `hlp` and `hlx`), the entry `(o, l)` of a result of
`rowMatrixKernel` with the values of `L`, at the flat position `o * nL + l`, is
`L.foldSegment o 0 fun acc j v => acc + v * B[j * nL + l]`: the additions of the fold, in stored order
from `0`, the stored value on the left. `hb` is any proof. -/
theorem getElem_rowMatrixKernel {nL : Nat} (L : CompressedLayout R nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (B : Tensor R (Fin (nInner * nL))) {y : Tensor R (Fin (nOuter * nL))}
    (hy : rowMatrixKernel sp hp sx hx hb L.values B = some y) (o : Fin nOuter) (l : Fin nL) :
    y[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (nOuter * nL))] =
      L.foldSegment o 0 fun acc j v =>
        acc + v * B[(⟨j.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 l.2⟩ : Fin (nInner * nL))] := by
  have hfit := fit_of_rowMatrixKernel_eq_some sp hp sx hx hb L.values B hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hnL : nL.toUSize.toNat = nL := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
  unfold rowMatrixKernel at hy
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hy
  obtain rfl := Option.some.inj hy
  -- the loop over the segments, its state, its body and the observation of the entry `o * nL + l`
  have hnolt : nOuter.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : L.pattern.nnz.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hnv : L.pattern.nnz.toUSize.toNat ≤ ArrayType.size L.values.data := by
    rw [hnx, L.values.size_data, Nat.mul_one]
  have hbs : ArrayType.size B.data = nInner * nL.toUSize.toNat := by rw [B.size_data, Nat.mul_one, hnL]
  have hnj : nInner * nL.toUSize.toNat < USize.size := by rw [hnL]; exact hfit.2.2.2.2.2
  have hnO : nOuter.toUSize.toNat * nL.toUSize.toNat = nOuter * nL := by rw [hno, hnL]
  have hm : nOuter * nL < USize.size := hfit.2.2.2.2.1
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nOuter * nL }
  let loop : USize → USize → σ → σ := fun o cur s =>
    rowMatrixLoop sp sx L.values.data B.data nOuter.toUSize L.pattern.nnz.toUSize nL.toUSize nInner
      (nOuter * nL) hnolt hnxs hnv hbs hnj hnO hm hb' o cur s.1 s.2
  let body : (o : USize) → o < nOuter.toUSize → (cur stop : USize) →
      stop.toNat ≤ L.pattern.nnz.toUSize.toNat → σ → σ := fun o ho cur stop hstop s =>
    rowAxpyLoop sx L.values.data B.data nL.toUSize (o * nL.toUSize) stop nInner (nOuter * nL)
      (Nat.le_trans hstop hnxs) (Nat.le_trans hstop hnv) hbs hnj hb'
      (hnO ▸ (USize.toNat_mul_block o nL.toUSize nOuter.toUSize.toNat (USize.lt_iff_toNat_lt.mp ho)
        (hnO ▸ hm)).2) hm cur s.1 s.2
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  let s0 : σ := ⟨ArrayType.replicate (nOuter * nL) 0, ArrayType.size_replicate _ _⟩
  have hc : o.1 * nL + l.1 < nOuter * nL := Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2
  let obs : σ → R := fun s => ArrayType.get s.1 (o.1 * nL + l.1) (by rw [s.2]; exact hc)
  let g : Fin nOuter → R → R := fun k acc => L.foldSegment k acc fun acc j v =>
    acc + v * B[(⟨j.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 l.2⟩ : Fin (nInner * nL))]
  have hloop := segmentLoop_eq_foldl L.pattern hlp hno hnx loop body
    (fun o cur s => by simp only [loop, body]; rw [rowMatrixLoop]; rfl) h0 s0
  -- the segment `k` changes the entry `o * nL + l` only if `k = o`, by its fold
  have hstep : ∀ (k : Fin nOuter) (s : σ),
      obs (body k.1.toUSize (toUSize_lt_of_lt hno k.2) (L.pattern.start k).toUSize
        (L.pattern.stop k).toUSize (toNat_toUSize_stop_le L.pattern hnx k) s) =
        if id k = o then g k (obs s) else obs s := by
    intro k s
    have hkb : (k.1.toUSize * nL.toUSize).toNat = k.1 * nL := by
      rw [(USize.toNat_mul_block k.1.toUSize nL.toUSize nOuter.toUSize.toNat
        (by rw [USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega), hno]; exact k.2) (hnO ▸ hm)).1,
        USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega), hnL]
    simp only [obs, body]
    rw [get_rowAxpyLoop L sx hx hlx hfit.2.1 hfit.2.2.1 (hi := hc)]
    by_cases hko : k = o
    · subst hko
      rw [dite_eq_left (by rw [hkb, hnL]; omega), ite_eq_left (show id k = k from rfl)]
      simp only [g]
      congr 1
      funext acc j v
      rw [Tensor.getElem_eq_get_data B _ (by rw [B.size_data, Nat.mul_one]; exact
                                                      Nat.mul_add_lt_mul_of_lt_of_lt_right j.2 l.2)]
      exact congrArg _ (congrArg _ (ArrayType.get_congr _ (by rw [hkb, hnL]; dsimp only; omega) _ _))
    · rw [dite_eq_right (fun h => hko (Fin.ext ((SparseVector.Internal.mem_block_iff nL o.1 k.1 l.1 l.2).1
        (by rw [hkb, hnL] at h; exact h)))), ite_eq_right (show ¬ id k = o from hko)]
  rw [Tensor.getElem_eq_get_data _ _ (by
    show o.1 * nL + l.1 < ArrayType.size (loop 0 (toUSize (uget sp 0 h0)) s0).1
    rw [(loop 0 (toUSize (uget sp 0 h0)) s0).2]; exact hc)]
  change obs (loop 0 (toUSize (uget sp 0 h0)) s0) = _
  rw [hloop, obs_foldl_eq_foldl _ obs id g o hstep s0,
    SparseVector.Internal.foldl_update_of_eq id g o (obs s0) o Function.injective_id rfl]
  have h0c : obs s0 = 0 := ArrayType.get_replicate _ _ _ _
  rw [h0c]

/-- A result of `scatterMatrixKernel` has passed the size test: the pointers, the stored entries, the
width `nL` and the numbers of entries of `B` and of the output fit a `USize`. -/
theorem fit_of_scatterMatrixKernel_eq_some {nL nnz : Nat} (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (vals : Tensor R (Fin nnz)) (B : Tensor R (Fin (nOuter * nL))) {y : Tensor R (Fin (nInner * nL))}
    (hy : scatterMatrixKernel sp hp sx hx hb vals B = some y) : MatrixProductFit nOuter nInner nL nnz := by
  unfold scatterMatrixKernel at hy
  split at hy
  · assumption
  · cases hy

/-- **The scatter kernel with a dense matrix adds in the order of `foldInner`.** On the stores `sp` of
the pointers and `sx` of the indices of `L` (linked by `hlp` and `hlx`), the entry `(n, l)` of a result
of `scatterMatrixKernel` with the values of `L`, at the flat position `n * nL + l`, is
`L.foldInner n 0 fun acc o v => acc + v * B[o * nL + l]`: the additions to the entry happen in
increasing stored position, from `0`, the stored value on the left. `hb` is any proof. -/
theorem getElem_scatterMatrixKernel {nL : Nat} (L : CompressedLayout R nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (B : Tensor R (Fin (nOuter * nL))) {y : Tensor R (Fin (nInner * nL))}
    (hy : scatterMatrixKernel sp hp sx hx hb L.values B = some y) (n : Fin nInner) (l : Fin nL) :
    y[(⟨n.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2⟩ : Fin (nInner * nL))] =
      L.foldInner n 0 fun acc o v =>
        acc + v * B[(⟨o.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (nOuter * nL))] := by
  have hfit := fit_of_scatterMatrixKernel_eq_some sp hp sx hx hb L.values B hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hnL : nL.toUSize.toNat = nL := USize.toNat_toUSize_of_lt _ hfit.2.2.2.1
  unfold scatterMatrixKernel at hy
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hy
  obtain rfl := Option.some.inj hy
  -- the loop over the segments, its state, its body and the observation of the entry `n * nL + l`
  have hnolt : nOuter.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : L.pattern.nnz.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hnv : L.pattern.nnz.toUSize.toNat ≤ ArrayType.size L.values.data := by
    rw [hnx, L.values.size_data, Nat.mul_one]
  have hbs : ArrayType.size B.data = nOuter.toUSize.toNat * nL.toUSize.toNat := by
    rw [B.size_data, Nat.mul_one, hno, hnL]
  have hnoL : nOuter.toUSize.toNat * nL.toUSize.toNat < USize.size := by
    rw [hno, hnL]; exact hfit.2.2.2.2.1
  have hnM : nInner * nL.toUSize.toNat = nInner * nL := by rw [hnL]
  have hm : nInner * nL < USize.size := hfit.2.2.2.2.2
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Rs // ArrayType.size z = nInner * nL }
  let loop : USize → USize → σ → σ := fun o cur s =>
    scatterMatrixLoop sp sx L.values.data B.data nOuter.toUSize L.pattern.nnz.toUSize nL.toUSize nInner
      (nInner * nL) hnolt hnxs hnv hbs hnoL hnM hm hb' o cur s.1 s.2
  let body : (o : USize) → o < nOuter.toUSize → (cur stop : USize) →
      stop.toNat ≤ L.pattern.nnz.toUSize.toNat → σ → σ := fun o ho cur stop hstop s =>
    scatterAxpyLoop sx L.values.data B.data nL.toUSize (o * nL.toUSize) stop nInner (nInner * nL)
      (Nat.le_trans hstop hnxs) (Nat.le_trans hstop hnv)
      (by rw [hbs]; exact (USize.toNat_mul_block o nL.toUSize nOuter.toUSize.toNat
        (USize.lt_iff_toNat_lt.mp ho) hnoL).2)
      (by rw [hbs]; exact hnoL) hnM hm hb' cur s.1 s.2
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  let s0 : σ := ⟨ArrayType.replicate (nInner * nL) 0, ArrayType.size_replicate _ _⟩
  have hc : n.1 * nL + l.1 < nInner * nL := Nat.mul_add_lt_mul_of_lt_of_lt_right n.2 l.2
  let obs : σ → R := fun s => ArrayType.get s.1 (n.1 * nL + l.1) (by rw [s.2]; exact hc)
  let G : Fin nOuter → R → R := fun k acc => L.foldSegment k acc fun acc' n' v =>
    if n' = n then
      acc' + v * B[(⟨k.1 * nL + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 l.2⟩ : Fin (nOuter * nL))]
    else acc'
  have hloop := segmentLoop_eq_foldl L.pattern hlp hno hnx loop body
    (fun o cur s => by simp only [loop, body]; rw [scatterMatrixLoop]; rfl) h0 s0
  -- every segment changes the entry `n * nL + l` by its fold over the stored index `n`
  have hstep : ∀ (k : Fin nOuter) (s : σ),
      obs (body k.1.toUSize (toUSize_lt_of_lt hno k.2) (L.pattern.start k).toUSize
        (L.pattern.stop k).toUSize (toNat_toUSize_stop_le L.pattern hnx k) s) =
        if (fun _ => ()) k = () then G k (obs s) else obs s := by
    intro k s
    have hkb : (k.1.toUSize * nL.toUSize).toNat = k.1 * nL := by
      rw [(USize.toNat_mul_block k.1.toUSize nL.toUSize nOuter.toUSize.toNat
        (by rw [USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega), hno]; exact k.2) hnoL).1,
        USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega), hnL]
    have hcL : l.1 < nL.toUSize.toNat := by rw [hnL]; exact l.2
    have hi' : n.1 * nL.toUSize.toNat + l.1 < ArrayType.size (body k.1.toUSize (toUSize_lt_of_lt hno k.2)
        (L.pattern.start k).toUSize (L.pattern.stop k).toUSize (toNat_toUSize_stop_le L.pattern hnx k) s).1 := by
      rw [Subtype.property (p := fun y : Rs => ArrayType.size y = nInner * nL), hnL]; exact hc
    rw [ite_eq_left rfl]
    simp only [obs]
    rw [ArrayType.get_congr _ (show n.1 * nL + l.1 = n.1 * nL.toUSize.toNat + l.1 by rw [hnL]) _ hi']
    simp only [body]
    rw [get_scatterAxpyLoop L sx hx hlx hfit.2.1 hfit.2.2.1 (n := n) (c := l.1) (hc := hcL)]
    simp only [G]
    congr 1
    · exact ArrayType.get_congr _ (by rw [hnL]) _ _
    · funext acc n' v
      rw [Tensor.getElem_eq_get_data B _ (by rw [B.size_data, Nat.mul_one]; exact
                                                      Nat.mul_add_lt_mul_of_lt_of_lt_right k.2 l.2)]
      exact congrArg (fun z => if n' = n then acc + v * z else acc)
        (ArrayType.get_congr _ (by rw [hkb]) _ _)
  rw [Tensor.getElem_eq_get_data _ _ (by
    show n.1 * nL + l.1 < ArrayType.size (loop 0 (toUSize (uget sp 0 h0)) s0).1
    rw [(loop 0 (toUSize (uget sp 0 h0)) s0).2]; exact hc)]
  change obs (loop 0 (toUSize (uget sp 0 h0)) s0) = _
  rw [hloop, obs_foldl_eq_foldl _ obs (fun _ => ()) G () hstep s0]
  have h0c : obs s0 = 0 := ArrayType.get_replicate _ _ _ _
  rw [h0c]
  unfold foldInner
  simp only [↓reduceIte]
  rfl

end CompressedLayout.Internal

end NumLean
