module

public import NumLean.SmallTensor.Convert
public import NumLean.Sparse.Internal.BlockMatrixProduct.StepSpec

/-!
# What the row kernel of the block product computes

On the stores of the pointers and of the indices of a layout `L` of small matrices (linked by `hlp` and
`hlx`), the block `o` of a result of `blockProductKernel` with the step `blockStep m n L.values.data x.data`
is `L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j]` (`getElem_blockProductKernel`). The fact is
exact for every scalar with `Zero`, `Add` and `Mul`: the kernel performs the same additions of small
tensors and `SmallTensor.matVecMul`, so no law of `R` or of the small-tensor arithmetic is used.

The output is observed block by block, as the tensor of small vectors on its store:

* `ureadFlat_eq_getElem`: the small tensor read at `i * numel` of the store of a tensor of small tensors
  is its entry `i` (`SmallTensor.getElem_ureadFlat` and `SmallTensor.get_getElem_eq_array_get`);
* `getElem_uwriteFlat_block`: writing a small vector at the block `o` replaces the entry `o` and leaves the
  others alone (`SmallTensor.get_uwriteFlat`, the blocks being disjoint by `ArrayType.mem_block_iff`);
  the scatter kernel (`ScatterKernelsSpec.lean`) shares it and `ureadFlat_eq_getElem`;
* `getElem_blockStep`: the step at the stored position `k`, the index `j` and the segment `o'` adds
  `L.values[k].matVecMul x[j]` to the block `o'` and leaves the other blocks alone;
* `getElem_blockSegmentLoop`: the loop over the stored positions of the segment `k` (`rangeLoop_eq_foldl`)
  changes the block `k` by its `foldSegment`, and no other block (`Fin.obs_foldl_eq_foldl`);
* `getElem_blockProductKernel`: the loop over the segments (`segmentLoop_eq_foldl`) from the zero output
  (`SmallTensor.getElem_zero`) changes the block `o` in the segment `o` only (`Fin.obs_foldl_eq_foldl`, then
  `Fin.foldl_update_of_eq`).
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks]

/-- The small tensor read at `i * numel s` of the store of a tensor `t` of small tensors is the entry `i`
of `t`. -/
theorem ureadFlat_eq_getElem {r : Rank} {s : Shape r} {N : Nat} (t : Tensor (SmallTensor R s) (Fin N))
    (i : USize) (hi : i.toNat < N)
    (h : (i * s.numel.toUSize).toNat + s.numel ≤ ArrayType.size t.data)
    (hs : ArrayType.size t.data < USize.size) :
    SmallTensor.ureadFlat t.data (i * s.numel.toUSize) h hs = t[(⟨i.toNat, hi⟩ : Fin N)] := by
  have hb := (USize.toNat_mul_toUSize_block i s.numel N hi (by rw [← t.size_data]; exact hs)).1
  refine SmallTensor.ext fun a => ?_
  rw [SmallTensor.getElem_ureadFlat]
  conv_rhs => rw [← SmallTensor.unflatten_flatIndex a]
  rw [SmallTensor.get_getElem_eq_array_get]
  exact ArrayType.get_congr _ (by rw [hb]; rfl) _ _

/-- Writing the small vector `r` at the block `o` of the store of a tensor of `N` small vectors replaces
its entry `o` by `r`, and leaves the other entries alone (`SmallTensor.get_uwriteFlat`, the blocks being disjoint by
`ArrayType.mem_block_iff`). -/
theorem getElem_uwriteFlat_block {w N : Nat} (out : Ks) (hout : ArrayType.size out = N * w) (o : USize)
    (ho : o.toNat < N) (r : SmallTensor R h(w)) (h : (o * w.toUSize).toNat + w ≤ ArrayType.size out)
    (hs : ArrayType.size out < USize.size) (q : Fin N) :
    (⟨SmallTensor.uwriteFlat out (o * w.toUSize) r h hs, by rw [SmallTensor.size_uwriteFlat, hout]; rfl⟩ :
        Tensor (SmallTensor R h(w)) (Fin N))[q] =
      if o.toNat = q.1 then r else (⟨out, hout⟩ : Tensor (SmallTensor R h(w)) (Fin N))[q] := by
  have hbe := (USize.toNat_mul_toUSize_block o w N ho (by rw [← hout]; exact hs)).1
  refine SmallTensor.ext fun a => ?_
  obtain ⟨c, rfl⟩ : ∃ c, a = SmallTensor.unflatten c := ⟨_, (SmallTensor.unflatten_flatIndex a).symm⟩
  have hc : c.1 < w := c.2
  have hq : q.1 * w + c.1 < ArrayType.size out := by rw [hout]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 hc
  rw [SmallTensor.get_getElem_eq_array_get,
    ArrayType.get_congr _ (show (toFin q).1 * h(w).numel + c.1 = q.1 * w + c.1 from rfl) _
      (by rw [SmallTensor.size_uwriteFlat]; exact hq),
    SmallTensor.get_uwriteFlat out _ r h hs _ hq]
  by_cases hqo : o.toNat = q.1
  · rw [dite_eq_left (by rw [hbe, hqo]; omega), ite_eq_left hqo]
    exact congrArg (fun z : Fin w => r[z])
      (Fin.ext (by simp only [hbe, hqo]; omega) :
        (⟨q.1 * w + c.1 - (o * w.toUSize).toNat, by rw [hbe, hqo]; omega⟩ : Fin w) = ⟨c.1, hc⟩)
  · rw [dite_eq_right (fun hb => hqo ((ArrayType.mem_block_iff w q.1 o.toNat c.1 hc).1
      (by rw [hbe] at hb; exact hb))), ite_eq_right hqo, SmallTensor.get_getElem_eq_array_get]
    rfl

variable [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {m n nOuter nInner : Nat}

/-- **The block step on the blocks of the output.** On the values of `L` and the blocks of `x`, the step
at the stored position `k`, the index `j` and the segment `o'` adds `L.values[k].matVecMul x[j]` to the
block `o'` of the output, read as a tensor of small vectors, and leaves the other blocks alone. -/
theorem getElem_blockStep (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) (hfit : BlockProductFit nOuter nInner L.pattern.nnz m n)
    (k j o' : USize) (hk : k.toNat < L.pattern.nnz) (hj : j.toNat < nInner) (ho : o'.toNat < nOuter)
    (out : Ks) (hout : ArrayType.size out = nOuter * m) (q : Fin nOuter) :
    (⟨(blockStep m n L.values.data x.data L.values.size_data x.size_data hfit k j o' hk hj ho out hout).1,
        (blockStep m n L.values.data x.data L.values.size_data x.size_data hfit k j o' hk hj ho out
          hout).2⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[q] =
      if o'.toNat = q.1 then
        (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[q] +
          L.values[(⟨k.toNat, hk⟩ : Fin L.pattern.nnz)].matVecMul x[(⟨j.toNat, hj⟩ : Fin nInner)]
      else (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[q] := by
  simp only [blockStep]
  rw [getElem_uwriteFlat_block out hout o' ho]
  by_cases hqo : o'.toNat = q.1
  · rw [ite_eq_left hqo, ite_eq_left hqo]
    have eacc := ureadFlat_eq_getElem (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter)) o' ho
    rw [show (⟨o'.toNat, ho⟩ : Fin nOuter) = q from Fin.ext hqo] at eacc
    have ev : ∀ h1 h2, (SmallTensor.ureadFlat L.values.data (k * (m * n).toUSize) h1 h2 : SmallTensor R h(m, n)) =
        L.values[(⟨k.toNat, hk⟩ : Fin L.pattern.nnz)] := fun h1 h2 => ureadFlat_eq_getElem L.values k hk h1 h2
    have ex : ∀ h1 h2, (SmallTensor.ureadFlat x.data (j * n.toUSize) h1 h2 : SmallTensor R h(n)) =
        x[(⟨j.toNat, hj⟩ : Fin nInner)] := fun h1 h2 => ureadFlat_eq_getElem x j hj h1 h2
    erw [eacc, ev, ex]
  · rw [ite_eq_right hqo, ite_eq_right hqo]

/-- **The block row loop over one segment.** The loop over the stored positions of the segment `k` of `L`,
from `p.start k` to `p.stop k`, on the store `sx` of the indices (linked by `hlx`), changes the block `k` of
the output by the fold of the segment that adds `v.matVecMul x[j]`, and no other block. -/
theorem getElem_blockSegmentLoop (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner) (sx : Store κ)
    (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) (hfit : BlockProductFit nOuter nInner L.pattern.nnz m n)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (k : Fin nOuter) (hk : k.1.toUSize.toNat < nOuter) (hstop : (L.pattern.stop k).toUSize.toNat ≤ size sx)
    (out : Ks) (hout : ArrayType.size out = nOuter * m) (q : Fin nOuter) :
    (⟨(blockSegmentLoop sx hx hb (nOuter * m)
        (blockStep m n L.values.data x.data L.values.size_data x.size_data hfit) k.1.toUSize hk
        (L.pattern.stop k).toUSize hstop (L.pattern.start k).toUSize out hout).1,
      by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nOuter * m)]; rfl⟩ :
        Tensor (SmallTensor R h(m)) (Fin nOuter))[q] =
      if k = q then
        L.foldSegment k (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[q]
          fun acc j v => acc + v.matVecMul x[j]
      else (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[q] := by
  have hnnz : L.pattern.nnz < USize.size := hfit.2.1
  have hstart : (L.pattern.start k).toUSize.toNat = L.pattern.start k :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.start_le_nnz k) hnnz)
  have hstop' : (L.pattern.stop k).toUSize.toNat = L.pattern.stop k :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.stop_le_nnz k) hnnz)
  have hn : (L.pattern.stop k).toUSize.toNat - (L.pattern.start k).toUSize.toNat =
      L.pattern.segmentLength k := by
    rw [hstart, hstop']; rfl
  have hkk : k.1.toUSize.toNat = k.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  -- the loop, its state, its step and the observation of the block `q`
  let σ := { z : Ks // ArrayType.size z = nOuter * m }
  let stp := blockStep m n L.values.data x.data L.values.size_data x.size_data hfit
  let loop : USize → σ → σ := fun kk s =>
    blockSegmentLoop sx hx hb (nOuter * m) stp k.1.toUSize hk (L.pattern.stop k).toUSize hstop kk s.1 s.2
  let step : (kk : USize) → kk < (L.pattern.stop k).toUSize → σ → σ := fun kk hkk s =>
    have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hkk) hstop
    stp kk (toUSize (uget sx kk hks)) k.1.toUSize (hx ▸ hks) (hb kk hks) hk s.1 s.2
  let obs : σ → SmallTensor R h(m) := fun s => (⟨s.1, s.2⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[q]
  let g : Fin (L.pattern.segmentLength k) → SmallTensor R h(m) → SmallTensor R h(m) := fun t acc =>
    acc + L.values[L.segmentPosition k t].matVecMul x[L.innerIndex (L.segmentPosition k t)]
  -- the step at the stored position `t` adds its product to the block `k`
  have hstep : ∀ (t : Fin (L.pattern.segmentLength k)) (s : σ),
      obs (step ((L.pattern.start k).toUSize.toNat + t.1).toUSize
        (toUSize_add_lt (L.pattern.start k).toUSize (L.pattern.stop k).toUSize hn t.2) s) =
        if (fun _ => k) t = q then g t (obs s) else obs s := by
    intro t s
    have hK : ((L.pattern.start k).toUSize.toNat + t.1).toUSize.toNat = L.pattern.start k + t.1 := by
      have := L.pattern.start_add_segmentLength_le k
      rw [hstart, USize.toNat_toUSize_of_lt _ (by omega)]
    have hpos : (L.segmentPosition k t).1 = L.pattern.start k + t.1 := rfl
    have hks : ((L.pattern.start k).toUSize.toNat + t.1).toUSize.toNat < size sx := by
      rw [hK, hx]; exact (L.segmentPosition k t).2
    have he := toNat_uget_eq_entry hlx _ hks
    have hj : (toUSize (uget sx ((L.pattern.start k).toUSize.toNat + t.1).toUSize hks)).toNat =
        (L.innerIndex (L.segmentPosition k t)).1 := by
      rw [toNat_toUSize _ (by rw [he]; exact Nat.lt_trans (L.pattern.bounded _) hfit.2.2.1), he]
      show entry L.pattern.indices _ = entry L.pattern.indices (L.segmentPosition k t)
      exact congrArg _ (Fin.ext (hK.trans hpos.symm))
    simp only [obs, step, stp]
    rw [getElem_blockStep]
    by_cases hkq : k = q
    · rw [ite_eq_left (by rw [hkk, hkq]), ite_eq_left hkq]
      simp only [g]
      rw [show (⟨((L.pattern.start k).toUSize.toNat + t.1).toUSize.toNat, hx ▸ hks⟩ : Fin L.pattern.nnz) =
          L.segmentPosition k t from Fin.ext (hK.trans hpos.symm),
        show (⟨(toUSize (uget sx ((L.pattern.start k).toUSize.toNat + t.1).toUSize hks)).toNat,
          hb _ hks⟩ : Fin nInner) = L.innerIndex (L.segmentPosition k t) from Fin.ext hj]
    · rw [ite_eq_right (fun e => hkq (Fin.ext (by rw [← hkk]; exact e))), ite_eq_right hkq]
  change obs (loop (L.pattern.start k).toUSize ⟨out, hout⟩) = _
  rw [rangeLoop_eq_foldl (L.pattern.stop k).toUSize loop step
      (fun kk s => by simp only [loop, step]; rw [blockSegmentLoop]) _ hn ⟨out, hout⟩,
    Fin.obs_foldl_eq_foldl _ obs (fun _ => k) g q hstep ⟨out, hout⟩]
  by_cases hkq : k = q
  · subst hkq
    rw [ite_eq_left rfl]
    simp only [↓reduceIte]
    rfl
  · rw [ite_eq_right hkq, Fin.foldl_update_of_forall_ne _ _ _ _ (fun _ => hkq)]

omit [HasDefaultFlatRepr R Ks] [Add R] [Mul R] in
/-- A result of `blockProductKernel` has passed the size test. -/
theorem fit_of_blockProductKernel_eq_some {nnz : Nat} (sp : Store ι) (hp : size sp = nOuter + 1)
    (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (step : BlockProductFit nOuter nInner nnz m n → (k j o : USize) → k.toNat < nnz → j.toNat < nInner →
      o.toNat < nOuter → (out : Ks) → ArrayType.size out = nOuter * m →
      { y : Ks // ArrayType.size y = nOuter * m })
    {y : { y : Ks // ArrayType.size y = nOuter * m }} (hy : blockProductKernel m n sp hp sx hx hb step = some y) :
    BlockProductFit nOuter nInner nnz m n := by
  unfold blockProductKernel at hy
  split at hy
  · assumption
  · cases hy

/-- **The block row kernel computes the fold.** On the stores `sp` of the pointers and `sx` of the indices
of `L` (linked by `hlp` and `hlx`), the block `o` of a result of `blockProductKernel` with the block step of
the values of `L` and of `x`, read as a tensor of small vectors, is
`L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j]`: the additions of the fold, in stored order from
`0`, the accumulator on the left, with the small product. `hb` is any proof. -/
theorem getElem_blockProductKernel (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (x : Tensor (SmallTensor R h(n)) (Fin nInner)) {y : { y : Ks // ArrayType.size y = nOuter * m }}
    (hy : blockProductKernel m n sp hp sx hx hb
      (blockStep m n L.values.data x.data L.values.size_data x.size_data) = some y) (o : Fin nOuter) :
    (⟨y.1, y.2⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[o] =
      L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j] := by
  have hfit := fit_of_blockProductKernel_eq_some sp hp sx hx hb _ hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  unfold blockProductKernel at hy
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hy
  obtain rfl := Option.some.inj hy
  -- the loop over the segments, its state, its body and the observation of the block `o`
  have hnolt : nOuter.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : L.pattern.nnz.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Ks // ArrayType.size z = nOuter * m }
  let stp := blockStep m n L.values.data x.data L.values.size_data x.size_data hfit
  let loop : USize → USize → σ → σ := fun o cur s =>
    blockProductLoop sp sx hx hb' (nOuter * m) stp nOuter.toUSize L.pattern.nnz.toUSize hnolt
      (Nat.le_of_eq hno) hnxs o cur s.1 s.2
  let body : (o : USize) → o < nOuter.toUSize → (cur stop : USize) →
      stop.toNat ≤ L.pattern.nnz.toUSize.toNat → σ → σ := fun o ho cur stop hstop s =>
    blockSegmentLoop sx hx hb' (nOuter * m) stp o (by have := USize.lt_iff_toNat_lt.mp ho; omega) stop
      (Nat.le_trans hstop hnxs) cur s.1 s.2
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  let s0 : σ := ⟨ArrayType.replicate (nOuter * m) 0, ArrayType.size_replicate _ _⟩
  let obs : σ → SmallTensor R h(m) := fun s => (⟨s.1, s.2⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[o]
  let g : Fin nOuter → SmallTensor R h(m) → SmallTensor R h(m) := fun k acc =>
    L.foldSegment k acc fun acc j v => acc + v.matVecMul x[j]
  have hloop := segmentLoop_eq_foldl L.pattern hlp hno hnx loop body
    (fun o cur s => by simp only [loop, body]; rw [blockProductLoop]; rfl) h0 s0
  -- the segment `k` changes the block `o` only if `k = o`, by its fold
  have hstep : ∀ (k : Fin nOuter) (s : σ),
      obs (body k.1.toUSize (toUSize_lt_of_lt hno k.2) (L.pattern.start k).toUSize
        (L.pattern.stop k).toUSize (toNat_toUSize_stop_le L.pattern hnx k) s) =
        if id k = o then g k (obs s) else obs s :=
    fun k s => getElem_blockSegmentLoop L sx hx hlx x hfit hb' k _ _ s.1 s.2 o
  -- the zero output
  have h0o : obs s0 = 0 := by
    refine SmallTensor.ext fun a => ?_
    obtain ⟨c, rfl⟩ : ∃ c, a = SmallTensor.unflatten c := ⟨_, (SmallTensor.unflatten_flatIndex a).symm⟩
    rw [SmallTensor.get_getElem_eq_array_get, ArrayType.get_replicate, SmallTensor.getElem_zero]
  change obs (loop 0 (toUSize (uget sp 0 h0)) s0) = _
  rw [hloop, Fin.obs_foldl_eq_foldl _ obs id g o hstep s0,
    Fin.foldl_update_of_eq id g o (obs s0) o Function.injective_id rfl, h0o]

end CompressedLayout.Internal

end NumLean
