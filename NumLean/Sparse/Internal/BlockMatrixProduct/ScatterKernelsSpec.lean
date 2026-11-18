module

public import NumLean.Sparse.Internal.BlockMatrixProduct.KernelsSpec

/-!
# What the scatter kernel of the block product computes

On the stores of the pointers and of the indices of a layout `L` of small matrices (linked by `hlp` and
`hlx`), the block `j` of a result of `blockScatterKernel` with the load `blockScatterLoad m n x.data` and
the step `blockScatterStep m n L.values.data` is
`L.foldInner j 0 fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o]` (`getElem_blockScatterKernel`):
the output block `j` receives its additions in increasing stored position, from `0`, the accumulator on
the left, for every scalar with `Zero`, `Add` and `Mul`. No distinctness of the stored indices is used.

The output is observed block by block, as the tensor of small vectors on its store, with the links of the
row kernel (`KernelsSpec.lean`: `ureadFlat_eq_getElem`, `getElem_uwriteFlat_block`):

* `blockScatterLoad_eq_getElem`: the load of the row `o` is `x[o]`;
* `getElem_blockScatterStep`: the step at the stored position `k` and the index `j'` adds
  `(transpose L.values[k]).matVecMul xo` to the block `j'` and leaves the other blocks alone;
* `getElem_blockScatterSegmentLoop`: the loop over the stored positions of the row `k`
  (`rangeLoop_eq_foldl`) changes the block `q` by the fold of the row over the stored index `q`
  (`Fin.obs_foldl_eq_foldl`, the slot of a step being its stored index, read through `toNat_uget_eq_entry hlx`);
* `getElem_blockScatterKernel`: the loop over the rows (`segmentLoop_eq_foldl`) from the zero output
  changes the block `j` row by row (`Fin.obs_foldl_eq_foldl` with one slot), which is `foldInner`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {m n nOuter nInner : Nat}

/-- The load of the scatter kernel at the row `o` is the entry `o` of `x`. -/
theorem blockScatterLoad_eq_getElem {nnz : Nat} (x : Tensor (SmallTensor R h(m)) (Fin nOuter))
    (hfit : BlockProductFit nOuter nInner nnz m n) (o : USize) (ho : o.toNat < nOuter) :
    blockScatterLoad m n (nInner := nInner) x.data x.size_data hfit o ho = x[(⟨o.toNat, ho⟩ : Fin nOuter)] :=
  ureadFlat_eq_getElem x o ho
    (by rw [x.size_data]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2)
    (by rw [x.size_data]; exact hfit.2.2.2.1)

variable [Zero R] [Add R] [Mul R]

/-- **The scatter block step on the blocks of the output.** On the values of `L`, the step at the stored
position `k` and the index `j'` with the block `xo` adds `(transpose L.values[k]).matVecMul xo` to the block
`j'` of the output, read as a tensor of small vectors, and leaves the other blocks alone. -/
theorem getElem_blockScatterStep (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (hfit : BlockProductFit nOuter nInner L.pattern.nnz m n) (k j' : USize) (hk : k.toNat < L.pattern.nnz)
    (hj : j'.toNat < nInner) (xo : SmallTensor R h(m)) (out : Ks) (hout : ArrayType.size out = nInner * n)
    (q : Fin nInner) :
    (⟨(blockScatterStep m n L.values.data L.values.size_data hfit k j' hk hj xo out hout).1,
        by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nInner * n)]; rfl⟩ :
        Tensor (SmallTensor R h(n)) (Fin nInner))[q] =
      if j'.toNat = q.1 then
        (⟨out, hout⟩ : Tensor (SmallTensor R h(n)) (Fin nInner))[q] +
          (SmallTensor.transpose L.values[(⟨k.toNat, hk⟩ : Fin L.pattern.nnz)]).matVecMul xo
      else (⟨out, hout⟩ : Tensor (SmallTensor R h(n)) (Fin nInner))[q] := by
  simp only [blockScatterStep]
  rw [getElem_uwriteFlat_block out hout j' hj]
  by_cases hqj : j'.toNat = q.1
  · rw [ite_eq_left hqj, ite_eq_left hqj]
    have eacc := ureadFlat_eq_getElem (⟨out, hout⟩ : Tensor (SmallTensor R h(n)) (Fin nInner)) j' hj
    rw [show (⟨j'.toNat, hj⟩ : Fin nInner) = q from Fin.ext hqj] at eacc
    have ev : ∀ h1 h2, (SmallTensor.ureadFlat L.values.data (k * (m * n).toUSize) h1 h2 : SmallTensor R h(m, n)) =
        L.values[(⟨k.toNat, hk⟩ : Fin L.pattern.nnz)] := fun h1 h2 => ureadFlat_eq_getElem L.values k hk h1 h2
    erw [eacc, ev]
  · rw [ite_eq_right hqj, ite_eq_right hqj]

/-- **The block scatter loop over one row.** The loop over the stored positions of the row `k` of `L`, from
`p.start k` to `p.stop k`, on the store `sx` of the indices (linked by `hlx`), with the block `xo`, changes
the block `q` of the output by the fold of the row that adds `(transpose v).matVecMul xo` where the stored
index is `q`. -/
theorem getElem_blockScatterSegmentLoop (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner)
    (sx : Store κ) (hx : size sx = L.pattern.nnz) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hfit : BlockProductFit nOuter nInner L.pattern.nnz m n)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner)
    (k : Fin nOuter) (xo : SmallTensor R h(m)) (hstop : (L.pattern.stop k).toUSize.toNat ≤ size sx)
    (out : Ks) (hout : ArrayType.size out = nInner * n) (q : Fin nInner) :
    (⟨(blockScatterSegmentLoop sx hx hb (nInner * n)
        (blockScatterStep m n L.values.data L.values.size_data hfit) xo (L.pattern.stop k).toUSize hstop
        (L.pattern.start k).toUSize out hout).1,
      by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nInner * n)]; rfl⟩ :
        Tensor (SmallTensor R h(n)) (Fin nInner))[q] =
      L.foldSegment k (⟨out, hout⟩ : Tensor (SmallTensor R h(n)) (Fin nInner))[q]
        fun acc n' v => if n' = q then acc + (SmallTensor.transpose v).matVecMul xo else acc := by
  have hnnz : L.pattern.nnz < USize.size := hfit.2.1
  have hstart : (L.pattern.start k).toUSize.toNat = L.pattern.start k :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.start_le_nnz k) hnnz)
  have hstop' : (L.pattern.stop k).toUSize.toNat = L.pattern.stop k :=
    USize.toNat_toUSize_of_lt _ (Nat.lt_of_le_of_lt (L.pattern.stop_le_nnz k) hnnz)
  have hn : (L.pattern.stop k).toUSize.toNat - (L.pattern.start k).toUSize.toNat =
      L.pattern.segmentLength k := by
    rw [hstart, hstop']; rfl
  -- the loop, its state, its step and the observation of the block `q`
  let σ := { z : Ks // ArrayType.size z = nInner * n }
  let stp := blockScatterStep m n L.values.data L.values.size_data hfit
  let loop : USize → σ → σ := fun kk s =>
    blockScatterSegmentLoop sx hx hb (nInner * n) stp xo (L.pattern.stop k).toUSize hstop kk s.1 s.2
  let step : (kk : USize) → kk < (L.pattern.stop k).toUSize → σ → σ := fun kk hkk s =>
    have hks := Nat.lt_of_lt_of_le (USize.lt_iff_toNat_lt.mp hkk) hstop
    stp kk (toUSize (uget sx kk hks)) (hx ▸ hks) (hb kk hks) xo s.1 s.2
  let obs : σ → SmallTensor R h(n) := fun s => (⟨s.1, s.2⟩ : Tensor (SmallTensor R h(n)) (Fin nInner))[q]
  let g : Fin (L.pattern.segmentLength k) → SmallTensor R h(n) → SmallTensor R h(n) := fun t acc =>
    acc + (SmallTensor.transpose L.values[L.segmentPosition k t]).matVecMul xo
  -- the step at the stored position `t` adds its product to the block of its stored index
  have hstep : ∀ (t : Fin (L.pattern.segmentLength k)) (s : σ),
      obs (step ((L.pattern.start k).toUSize.toNat + t.1).toUSize
        (toUSize_add_lt (L.pattern.start k).toUSize (L.pattern.stop k).toUSize hn t.2) s) =
        if L.innerIndex (L.segmentPosition k t) = q then g t (obs s) else obs s := by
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
    rw [getElem_blockScatterStep]
    by_cases hiq : L.innerIndex (L.segmentPosition k t) = q
    · rw [ite_eq_left (by rw [hj, hiq]), ite_eq_left hiq]
      simp only [g]
      rw [show (⟨((L.pattern.start k).toUSize.toNat + t.1).toUSize.toNat, hx ▸ hks⟩ : Fin L.pattern.nnz) =
          L.segmentPosition k t from Fin.ext (hK.trans hpos.symm)]
    · rw [ite_eq_right (fun e => hiq (Fin.ext (hj.symm.trans e))), ite_eq_right hiq]
  change obs (loop (L.pattern.start k).toUSize ⟨out, hout⟩) = _
  rw [rangeLoop_eq_foldl (L.pattern.stop k).toUSize loop step
      (fun kk s => by simp only [loop, step]; rw [blockScatterSegmentLoop]) _ hn ⟨out, hout⟩,
    Fin.obs_foldl_eq_foldl _ obs (fun t => L.innerIndex (L.segmentPosition k t)) g q hstep ⟨out, hout⟩]
  rfl

omit [HasDefaultFlatRepr R Ks] [Add R] [Mul R] in
/-- A result of `blockScatterKernel` has passed the size test. -/
theorem fit_of_blockScatterKernel_eq_some {X : Type} {nnz : Nat} (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = nnz)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (load : BlockProductFit nOuter nInner nnz m n → (o : USize) → o.toNat < nOuter → X)
    (step : BlockProductFit nOuter nInner nnz m n → (k j : USize) → k.toNat < nnz → j.toNat < nInner →
      X → (out : Ks) → ArrayType.size out = nInner * n → { y : Ks // ArrayType.size y = nInner * n })
    {y : { y : Ks // ArrayType.size y = nInner * n }}
    (hy : blockScatterKernel m n sp hp sx hx hb load step = some y) : BlockProductFit nOuter nInner nnz m n := by
  unfold blockScatterKernel at hy
  split at hy
  · assumption
  · cases hy

/-- **The block scatter kernel adds in the order of `foldInner`.** On the stores `sp` of the pointers and
`sx` of the indices of `L` (linked by `hlp` and `hlx`), the block `j` of a result of `blockScatterKernel`
with the load of `x` and the scatter step of the values of `L`, read as a tensor of small vectors, is
`L.foldInner j 0 fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o]`: the additions to the block `j`
happen in increasing stored position, from `0`, the accumulator on the left, with the transpose and
small product. `hb` is any proof. -/
theorem getElem_blockScatterKernel (L : CompressedLayout (SmallTensor R h(m, n)) nOuter nInner) (sp : Store ι)
    (hp : size sp = nOuter + 1) (sx : Store κ) (hx : size sx = L.pattern.nnz)
    (hlp : Quot.mk _ (wrap sp hp) = L.pattern.pointers) (hlx : Quot.mk _ (wrap sx hx) = L.pattern.indices)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (uget sx k hk) < nInner)
    (x : Tensor (SmallTensor R h(m)) (Fin nOuter)) {y : { y : Ks // ArrayType.size y = nInner * n }}
    (hy : blockScatterKernel m n sp hp sx hx hb (blockScatterLoad m n x.data x.size_data)
      (blockScatterStep m n L.values.data L.values.size_data) = some y) (j : Fin nInner) :
    (⟨y.1, y.2⟩ : Tensor (SmallTensor R h(n)) (Fin nInner))[j] =
      L.foldInner j 0 fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o] := by
  have hfit := fit_of_blockScatterKernel_eq_some sp hp sx hx hb _ _ hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  unfold blockScatterKernel at hy
  rw [dite_eq_left_of_eq_true (eq_true hfit)] at hy
  obtain rfl := Option.some.inj hy
  -- the loop over the rows, its state, its body and the observation of the block `j`
  have hnolt : nOuter.toUSize.toNat < size sp := by rw [hno, hp]; exact Nat.lt_succ_self _
  have hnxs : L.pattern.nnz.toUSize.toNat ≤ size sx := by rw [hnx, hx]
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  let σ := { z : Ks // ArrayType.size z = nInner * n }
  let ld := blockScatterLoad m n (nInner := nInner) x.data x.size_data hfit
  let stp := blockScatterStep m n L.values.data L.values.size_data hfit
  let loop : USize → USize → σ → σ := fun o cur s =>
    blockScatterLoop sp sx hx hb' (nInner * n) ld stp nOuter.toUSize L.pattern.nnz.toUSize hnolt
      (Nat.le_of_eq hno) hnxs o cur s.1 s.2
  let body : (o : USize) → o < nOuter.toUSize → (cur stop : USize) →
      stop.toNat ≤ L.pattern.nnz.toUSize.toNat → σ → σ := fun o ho cur stop hstop s =>
    blockScatterSegmentLoop sx hx hb' (nInner * n) stp (ld o (by have := USize.lt_iff_toNat_lt.mp ho; omega))
      stop (Nat.le_trans hstop hnxs) cur s.1 s.2
  have h0 : (0 : USize).toNat < size sp := by rw [hp]; exact Nat.succ_pos _
  let s0 : σ := ⟨ArrayType.replicate (nInner * n) 0, ArrayType.size_replicate _ _⟩
  let obs : σ → SmallTensor R h(n) := fun s => (⟨s.1, s.2⟩ : Tensor (SmallTensor R h(n)) (Fin nInner))[j]
  let G : Fin nOuter → SmallTensor R h(n) → SmallTensor R h(n) := fun k acc =>
    L.foldSegment k acc fun acc' n' v =>
      if n' = j then acc' + (SmallTensor.transpose v).matVecMul x[k] else acc'
  have hloop := segmentLoop_eq_foldl L.pattern hlp hno hnx loop body
    (fun o cur s => by simp only [loop, body]; rw [blockScatterLoop]; rfl) h0 s0
  -- every row changes the block `j` by its fold over the stored index `j`
  have hstep : ∀ (k : Fin nOuter) (s : σ),
      obs (body k.1.toUSize (toUSize_lt_of_lt hno k.2) (L.pattern.start k).toUSize
        (L.pattern.stop k).toUSize (toNat_toUSize_stop_le L.pattern hnx k) s) =
        if (fun _ => ()) k = () then G k (obs s) else obs s := by
    intro k s
    rw [ite_eq_left rfl]
    simp only [obs, body]
    rw [getElem_blockScatterSegmentLoop L sx hx hlx hfit hb' k _ _ s.1 s.2 j]
    simp only [G, ld]
    rw [blockScatterLoad_eq_getElem x hfit k.1.toUSize _]
    rw [show (⟨k.1.toUSize.toNat, _⟩ : Fin nOuter) = k from
      Fin.ext (USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega))]
  -- the zero output
  have h0j : obs s0 = 0 := by
    refine SmallTensor.ext fun a => ?_
    obtain ⟨c, rfl⟩ : ∃ c, a = SmallTensor.unflatten c := ⟨_, (SmallTensor.unflatten_flatIndex a).symm⟩
    rw [SmallTensor.get_getElem_eq_array_get, ArrayType.get_replicate, SmallTensor.getElem_zero]
  change obs (loop 0 (toUSize (uget sp 0 h0)) s0) = _
  rw [hloop, Fin.obs_foldl_eq_foldl _ obs (fun _ => ()) G () hstep s0, h0j]
  unfold foldInner
  simp only [↓reduceIte]
  rfl

end CompressedLayout.Internal

end NumLean
