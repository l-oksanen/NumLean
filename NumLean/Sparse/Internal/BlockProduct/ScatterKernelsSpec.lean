module

public import NumLean.Sparse.Internal.BlockProduct.RowKernelsSpec

/-!
# What the scatter kernel of the block product computes

On the stores of the pointers and of the indices of a layout `L` of small matrices (linked by `hlp` and
`hlx`), the block `j` of a result of `blockScatterKernel` with the load `blockScatterLoad m n x.data` and
the step `blockScatterStep m n L.values.data` is
`L.foldInner j 0 fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o]` (`getElem_blockScatterKernel`):
the output block `j` receives its additions in increasing stored position, from `0`, the accumulator on
the left, for every scalar with `Zero`, `Add` and `Mul`. No distinctness of the stored indices is used.

The output is observed block by block, as the tensor of small vectors on its store, with the links of the
row kernel (`RowKernelsSpec.lean`: `ureadFlat_eq_getElem`, `getElem_uwriteFlat_block`):

* `blockScatterLoad_eq_getElem`: the load of the row `o` is `x[o]`;
* `getElem_blockScatterStep`: the step at the stored position `k` and the index `j'` adds
  `(transpose L.values[k]).matVecMul xo` to the block `j'` and leaves the other blocks alone;
* `getElem_blockScatterKernel`: the kernel is the segment walk (`Tensor/Internal/Compressed/SegmentLoop.lean`)
  with the load `blockScatterLoad`, so by its scatter form `obs_segmentWalk_eq_foldInner`, with
  `getElem_blockScatterStep` and `blockScatterLoad_eq_getElem` as the step lemma (the slot of a step is its
  stored index), the block `j` of the result is the `foldInner` of `j` from the zero output; that a result
  `some y` has passed the size test is `Option.dite_none_right_eq_some`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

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
  unfold blockScatterKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  -- the walk: its state, its load (the block `x[o]`), its step and the observation of the block `q`
  let σ := { z : Ks // ArrayType.size z = nInner * n }
  let ld := blockScatterLoad m n (nInner := nInner) x.data x.size_data hfit
  let stp := blockScatterStep m n L.values.data L.values.size_data hfit
  let step : (k j : USize) → k.toNat < L.pattern.nnz → j.toNat < nInner → SmallTensor R h(m) → σ → σ :=
    fun k j hk hj xo s => stp k j hk hj xo s.1 s.2
  let obs : Fin nInner → σ → SmallTensor R h(n) := fun q s =>
    (⟨s.1, s.2⟩ : Tensor (SmallTensor R h(n)) (Fin nInner))[q]
  let s0 : σ := ⟨ArrayType.replicate (nInner * n) 0, ArrayType.size_replicate _ _⟩
  -- one step adds its product to the block of its stored index
  have hstep : ∀ (o' : Fin nOuter) (k : Fin L.pattern.nnz) (s : σ) (q : Fin nInner),
      obs q (step k.1.toUSize (L.innerIndex k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hfit.2.2.1)
        (ld o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nOuter.toUSize.toNat_lt_size))) s) =
        if L.innerIndex k = q then obs q s + (SmallTensor.transpose L.values[k]).matVecMul x[o'] else obs q s := by
    intro o' k s q
    have hj' : (L.innerIndex k).1.toUSize.toNat = (L.innerIndex k).1 :=
      USize.toNat_toUSize_of_lt _ (Nat.lt_trans (L.innerIndex k).2 hfit.2.2.1)
    have ek : (⟨k.1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size)⟩ :
        Fin L.pattern.nnz) = k := Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1))
    have eo : (⟨o'.1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nOuter.toUSize.toNat_lt_size)⟩ :
        Fin nOuter) = o' := Fin.ext (USize.toNat_toUSize_of_lt _ (by have := o'.2; have := hfit.1; omega))
    simp only [obs, step, stp, ld]
    rw [getElem_blockScatterStep, blockScatterLoad_eq_getElem x hfit, ek, eo]
    by_cases h : L.innerIndex k = q
    · rw [ite_eq_left (by rw [hj', h]), ite_eq_left h]
    · rw [ite_eq_right (fun e => h (Fin.ext (hj'.symm.trans e))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldInner L sp hp sx hx hlp hlx hb' ld step (no := nOuter.toUSize)
    (nx := L.pattern.nnz.toUSize) hno hnx hfit.2.2.1 obs
    (fun acc o v => acc + (SmallTensor.transpose v).matVecMul x[o]) hstep s0 j
  -- the zero output
  have h0j : obs j s0 = 0 := by
    refine SmallTensor.Lemmas.ext fun a => ?_
    obtain ⟨c, rfl⟩ : ∃ c, a = SmallTensor.unflatten c := ⟨_, (SmallTensor.Lemmas.unflatten_flatIndex a).symm⟩
    rw [SmallTensor.Lemmas.get_getElem_eq_array_get, ArrayType.get_replicate, SmallTensor.Lemmas.getElem_zero]
  rw [h0j] at key
  exact key

end CompressedLayout.Internal

end NumLean
