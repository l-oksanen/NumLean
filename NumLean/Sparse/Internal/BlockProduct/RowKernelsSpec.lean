module

public import NumLean.Sparse.Internal.BlockProduct.RowKernels
public import NumLean.Sparse.Internal.BlockProduct.ScatterKernels
public import NumLean.Tensor.Internal.Compressed.SegmentLoop
public import NumLean.Sparse.Internal.SparseVector.KernelsSpec
public import NumLean.SmallTensor.Convert
public import NumLean.SmallTensor.ConvertLemmas

/-!
# What the row kernel of the block product computes

The component laws of the block step, and what the row kernel `blockProductKernel` (`RowKernels.lean`) computes
with it; the scatter kernel (`ScatterKernelsSpec.lean`) shares both.

* **The component laws of the block step** (`get_blockStep`, `get_blockScatterStep`), the block steps of the block
  kernels built from the reads and writes at a `USize` offset.
* **The row kernel** (`getElem_blockProductKernel`): the block `o` of its result is the `foldSegment` of the
  segment `o`.
-/

@[expose] public section

namespace NumLean

/-! ## The component laws of the block step

The block steps of the block kernels (`RowKernels.lean`, `ScatterKernels.lean`), built from the reads and writes
at a `USize` offset of NumLean (`SmallTensor.ureadFlat` and `SmallTensor.uwriteFlat`, with the laws
`SmallTensor.getElem_ureadFlat` and `SmallTensor.get_uwriteFlat` of `SmallTensor/Internal/HasFlatReprLemmas.lean`):

* `get_blockStep`, `get_blockScatterStep`: the block `o` (resp. `j`) of the output becomes
  `acc + v.matVecMul xb` (resp. `acc + (SmallTensor.transpose v).matVecMul xo`), with `acc`, `v` and `xb` the
  blocks read, and every other position is unchanged.
-/

section Step

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace CompressedLayout.Internal

open IndexInteger IndexArray.Internal CompressedPattern.Internal

section Steps

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [Zero R] [Add R] [Mul R]

/-- **The law of the row block step.** Position `q` of the output after the step at `(k, j, o)` is, in
the block `o` (`o * m ≤ q < o * m + m`), component `q - o * m` of `acc + v.matVecMul xb`, with `acc` the
block `o` of the output, `v` the stored block `k` and `xb` the block `j` of `x`, all read before the
write; every other position is unchanged. -/
theorem get_blockStep (m n : Nat) {nOuter nInner nnz : Nat} (vals xs : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hxs : ArrayType.size xs = nInner * n)
    (hfit : BlockProductFit nOuter nInner nnz m n) (k j o : USize) (hk : k.toNat < nnz)
    (hj : j.toNat < nInner) (ho : o.toNat < nOuter) (out : Ks) (hout : ArrayType.size out = nOuter * m)
    (q : Nat) (hq : q < nOuter * m) :
    ArrayType.get (blockStep m n vals xs hvals hxs hfit k j o hk hj ho out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nOuter * m)]; exact hq) =
      if hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m then
        ((SmallTensor.ureadFlat out (o * m.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.1) : SmallTensor R h(m)) +
          (SmallTensor.ureadFlat vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n)).matVecMul
            (SmallTensor.ureadFlat xs (j * n.toUSize)
              (by rw [hxs]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
              (by rw [hxs]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)))[(⟨q - o.toNat * m, by omega⟩ : Fin m)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block o m nOuter ho (by have := hfit.2.2.2.1; omega)).1
  simp only [blockStep]
  rw [SmallTensor.get_uwriteFlat _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

/-- **The law of the scatter block step.** Position `q` of the output after the step at `(k, j)` with the
block `xo` of `x` is, in the block `j` (`j * n ≤ q < j * n + n`), component `q - j * n` of
`acc + (SmallTensor.transpose v).matVecMul xo`, with `acc` the block `j` of the output and `v` the stored
block `k`, both read before the write; every other position is unchanged. -/
theorem get_blockScatterStep (m n : Nat) {nOuter nInner nnz : Nat} (vals : Ks)
    (hvals : ArrayType.size vals = nnz * (m * n)) (hfit : BlockProductFit nOuter nInner nnz m n)
    (k j : USize) (hk : k.toNat < nnz) (hj : j.toNat < nInner) (xo : SmallTensor R h(m)) (out : Ks)
    (hout : ArrayType.size out = nInner * n) (q : Nat) (hq : q < nInner * n) :
    ArrayType.get (blockScatterStep m n vals hvals hfit k j hk hj xo out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nInner * n)]; exact hq) =
      if hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n then
        ((SmallTensor.ureadFlat out (j * n.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)) +
          (SmallTensor.transpose (SmallTensor.ureadFlat vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nnz hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n))).matVecMul xo)[
            (⟨q - j.toNat * n, by omega⟩ : Fin n)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block j n nInner hj (by have := hfit.2.2.2.2.1; omega)).1
  simp only [blockScatterStep]
  rw [SmallTensor.get_uwriteFlat _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : j.toNat * n ≤ q ∧ q < j.toNat * n + n
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

end Steps

end CompressedLayout.Internal

end Step

/-! ## What the row kernel of the block product computes

On the stores of the pointers and of the indices of a layout `L` of small matrices (linked by `hlp` and
`hlx`), the block `o` of a result of `blockProductKernel` with the step `blockStep m n L.values.data x.data`
is `L.foldSegment o 0 fun acc j v => acc + v.matVecMul x[j]` (`getElem_blockProductKernel`). The fact is
exact for every scalar with `Zero`, `Add` and `Mul`: the kernel performs the same additions of small
tensors and `SmallTensor.matVecMul`, so no law of `R` or of the small-tensor arithmetic is used.

The output is observed block by block, as the tensor of small vectors on its store:

* `ureadFlat_eq_getElem`: the small tensor read at `i * numel` of the store of a tensor of small tensors
  is its entry `i` (`SmallTensor.getElem_ureadFlat` and `SmallTensor.Lemmas.get_getElem_eq_array_get`);
* `getElem_uwriteFlat_block`: writing a small vector at the block `o` replaces the entry `o` and leaves the
  others alone (`SmallTensor.get_uwriteFlat`, the blocks being disjoint by `ArrayType.Internal.mem_block_iff`);
  the scatter kernel (`ScatterKernelsSpec.lean`) shares it and `ureadFlat_eq_getElem`;
* `getElem_blockStep`: the step at the stored position `k`, the index `j` and the segment `o'` adds
  `L.values[k].matVecMul x[j]` to the block `o'` and leaves the other blocks alone;
* `getElem_blockProductKernel`: the kernel is the segment walk (`Tensor/Internal/Compressed/SegmentLoop.lean`)
  with `load o := o`, so by its row form `obs_segmentWalk_eq_foldSegment`, with `getElem_blockStep` as the
  step lemma, the block `o` of the result is the `foldSegment` of the segment `o` from the zero output
  (`SmallTensor.Lemmas.getElem_zero`); that a result `some y` has passed the size test is
  `Option.dite_none_right_eq_some`.
-/

section Row

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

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
  refine SmallTensor.Lemmas.ext fun a => ?_
  rw [SmallTensor.getElem_ureadFlat]
  conv_rhs => rw [← SmallTensor.Lemmas.unflatten_flatIndex a]
  rw [SmallTensor.Lemmas.get_getElem_eq_array_get]
  exact ArrayType.get_congr _ (by rw [hb]; rfl) _ _

/-- Writing the small vector `r` at the block `o` of the store of a tensor of `N` small vectors replaces
its entry `o` by `r`, and leaves the other entries alone (`SmallTensor.get_uwriteFlat`, the blocks being disjoint by
`ArrayType.Internal.mem_block_iff`). -/
theorem getElem_uwriteFlat_block {w N : Nat} (out : Ks) (hout : ArrayType.size out = N * w) (o : USize)
    (ho : o.toNat < N) (r : SmallTensor R h(w)) (h : (o * w.toUSize).toNat + w ≤ ArrayType.size out)
    (hs : ArrayType.size out < USize.size) (q : Fin N) :
    (⟨SmallTensor.uwriteFlat out (o * w.toUSize) r h hs, by rw [SmallTensor.size_uwriteFlat, hout]; rfl⟩ :
        Tensor (SmallTensor R h(w)) (Fin N))[q] =
      if o.toNat = q.1 then r else (⟨out, hout⟩ : Tensor (SmallTensor R h(w)) (Fin N))[q] := by
  have hbe := (USize.toNat_mul_toUSize_block o w N ho (by rw [← hout]; exact hs)).1
  refine SmallTensor.Lemmas.ext fun a => ?_
  obtain ⟨c, rfl⟩ : ∃ c, a = SmallTensor.unflatten c := ⟨_, (SmallTensor.Lemmas.unflatten_flatIndex a).symm⟩
  have hc : c.1 < w := c.2
  have hq : q.1 * w + c.1 < ArrayType.size out := by rw [hout]; exact Nat.mul_add_lt_mul_of_lt_of_lt_right q.2 hc
  rw [SmallTensor.Lemmas.get_getElem_eq_array_get,
    ArrayType.get_congr _ (show (toFin q).1 * h(w).numel + c.1 = q.1 * w + c.1 from rfl) _
      (by rw [SmallTensor.size_uwriteFlat]; exact hq),
    SmallTensor.get_uwriteFlat out _ r h hs _ hq]
  by_cases hqo : o.toNat = q.1
  · rw [dite_eq_left (by rw [hbe, hqo]; omega), ite_eq_left hqo]
    exact congrArg (fun z : Fin w => r[z])
      (Fin.ext (by simp only [hbe, hqo]; omega) :
        (⟨q.1 * w + c.1 - (o * w.toUSize).toNat, by rw [hbe, hqo]; omega⟩ : Fin w) = ⟨c.1, hc⟩)
  · rw [dite_eq_right (fun hb => hqo ((ArrayType.Internal.mem_block_iff w q.1 o.toNat c.1 hc).1
      (by rw [hbe] at hb; exact hb))), ite_eq_right hqo, SmallTensor.Lemmas.get_getElem_eq_array_get]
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
  unfold blockProductKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nOuter.toUSize.toNat = nOuter := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : L.pattern.nnz.toUSize.toNat = L.pattern.nnz := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (uget sx k hk)).toNat < nInner :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  -- the walk: its state, its load (the segment), its step and the observation of the block `q`
  let σ := { z : Ks // ArrayType.size z = nOuter * m }
  let stp := blockStep m n L.values.data x.data L.values.size_data x.size_data hfit
  let load : (o : USize) → o.toNat < nOuter → { o : USize // o.toNat < nOuter } := fun o ho => ⟨o, ho⟩
  let step : (k j : USize) → k.toNat < L.pattern.nnz → j.toNat < nInner → { o : USize // o.toNat < nOuter } →
      σ → σ := fun k j hk hj o s => stp k j o.1 hk hj o.2 s.1 s.2
  let obs : Fin nOuter → σ → SmallTensor R h(m) := fun q s =>
    (⟨s.1, s.2⟩ : Tensor (SmallTensor R h(m)) (Fin nOuter))[q]
  let s0 : σ := ⟨ArrayType.replicate (nOuter * m) 0, ArrayType.size_replicate _ _⟩
  -- one step adds its product to the block of its segment
  have hstep : ∀ (o' : Fin nOuter) (k : Fin L.pattern.nnz) (s : σ) (q : Fin nOuter),
      obs q (step k.1.toUSize (L.innerIndex k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hfit.2.2.1)
        (load o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nOuter.toUSize.toNat_lt_size))) s) =
        if o' = q then obs q s + L.values[k].matVecMul x[L.innerIndex k] else obs q s := by
    intro o' k s q
    have ho' : o'.1.toUSize.toNat = o'.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have ek : (⟨k.1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ L.pattern.nnz.toUSize.toNat_lt_size)⟩ :
        Fin L.pattern.nnz) = k := Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1))
    have ej : (⟨(L.innerIndex k).1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt (L.innerIndex k).2 hfit.2.2.1⟩ :
        Fin nInner) = L.innerIndex k :=
      Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans (L.innerIndex k).2 hfit.2.2.1))
    simp only [obs, step, load, stp]
    rw [getElem_blockStep, ek, ej]
    by_cases h : o' = q
    · rw [ite_eq_left (by rw [ho', h]), ite_eq_left h]
    · rw [ite_eq_right (fun e => h (Fin.ext (ho'.symm.trans e))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldSegment L sp hp sx hx hlp hlx hb' load step (no := nOuter.toUSize)
    (nx := L.pattern.nnz.toUSize) hno hnx hfit.2.2.1 obs (fun acc j v => acc + v.matVecMul x[j]) hstep s0 o
  -- the zero output
  have h0o : obs o s0 = 0 := by
    refine SmallTensor.Lemmas.ext fun a => ?_
    obtain ⟨c, rfl⟩ : ∃ c, a = SmallTensor.unflatten c := ⟨_, (SmallTensor.Lemmas.unflatten_flatIndex a).symm⟩
    rw [SmallTensor.Lemmas.get_getElem_eq_array_get, ArrayType.get_replicate, SmallTensor.Lemmas.getElem_zero]
  rw [h0o] at key
  exact key

end CompressedLayout.Internal

end Row

end NumLean
