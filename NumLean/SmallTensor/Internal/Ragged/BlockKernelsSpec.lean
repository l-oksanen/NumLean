/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.Ragged.BlockKernels
public import NumLean.SmallTensor.Convert
public import NumLean.SmallTensor.ConvertLemmas
public import NumLean.SmallTensor.OperationsLemmas
public import NumLean.Storage.ScatterLemmas
public import NumLean.Tensor.Indirect

/-!
# What the kernel of `Ragged.segmentGatherBlockMatVec` computes

The component law of the block step, the reads and writes of a block on the store of a tensor of small tensors, and
what the kernel `segmentGatherBlockMatVecKernel` (`BlockKernels.lean`) computes with them.

* **The component law of the block step** (`get_blockStep`): the block step built from the reads and writes at a
  `USize` offset of NumLean (`SmallTensor.ureadFlat` and `SmallTensor.uwriteFlat`, with the laws
  `SmallTensor.getElem_ureadFlat` and `SmallTensor.get_uwriteFlat` of `SmallTensor/Internal/HasFlatReprLemmas.lean`):
  the block `o` of the output becomes `acc + v.matVecMul xb`, with `acc`, `v` and `xb` the blocks read, and every
  other position is unchanged.
* **The kernel** (`getElem_segmentGatherBlockMatVecKernel`): on the store `sp` of the table of `xs.offsets` and the
  store `sx` of the table of `map` (linked by `hlp` and `hlx`), the block `s` of a result of the kernel with the step
  `blockStep m n xs.values.data x.data` is `xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul
  x[map.get k]`. The fact is exact for every scalar with `Zero`, `Add` and `Mul`: the kernel performs the same
  additions of small tensors and `SmallTensor.matVecMul`, so no law of `R` or of the small-tensor arithmetic is used.

The output is observed block by block, as the tensor of small vectors on its store:

* `ureadFlat_eq_getElem`: the small tensor read at `i * numel` of the store of a tensor of small tensors is its entry
  `i` (`SmallTensor.getElem_ureadFlat` and `SmallTensor.Lemmas.get_getElem_eq_array_get`);
* `getElem_uwriteFlat_block`: writing a small vector at the block `o` replaces the entry `o` and leaves the others
  alone (`SmallTensor.get_uwriteFlat`, the blocks being disjoint by `ArrayType.Internal.mem_block_iff`); the block
  scatter kernel shares it and `ureadFlat_eq_getElem`;
* `getElem_blockStep`: the step at the position `k`, the index `j` and the segment `o'` adds
  `xs.values[k].matVecMul x[j]` to the block `o'` and leaves the other blocks alone;
* `getElem_segmentGatherBlockMatVecKernel`: the kernel is the segment walk (`Tensor/Internal/Offsets/Walk.lean`) with
  `load o := o`, so by its row form `obs_segmentWalk_eq_foldSegment`, with `getElem_blockStep` as the step lemma, the
  block `s` of the result is the `foldSegment` of the segment `s` from the zero output
  (`SmallTensor.Lemmas.getElem_zero`); that a result `some y` has passed the size test is
  `Option.dite_none_right_eq_some`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal Tensor.Offsets.Internal

section Steps

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [Zero R] [Add R] [Mul R]

/-- **The law of the block step.** Position `q` of the output after the step at `(k, j, o)` is, in the block `o`
(`o * m ≤ q < o * m + m`), component `q - o * m` of `acc + v.matVecMul xb`, with `acc` the block `o` of the output,
`v` the block `k` of the values and `xb` the block `j` of `x`, all read before the write; every other position is
unchanged. -/
theorem get_blockStep (m n : Nat) {nSegments nx nValues : Nat} (vals xs : Ks)
    (hvals : ArrayType.size vals = nValues * (m * n)) (hxs : ArrayType.size xs = nx * n)
    (hfit : SegmentBlockFit nSegments nx nValues m n) (k j o : USize) (hk : k.toNat < nValues)
    (hj : j.toNat < nx) (ho : o.toNat < nSegments) (out : Ks) (hout : ArrayType.size out = nSegments * m)
    (q : Nat) (hq : q < nSegments * m) :
    ArrayType.get (blockStep m n vals xs hvals hxs hfit k j o hk hj ho out hout).1 q
        (by rw [Subtype.property (p := fun y : Ks => ArrayType.size y = nSegments * m)]; exact hq) =
      if hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m then
        ((SmallTensor.ureadFlat out (o * m.toUSize)
            (by rw [hout]; exact (USize.toNat_mul_toUSize_block o m nSegments ho (by have := hfit.2.2.2.1; omega)).2)
            (by rw [hout]; exact hfit.2.2.2.1) : SmallTensor R h(m)) +
          (SmallTensor.ureadFlat vals (k * (m * n).toUSize)
            (by
              rw [hvals]
              exact (USize.toNat_mul_toUSize_block k (m * n) nValues hk (by have := hfit.2.2.2.2.2; omega)).2)
            (by rw [hvals]; exact hfit.2.2.2.2.2) : SmallTensor R h(m, n)).matVecMul
            (SmallTensor.ureadFlat xs (j * n.toUSize)
              (by rw [hxs]; exact (USize.toNat_mul_toUSize_block j n nx hj (by have := hfit.2.2.2.2.1; omega)).2)
              (by rw [hxs]; exact hfit.2.2.2.2.1) : SmallTensor R h(n)))[(⟨q - o.toNat * m, by omega⟩ : Fin m)]
      else ArrayType.get out q (by rw [hout]; exact hq) := by
  have hbe := (USize.toNat_mul_toUSize_block o m nSegments ho (by have := hfit.2.2.2.1; omega)).1
  simp only [blockStep]
  rw [SmallTensor.get_uwriteFlat _ _ _ _ _ q (by rw [hout]; exact hq)]
  by_cases hb : o.toNat * m ≤ q ∧ q < o.toNat * m + m
  · rw [dite_eq_left (by rw [hbe]; exact hb), dite_eq_left hb]
    congr 1
    exact Fin.ext (by simp only [hbe])
  · rw [dite_eq_right (by rw [hbe]; exact hb), dite_eq_right hb]

end Steps

section Blocks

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

variable [Zero R] [Add R] [Mul R] {ι κ : Type} [IndexInteger ι] [IndexInteger κ] {m n nSegments nValues nx : Nat}

/-- **The block step on the blocks of the output.** On the values of `xs` and the blocks of `x`, the step at the
position `k`, the index `j` and the segment `o'` adds `xs.values[k].matVecMul x[j]` to the block `o'` of the output,
read as a tensor of small vectors, and leaves the other blocks alone. -/
theorem getElem_blockStep (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (x : Tensor (SmallTensor R h(n)) (Fin nx)) (hfit : SegmentBlockFit nSegments nx nValues m n)
    (k j o' : USize) (hk : k.toNat < nValues) (hj : j.toNat < nx) (ho : o'.toNat < nSegments)
    (out : Ks) (hout : ArrayType.size out = nSegments * m) (q : Fin nSegments) :
    (⟨(blockStep m n xs.values.data x.data xs.values.size_data x.size_data hfit k j o' hk hj ho out hout).1,
        (blockStep m n xs.values.data x.data xs.values.size_data x.size_data hfit k j o' hk hj ho out
          hout).2⟩ : Tensor (SmallTensor R h(m)) (Fin nSegments))[q] =
      if o'.toNat = q.1 then
        (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nSegments))[q] +
          xs.values[(⟨k.toNat, hk⟩ : Fin nValues)].matVecMul x[(⟨j.toNat, hj⟩ : Fin nx)]
      else (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nSegments))[q] := by
  simp only [blockStep]
  rw [getElem_uwriteFlat_block out hout o' ho]
  by_cases hqo : o'.toNat = q.1
  · rw [ite_eq_left hqo, ite_eq_left hqo]
    have eacc := ureadFlat_eq_getElem (⟨out, hout⟩ : Tensor (SmallTensor R h(m)) (Fin nSegments)) o' ho
    rw [show (⟨o'.toNat, ho⟩ : Fin nSegments) = q from Fin.ext hqo] at eacc
    have ev : ∀ h1 h2, (SmallTensor.ureadFlat xs.values.data (k * (m * n).toUSize) h1 h2 : SmallTensor R h(m, n)) =
        xs.values[(⟨k.toNat, hk⟩ : Fin nValues)] := fun h1 h2 => ureadFlat_eq_getElem xs.values k hk h1 h2
    have ex : ∀ h1 h2, (SmallTensor.ureadFlat x.data (j * n.toUSize) h1 h2 : SmallTensor R h(n)) =
        x[(⟨j.toNat, hj⟩ : Fin nx)] := fun h1 h2 => ureadFlat_eq_getElem x j hj h1 h2
    erw [eacc, ev, ex]
  · rw [ite_eq_right hqo, ite_eq_right hqo]

/-- **The kernel computes the fold.** On the store `sp` of the table of `xs.offsets` and the store `sx` of the table
of `map` (linked by `hlp` and `hlx`), the block `s` of a result of `segmentGatherBlockMatVecKernel` with the block step
of the values of `xs` and of `x`, read as a tensor of small vectors, is
`xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k]`: the additions of the fold, in
increasing position from `0`, the accumulator on the left, with the small product. `hb` is any proof. -/
theorem getElem_segmentGatherBlockMatVecKernel (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ)
    (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table)
    (hlx : Quot.mk _ (wrap sx hx) = map.table)
    (hb : ∀ (k : USize) (hk : k.toNat < size sx), toNat (IndexInteger.uget sx k hk) < nx)
    (x : Tensor (SmallTensor R h(n)) (Fin nx)) {y : { y : Ks // ArrayType.size y = nSegments * m }}
    (hy : segmentGatherBlockMatVecKernel m n sp hp sx hx hb
      (blockStep m n xs.values.data x.data xs.values.size_data x.size_data) = some y) (s : Fin nSegments) :
    (⟨y.1, y.2⟩ : Tensor (SmallTensor R h(m)) (Fin nSegments))[s] =
      xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k] := by
  unfold segmentGatherBlockMatVecKernel at hy
  obtain ⟨hfit, hy⟩ := Option.dite_none_right_eq_some.mp hy
  obtain rfl := Option.some.inj hy
  have hno : nSegments.toUSize.toNat = nSegments := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
  have hnx : nValues.toUSize.toNat = nValues := USize.toNat_toUSize_of_lt _ hfit.2.1
  have hb' : ∀ (k : USize) (hk : k.toNat < size sx), (toUSize (IndexInteger.uget sx k hk)).toNat < nx :=
    fun k hk => by rw [toNat_toUSize _ (Nat.lt_trans (hb k hk) hfit.2.2.1)]; exact hb k hk
  -- the walk: its state, its load (the segment), its step and the observation of the block `q`
  let σ := { z : Ks // ArrayType.size z = nSegments * m }
  let stp := blockStep m n xs.values.data x.data xs.values.size_data x.size_data hfit
  let load : (o : USize) → o.toNat < nSegments → { o : USize // o.toNat < nSegments } := fun o ho => ⟨o, ho⟩
  let step : (k j : USize) → k.toNat < nValues → j.toNat < nx → { o : USize // o.toNat < nSegments } →
      σ → σ := fun k j hk hj o st => stp k j o.1 hk hj o.2 st.1 st.2
  let obs : Fin nSegments → σ → SmallTensor R h(m) := fun q st =>
    (⟨st.1, st.2⟩ : Tensor (SmallTensor R h(m)) (Fin nSegments))[q]
  let s0 : σ := ⟨ArrayType.replicate (nSegments * m) 0, ArrayType.size_replicate _ _⟩
  -- one step adds its product to the block of its segment
  have hstep : ∀ (o' : Fin nSegments) (k : Fin nValues) (st : σ) (q : Fin nSegments),
      obs q (step k.1.toUSize (map.get k).1.toUSize
        (USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size))
        (USize.toNat_toUSize_lt_of_lt (map.get k).2 hfit.2.2.1)
        (load o'.1.toUSize (USize.toNat_toUSize_lt_of_lt o'.2 (hno ▸ nSegments.toUSize.toNat_lt_size))) st) =
        if o' = q then obs q st + xs.values[k].matVecMul x[map.get k] else obs q st := by
    intro o' k st q
    have ho' : o'.1.toUSize.toNat = o'.1 := USize.toNat_toUSize_of_lt _ (by have := hfit.1; omega)
    have ek : (⟨k.1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt k.2 (hnx ▸ nValues.toUSize.toNat_lt_size)⟩ :
        Fin nValues) = k := Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans k.2 hfit.2.1))
    have ej : (⟨(map.get k).1.toUSize.toNat, USize.toNat_toUSize_lt_of_lt (map.get k).2 hfit.2.2.1⟩ :
        Fin nx) = map.get k :=
      Fin.ext (USize.toNat_toUSize_of_lt _ (Nat.lt_trans (map.get k).2 hfit.2.2.1))
    simp only [obs, step, load, stp]
    rw [getElem_blockStep, ek, ej]
    by_cases h : o' = q
    · rw [ite_eq_left (by rw [ho', h]), ite_eq_left h]
    · rw [ite_eq_right (fun e => h (Fin.ext (ho'.symm.trans e))), ite_eq_right h]
  have key := obs_segmentWalk_eq_foldSegment xs.offsets map sp hp sx hx hlp hlx hb' load step
    (ns := nSegments.toUSize) (nx := nValues.toUSize) hno hnx hfit.2.2.1 obs
    (fun acc k => acc + xs.values[k].matVecMul x[map.get k]) hstep s0 s
  -- the zero output
  have h0o : obs s s0 = 0 := by
    refine SmallTensor.Lemmas.ext fun a => ?_
    obtain ⟨c, rfl⟩ : ∃ c, a = SmallTensor.unflatten c := ⟨_, (SmallTensor.Lemmas.unflatten_flatIndex a).symm⟩
    rw [SmallTensor.Lemmas.get_getElem_eq_array_get, ArrayType.get_replicate, SmallTensor.Lemmas.getElem_zero]
  rw [h0o] at key
  exact key

end Blocks

end Tensor.Ragged.Internal

end NumLean
