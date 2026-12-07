/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.SmallTensor.Internal.Ragged.BlockScatterKernelsSpec

/-!
# `Tensor.Ragged.Internal.scatterAddBlockMatVec`: the dispatch of the block scatter kernel

`scatterAddBlockMatVec xs map scale dst` is `dst` with, for the segments `s` of `xs` in order and the positions `k` of
each in order, the small product `(SmallTensor.transpose xs.values[k]).matVecMul scale[s]` added to the block
`map.get k`. `Ragged.scatterAddBlockMatVec` (`SmallTensor/Ragged.lean`) is one call of it. Its meaning is the cold
formula `scatterAddBlockMatVecFormula` (at each block `j`, the fold over the segments of `xs.offsets.foldSegment` of the
additions at the positions `k` with `map.get k = j`, from `dst[j]`), and its code is the two-input form of the template
of `Storage/Internal/IndexArray/WithStorage.lean`, as `segmentGatherBlockMatVec` (`BlockDispatch.lean`):
`scatterAddBlockMatVec` builds the load of `scale[s]` and the block step `blockScatterStep` and applies `withStorage` to
the table of the offsets, whose function is one call, `scatterAddBlockMatVecInner`, which takes the load, the step, the
offsets store and its link; its `withStorage` on the table of `map` applies one call, `scatterAddBlockMatVecArray`, at
each of the 9 pairs of storages. `scatterAddBlockMatVecArray` tests that the sizes fit a `USize` (`SegmentBlockFit`) and
runs the scatter kernel (`BlockScatterKernels.lean`), or the formula where they do not; on the stores of the two tables
the kernel is the formula (`getElem_blockScatterKernel`), so each level is the formula and `scatterAddBlockMatVec_eq`
holds. The test is before the call, so that `dst` is passed to the kernel on its last use and is updated in place when it
is exclusive (see `Tensor/Internal/Ragged/ScatterDispatch.lean`).

The shape reaches the loops as for `segmentGatherBlockMatVec`: `scatterAddBlockMatVec` is `@[inline]`, as is
`Ragged.scatterAddBlockMatVec` that calls it, so at a call with a literal shape the load and the step are built with the
literal and the inner dispatch and the kernel are specialised on them (erased proofs `hload`, `hstep` say what they are).
The formula is `@[nospecialize]`, as `segmentGatherBlockMatVecFormula`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] [Zero R] [Add R] [Mul R] {m n nSegments nValues nd : Nat}

/-- The meaning of `scatterAddBlockMatVec`: block `j` is `dst[j]` with the products `(transpose xs.values[k]).matVecMul
scale[s]` of the positions `k` of the segments `s` with `map.get k = j` added in increasing position. The cold branch of
the size rules and the fall back of the dispatch; `@[nospecialize]`, so that it stays one call in the callers into which
`scatterAddBlockMatVec` is inlined. -/
@[nospecialize] def scatterAddBlockMatVecFormula (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd)) : Tensor (SmallTensor R h(n)) (Fin nd) :=
  Tensor.ofFn fun j =>
    Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
      if map.get k = j then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale[s] else acc') dst[j]

/-- Block `j` of `scatterAddBlockMatVecFormula`. -/
theorem getElem_scatterAddBlockMatVecFormula (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd)) (j : Fin nd) :
    (scatterAddBlockMatVecFormula xs map scale dst)[j] =
      Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = j then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale[s] else acc') dst[j] :=
  Tensor.Lemmas.getElem_ofFn _ _

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The block scatter kernel on the stores `sp` of the table of `xs.offsets` and `sx` of the table of `map` (linked by
`hlx`), with the load and the step built by the caller (`hload`, `hstep`: they are those of `scale` and of the values of
`xs`), if the sizes fit a `USize`; the formula where they do not. -/
@[specialize] def scatterAddBlockMatVecArray (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd))
    (load : SegmentBlockFit nSegments nd nValues m n → (s : USize) → s.toNat < nSegments → SmallTensor R h(m))
    (step : SegmentBlockFit nSegments nd nValues m n → (k j : USize) → k.toNat < nValues → j.toNat < nd →
      SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nd * n → { y : Ks // ArrayType.size y = nd * n })
    (_hload : load = blockScatterLoad m n scale.data scale.size_data)
    (_hstep : step = blockScatterStep m n xs.values.data xs.values.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlx : Quot.mk _ (wrap sx hx) = map.table) : Tensor (SmallTensor R h(n)) (Fin nd) :=
  if hfit : SegmentBlockFit nSegments nd nValues m n then
    let y := blockScatterKernel hfit sp hp sx hx (toNat_uget_lt_of_entry_lt hlx map.bounded) load step
      dst.data dst.size_data
    ⟨y.1, y.2⟩
  else
    scatterAddBlockMatVecFormula xs map scale dst

/-- On the stores of the two tables, `scatterAddBlockMatVecArray` is the formula. -/
theorem scatterAddBlockMatVecArray_eq (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd))
    (load : SegmentBlockFit nSegments nd nValues m n → (s : USize) → s.toNat < nSegments → SmallTensor R h(m))
    (step : SegmentBlockFit nSegments nd nValues m n → (k j : USize) → k.toNat < nValues → j.toNat < nd →
      SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nd * n → { y : Ks // ArrayType.size y = nd * n })
    (hload : load = blockScatterLoad m n scale.data scale.size_data)
    (hstep : step = blockScatterStep m n xs.values.data xs.values.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table) (hlx : Quot.mk _ (wrap sx hx) = map.table) :
    scatterAddBlockMatVecArray xs map scale dst load step hload hstep sp hp sx hx hlx =
      scatterAddBlockMatVecFormula xs map scale dst := by
  subst hload hstep
  unfold scatterAddBlockMatVecArray
  split
  · rename_i hfit
    exact Tensor.Lemmas.ext fun j => by
      rw [getElem_blockScatterKernel hfit xs map sp hp sx hx hlp hlx _ scale dst rfl j,
        getElem_scatterAddBlockMatVecFormula]
  · rfl

/-- The dispatch on the storage of the table of `map`, on the store `sp` of the table of `xs.offsets` (linked by `hlp`)
and with the load and the step built by the caller: one `withStorage`, whose function is one call of
`scatterAddBlockMatVecArray`. -/
@[specialize] def scatterAddBlockMatVecInner (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd))
    (load : SegmentBlockFit nSegments nd nValues m n → (s : USize) → s.toNat < nSegments → SmallTensor R h(m))
    (step : SegmentBlockFit nSegments nd nValues m n → (k j : USize) → k.toNat < nValues → j.toNat < nd →
      SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nd * n → { y : Ks // ArrayType.size y = nd * n })
    (hload : load = blockScatterLoad m n scale.data scale.size_data)
    (hstep : step = blockScatterStep m n xs.values.data xs.values.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table) :
    Tensor (SmallTensor R h(n)) (Fin nd) :=
  withStorage map.table (fun _ => scatterAddBlockMatVecFormula xs map scale dst)
    (fun sx hx _ hlx => scatterAddBlockMatVecArray xs map scale dst load step hload hstep sp hp sx hx hlx)
    (fun sx hx _ hlx => scatterAddBlockMatVecArray_eq xs map scale dst load step hload hstep sp hp sx hx hlp hlx)

theorem scatterAddBlockMatVecInner_eq (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd))
    (load : SegmentBlockFit nSegments nd nValues m n → (s : USize) → s.toNat < nSegments → SmallTensor R h(m))
    (step : SegmentBlockFit nSegments nd nValues m n → (k j : USize) → k.toNat < nValues → j.toNat < nd →
      SmallTensor R h(m) → (out : Ks) → ArrayType.size out = nd * n → { y : Ks // ArrayType.size y = nd * n })
    (hload : load = blockScatterLoad m n scale.data scale.size_data)
    (hstep : step = blockScatterStep m n xs.values.data xs.values.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table) :
    scatterAddBlockMatVecInner xs map scale dst load step hload hstep sp hp hlp =
      scatterAddBlockMatVecFormula xs map scale dst :=
  withStorage_eq _ _ _ _

/-- `dst` with the small products `(SmallTensor.transpose xs.values[k]).matVecMul scale[s]` added at the block
`map.get k` for the segments `s` of `xs` in order and the positions `k` of each in order: the load and the block step
built here, at the shape of the caller, then one match on the storage of the table of the offsets, whose branch runs the
dispatch on the table of `map`. The function passed to `withStorage` is one call. -/
@[inline] def scatterAddBlockMatVec (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd)) : Tensor (SmallTensor R h(n)) (Fin nd) :=
  let load := blockScatterLoad m n (nd := nd) (nValues := nValues) scale.data scale.size_data
  let step := blockScatterStep m n (nSegments := nSegments) (nd := nd) xs.values.data xs.values.size_data
  withStorage xs.offsets.table (fun _ => scatterAddBlockMatVecFormula xs map scale dst)
    (fun sp hp _ hlp => scatterAddBlockMatVecInner xs map scale dst load step rfl rfl sp hp hlp)
    (fun sp hp _ hlp => scatterAddBlockMatVecInner_eq xs map scale dst load step rfl rfl sp hp hlp)

/-- `scatterAddBlockMatVec` is its formula. -/
theorem scatterAddBlockMatVec_eq (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd)) :
    scatterAddBlockMatVec xs map scale dst = scatterAddBlockMatVecFormula xs map scale dst := by
  simp only [scatterAddBlockMatVec]
  exact withStorage_eq _ _ _ fun sp hp _ hlp => scatterAddBlockMatVecInner_eq xs map scale dst _ _ rfl rfl sp hp hlp

/-- Block `j` of `scatterAddBlockMatVec`: the fold over the segments of the additions at the positions with entry `j`,
from `dst[j]`. -/
theorem getElem_scatterAddBlockMatVec (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nd) (scale : Tensor (SmallTensor R h(m)) (Fin nSegments))
    (dst : Tensor (SmallTensor R h(n)) (Fin nd)) (j : Fin nd) :
    (scatterAddBlockMatVec xs map scale dst)[j] =
      Fin.foldl nSegments (fun acc s => xs.offsets.foldSegment s acc fun acc' k =>
        if map.get k = j then acc' + (SmallTensor.transpose xs.values[k]).matVecMul scale[s] else acc') dst[j] := by
  rw [scatterAddBlockMatVec_eq, getElem_scatterAddBlockMatVecFormula]

end Tensor.Ragged.Internal

end NumLean
