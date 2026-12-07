/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.SmallTensor.Internal.Ragged.BlockKernelsSpec

/-!
# `Tensor.Ragged.Internal.segmentGatherBlockMatVec`: the dispatch of the block kernel

`segmentGatherBlockMatVec xs map x` is the tensor whose block `s` adds the small products
`xs.values[k].matVecMul x[map.get k]` over the positions `k` of the segment `s` of `xs`, in increasing position, from
`0`. `Ragged.segmentGatherBlockMatVec` (`SmallTensor/Ragged.lean`) is one call of it. Its meaning is the cold formula
`segmentGatherBlockMatVecFormula` (`xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k]`
at each `s`), and its code is the two-input form of the template of `Storage/Internal/IndexArray/WithStorage.lean`, as
for the segmented reduction with scalar values (`Tensor/Internal/Ragged/DotDispatch.lean`):

* `segmentGatherBlockMatVec` builds the block step `blockStep m n xs.values.data x.data` and applies `withStorage` to
  the table of the offsets, whose function is one call, `segmentGatherBlockMatVecInner`, which takes the step, the
  store of the offsets and its link; its `withStorage` on the table of `map` applies one call,
  `segmentGatherBlockMatVecArray`, at each of the 9 pairs of storages;
* `segmentGatherBlockMatVecArray` runs the kernel (`BlockKernels.lean`) with the step and falls back to the formula
  where it gives `none` (a size does not fit a `USize`). The bound of the entries of the table comes from
  `map.bounded` through the link of the store. On the stores of the two tables its `some` result is the formula
  (`getElem_segmentGatherBlockMatVecKernel`), so each level is the formula and `segmentGatherBlockMatVec_eq` holds.

## The shape reaches the loops

The shape `(m, n)` is a `Nat`, which the specialiser does not specialise on, so the kernel and its loops take the
block step as an argument (`BlockKernels.lean`). `segmentGatherBlockMatVec` is `@[inline]`, as is
`Ragged.segmentGatherBlockMatVec` that calls it: at a call with a literal shape the step is built with the literal,
the inner dispatch and the kernel are specialised on it (an erased proof `hstep` says that it is
`blockStep m n xs.values.data x.data`), and the small tensors of the step fold to straight-line scalar code at a
covered shape. The formula is `@[nospecialize]`: it stays one call in the inlined caller, and is not compiled again at
each scalar (at a concrete scalar its generic shape would be the dispatch over every covered shape).
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open NumLean.Tensor.Lemmas NumLean.FinHTuple.Lemmas

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {Ks : Type} [ArrayType Ks R]
  [HasDefaultFlatRepr R Ks] [Zero R] [Add R] [Mul R] {m n nSegments nValues nx : Nat}

/-- The meaning of `segmentGatherBlockMatVec`: block `s` is
`xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k]`. The cold branch of the size rules
and the fall back of the kernel; `@[nospecialize]`, so that it stays one call in the callers into which
`segmentGatherBlockMatVec` is inlined. -/
@[nospecialize] def segmentGatherBlockMatVecFormula (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx)) :
    Tensor (SmallTensor R h(m)) (Fin nSegments) :=
  Tensor.ofFn fun s => xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k]

/-- Block `s` of `segmentGatherBlockMatVecFormula`. -/
theorem getElem_segmentGatherBlockMatVecFormula (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx)) (s : Fin nSegments) :
    (segmentGatherBlockMatVecFormula xs map x)[s] =
      xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k] :=
  Tensor.Lemmas.getElem_ofFn _ _

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The kernel on the store `sp` of the table of `xs.offsets` and the store `sx` of the table of `map` (linked by
`hlx`), with the block step `step` built by the caller (`hstep`: it is the step of the values of `xs` and of `x`);
the formula where the kernel gives `none`. -/
@[specialize] def segmentGatherBlockMatVecArray (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx))
    (step : SegmentBlockFit nSegments nx nValues m n → (k j o : USize) → k.toNat < nValues →
      j.toNat < nx → o.toNat < nSegments → (out : Ks) → ArrayType.size out = nSegments * m →
      { y : Ks // ArrayType.size y = nSegments * m })
    (_hstep : step = blockStep m n xs.values.data x.data xs.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlx : Quot.mk _ (wrap sx hx) = map.table) : Tensor (SmallTensor R h(m)) (Fin nSegments) :=
  match segmentGatherBlockMatVecKernel m n sp hp sx hx (toNat_uget_lt_of_entry_lt hlx map.bounded) step with
  | some y => ⟨y.1, y.2⟩
  | none => segmentGatherBlockMatVecFormula xs map x

/-- On the stores of the two tables, `segmentGatherBlockMatVecArray` is the formula. -/
theorem segmentGatherBlockMatVecArray_eq (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx))
    (step : SegmentBlockFit nSegments nx nValues m n → (k j o : USize) → k.toNat < nValues →
      j.toNat < nx → o.toNat < nSegments → (out : Ks) → ArrayType.size out = nSegments * m →
      { y : Ks // ArrayType.size y = nSegments * m })
    (hstep : step = blockStep m n xs.values.data x.data xs.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table) (hlx : Quot.mk _ (wrap sx hx) = map.table) :
    segmentGatherBlockMatVecArray xs map x step hstep sp hp sx hx hlx =
      segmentGatherBlockMatVecFormula xs map x := by
  subst hstep
  unfold segmentGatherBlockMatVecArray
  split
  · rename_i y hy
    exact Tensor.Lemmas.ext fun s => by
      rw [getElem_segmentGatherBlockMatVecKernel xs map sp hp sx hx hlp hlx _ x hy s,
        getElem_segmentGatherBlockMatVecFormula]
  · rfl

/-- The dispatch on the storage of the table of `map`, on the store `sp` of the table of `xs.offsets` (linked by
`hlp`) and with the step `step` built by the caller: one `withStorage`, whose function is one call of
`segmentGatherBlockMatVecArray`. -/
@[specialize] def segmentGatherBlockMatVecInner (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx))
    (step : SegmentBlockFit nSegments nx nValues m n → (k j o : USize) → k.toNat < nValues →
      j.toNat < nx → o.toNat < nSegments → (out : Ks) → ArrayType.size out = nSegments * m →
      { y : Ks // ArrayType.size y = nSegments * m })
    (hstep : step = blockStep m n xs.values.data x.data xs.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table) :
    Tensor (SmallTensor R h(m)) (Fin nSegments) :=
  withStorage map.table (fun _ => segmentGatherBlockMatVecFormula xs map x)
    (fun sx hx _ hlx => segmentGatherBlockMatVecArray xs map x step hstep sp hp sx hx hlx)
    (fun sx hx _ hlx => segmentGatherBlockMatVecArray_eq xs map x step hstep sp hp sx hx hlp hlx)

theorem segmentGatherBlockMatVecInner_eq (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx))
    (step : SegmentBlockFit nSegments nx nValues m n → (k j o : USize) → k.toNat < nValues →
      j.toNat < nx → o.toNat < nSegments → (out : Ks) → ArrayType.size out = nSegments * m →
      { y : Ks // ArrayType.size y = nSegments * m })
    (hstep : step = blockStep m n xs.values.data x.data xs.values.size_data x.size_data)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = xs.offsets.table) :
    segmentGatherBlockMatVecInner xs map x step hstep sp hp hlp = segmentGatherBlockMatVecFormula xs map x :=
  withStorage_eq _ _ _ _

/-- The tensor whose block `s` adds the small products `xs.values[k].matVecMul x[map.get k]` over the positions `k` of
the segment `s` of `xs`, in increasing position, from `0`: the block step built here, at the shape of the caller,
then one match on the storage of the table of the offsets, whose branch runs the dispatch on the table of `map`. The
function passed to `withStorage` is one call. -/
@[inline] def segmentGatherBlockMatVec (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx)) :
    Tensor (SmallTensor R h(m)) (Fin nSegments) :=
  let step := blockStep m n (nSegments := nSegments) xs.values.data x.data xs.values.size_data x.size_data
  withStorage xs.offsets.table (fun _ => segmentGatherBlockMatVecFormula xs map x)
    (fun sp hp _ hlp => segmentGatherBlockMatVecInner xs map x step rfl sp hp hlp)
    (fun sp hp _ hlp => segmentGatherBlockMatVecInner_eq xs map x step rfl sp hp hlp)

/-- `segmentGatherBlockMatVec` is its formula. -/
theorem segmentGatherBlockMatVec_eq (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx)) :
    segmentGatherBlockMatVec xs map x = segmentGatherBlockMatVecFormula xs map x := by
  simp only [segmentGatherBlockMatVec]
  exact withStorage_eq _ _ _ fun sp hp _ hlp => segmentGatherBlockMatVecInner_eq xs map x _ rfl sp hp hlp

/-- Block `s` of `segmentGatherBlockMatVec`: the fold over the segment `s`. -/
theorem getElem_segmentGatherBlockMatVec (xs : Ragged (SmallTensor R h(m, n)) nSegments nValues)
    (map : LookupMap nValues nx) (x : Tensor (SmallTensor R h(n)) (Fin nx)) (s : Fin nSegments) :
    (segmentGatherBlockMatVec xs map x)[s] =
      xs.offsets.foldSegment s 0 fun acc k => acc + xs.values[k].matVecMul x[map.get k] := by
  rw [segmentGatherBlockMatVec_eq, getElem_segmentGatherBlockMatVecFormula]

end Tensor.Ragged.Internal

end NumLean
