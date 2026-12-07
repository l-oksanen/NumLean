/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Lookup
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Tensor.Internal.Ragged.ScatterKernelsSpec

/-!
# `Tensor.Ragged.Internal.scatterAddScaled`: the dispatch of the kernel

`scatterAddScaled offsets values map scale dst` is `dst` with, for the segments `s` of `offsets` in order and the
positions `k` of each in order, `values[k] * scale[s]` added at the entry `map.get k`. `Ragged.scatterAddScaled`
(`Tensor/Indirect.lean`) is one call of it, on the offsets and the values of the ragged tensor. Its meaning is the cold
formula `scatterAddScaledFormula` (at each entry `i`, the fold over the segments of `offsets.foldSegment` of the
additions at the positions `k` with `map.get k = i`, from `dst[i]`), and its code is the two-input form of the template
of `Storage/Internal/IndexArray/WithStorage.lean` (`Tensor.Offsets.Internal.positions`):

* the outer `withStorage` on the table of the offsets applies one call, `scatterAddScaledInner`, which takes the store
  of the offsets and its link; its `withStorage` on the table of `map` applies one call, `scatterAddScaledArray`, at each
  of the 9 pairs of storages. The size rule of each table (`nSegments + 1` for the offsets, `nValues` for the map) is
  that of `withStorage`;
* `scatterAddScaledArray` tests that the sizes fit a `USize` (`SegmentFit`: the offsets, the values and `dst`) and runs
  the kernel (`ScatterKernels.lean`), or the formula where they do not:
  `if hfit : SegmentFit … then scatterAddScaledKernel hfit … else scatterAddScaledFormula …`. The test is before the
  call, so that `dst` is passed to the kernel on its last use and is updated in place when it is exclusive (a kernel
  that returned `none` would leave the caller holding `dst` for its fallback). The bound of the entries of the table
  that the kernel needs comes from `map.bounded` through the link of the store, so no proof by assumption is used. On
  the stores of the two tables the kernel is the formula (`getElem_scatterAddScaledKernel`), so each level is the formula (`scatterAddScaledArray_eq`, `scatterAddScaledInner_eq`, by `withStorage_eq`) and
  `scatterAddScaled_eq` holds.

The value is on the left of the product, `values[k] * scale[s]`: the order of the compressed products, whatever the
side of the matrix.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Add R] [Mul R]
  {nSegments nValues n : Nat}

/-- The meaning of `scatterAddScaled`: entry `i` is `dst[i]` with `values[k] * scale[s]` added at the positions `k` of
the segments `s` with `map.get k = i`, in increasing position. Built from `ArrayType.ofFn` directly, so that its cold
copy has no closure of a tensor structure. The cold branch of the size rules and the fallback of the kernel. -/
@[noinline] def scatterAddScaledFormula (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) :
    Tensor R (Fin n) :=
  ⟨ArrayType.ofFn n fun i => Fin.foldl nSegments (fun acc s => offsets.foldSegment s acc fun acc' k =>
      if map.get k = i then acc' + values[k] * scale[s] else acc') dst[i],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `i` of `scatterAddScaledFormula`. -/
theorem getElem_scatterAddScaledFormula (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) (i : Fin n) :
    (scatterAddScaledFormula offsets values map scale dst)[i] =
      Fin.foldl nSegments (fun acc s => offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then acc' + values[k] * scale[s] else acc') dst[i] := by
  rw [Tensor.Lemmas.getElem_eq_get_data _ i
    (by rw [(scatterAddScaledFormula offsets values map scale dst).size_data, Nat.mul_one]; exact i.2)]
  simp only [scatterAddScaledFormula, ArrayType.get_ofFn]

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The kernel on the store `sp` of the table of `offsets` and the store `sx` of the table of `map` (linked by
`hlx`) if the sizes fit a `USize`; the formula where they do not. -/
@[specialize] def scatterAddScaledArray (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlx : Quot.mk _ (wrap sx hx) = map.table) : Tensor R (Fin n) :=
  if hfit : SegmentFit nSegments n nValues then
    scatterAddScaledKernel hfit sp hp sx hx (toNat_uget_lt_of_entry_lt hlx map.bounded) values scale dst
  else
    scatterAddScaledFormula offsets values map scale dst

/-- On the stores of the two tables, `scatterAddScaledArray` is the formula. -/
theorem scatterAddScaledArray_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = offsets.table) (hlx : Quot.mk _ (wrap sx hx) = map.table) :
    scatterAddScaledArray offsets values map scale dst sp hp sx hx hlx =
      scatterAddScaledFormula offsets values map scale dst := by
  unfold scatterAddScaledArray
  split
  · rename_i hfit
    exact Tensor.Lemmas.ext fun i => by
      rw [getElem_scatterAddScaledKernel hfit offsets values map sp hp sx hx hlp hlx _ scale dst i,
        getElem_scatterAddScaledFormula]
  · rfl

/-- The dispatch on the storage of the table of `map`, on the store `sp` of the table of `offsets` (linked by `hlp`):
one `withStorage`, whose function is one call of `scatterAddScaledArray`. -/
@[specialize] def scatterAddScaledInner (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) (sp : Store ι)
    (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = offsets.table) : Tensor R (Fin n) :=
  withStorage map.table (fun _ => scatterAddScaledFormula offsets values map scale dst)
    (fun sx hx _ hlx => scatterAddScaledArray offsets values map scale dst sp hp sx hx hlx)
    (fun sx hx _ hlx => scatterAddScaledArray_eq offsets values map scale dst sp hp sx hx hlp hlx)

theorem scatterAddScaledInner_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) (sp : Store ι)
    (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = offsets.table) :
    scatterAddScaledInner offsets values map scale dst sp hp hlp =
      scatterAddScaledFormula offsets values map scale dst :=
  withStorage_eq _ _ _ _

/-- `dst` with `values[k] * scale[s]` added at the entry `map.get k`, for the segments `s` of `offsets` in order and
the positions `k` of each in order: one match on the storage of the table of the offsets, whose branch runs the
dispatch on the table of `map`. The function passed to `withStorage` is one call. -/
@[inline] def scatterAddScaled (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) :
    Tensor R (Fin n) :=
  withStorage offsets.table (fun _ => scatterAddScaledFormula offsets values map scale dst)
    (fun sp hp _ hlp => scatterAddScaledInner offsets values map scale dst sp hp hlp)
    (fun sp hp _ hlp => scatterAddScaledInner_eq offsets values map scale dst sp hp hlp)

/-- `scatterAddScaled` is its formula. -/
theorem scatterAddScaled_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) :
    scatterAddScaled offsets values map scale dst = scatterAddScaledFormula offsets values map scale dst :=
  withStorage_eq _ _ _ _

/-- Entry `i` of `scatterAddScaled`: the fold over the segments of the additions at the positions with entry `i`,
from `dst[i]`. -/
theorem getElem_scatterAddScaled (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin nSegments)) (dst : Tensor R (Fin n)) (i : Fin n) :
    (scatterAddScaled offsets values map scale dst)[i] =
      Fin.foldl nSegments (fun acc s => offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then acc' + values[k] * scale[s] else acc') dst[i] := by
  rw [scatterAddScaled_eq, getElem_scatterAddScaledFormula]

end Tensor.Ragged.Internal

end NumLean
