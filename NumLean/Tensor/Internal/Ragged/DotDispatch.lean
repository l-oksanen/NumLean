/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Lookup
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Tensor.Internal.Ragged.DotKernelsSpec

/-!
# `Tensor.Ragged.Internal.segmentGatherDot`: the dispatch of the kernel

`segmentGatherDot offsets values map x` is the tensor whose entry `s` adds `values[k] * x[map.get k]` over the
positions `k` of the segment `s` of `offsets`, in increasing position, from `0`. `Ragged.segmentGatherDot`
(`Tensor/Indirect.lean`) is one call of it, on the offsets and the values of the ragged tensor. Its meaning is the cold
formula `segmentGatherDotFormula` (`offsets.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k]` at each
`s`), and its code is the two-input form of the template of `Storage/Internal/IndexArray/WithStorage.lean`
(`Tensor.Offsets.Internal.positions`):

* the outer `withStorage` on the table of the offsets applies one call, `segmentGatherDotInner`, which takes the
  store of the offsets and its link; its `withStorage` on the table of `map` applies one call,
  `segmentGatherDotArray`, at each of the 9 pairs of storages. The size rule of each table (`nSegments + 1` for the
  offsets, `nValues` for the map) is that of `withStorage`;
* `segmentGatherDotArray` runs the kernel (`DotKernels.lean`) and falls back to the formula where it gives `none`
  (the offsets, the values or `x` do not fit a `USize`):
  `match segmentGatherDotKernel … with | some y => y | none => segmentGatherDotFormula …`. The bound of the entries
  of the table that the kernel needs comes from `map.bounded` through the link of the store, so no proof by
  assumption is used. On the stores of the two tables its `some` result is the formula
  (`getElem_segmentGatherDotKernel`), so each level is the formula (`segmentGatherDotArray_eq`,
  `segmentGatherDotInner_eq`, by `withStorage_eq`) and `segmentGatherDot_eq` holds.

The value is on the left of the product, `values[k] * x[·]`: the order of the compressed products, whatever the side
of the matrix (one multiplication order for all of them, so that one kernel serves them).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Zero R] [Add R] [Mul R]
  {nSegments nValues n : Nat}

/-- The meaning of `segmentGatherDot`: entry `s` is `offsets.foldSegment s 0 fun acc k => acc + values[k] *
x[map.get k]`. Built from `ArrayType.ofFn` directly, so that its cold copy has no closure of a tensor structure. The
cold branch of the size rules and the fallback of the kernel. -/
@[noinline] def segmentGatherDotFormula (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) : Tensor R (Fin nSegments) :=
  ⟨ArrayType.ofFn nSegments fun s => offsets.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `s` of `segmentGatherDotFormula`. -/
theorem getElem_segmentGatherDotFormula (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) (s : Fin nSegments) :
    (segmentGatherDotFormula offsets values map x)[s] =
      offsets.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k] := by
  rw [Tensor.Lemmas.getElem_eq_get_data _ s
    (by rw [(segmentGatherDotFormula offsets values map x).size_data, Nat.mul_one]; exact s.2)]
  simp only [segmentGatherDotFormula, ArrayType.get_ofFn]

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The kernel on the store `sp` of the table of `offsets` and the store `sx` of the table of `map` (linked by
`hlx`); the formula where the kernel gives `none`. -/
@[specialize] def segmentGatherDotArray (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) (sp : Store ι) (hp : size sp = nSegments + 1)
    (sx : Store κ) (hx : size sx = nValues) (hlx : Quot.mk _ (wrap sx hx) = map.table) :
    Tensor R (Fin nSegments) :=
  match segmentGatherDotKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx map.bounded) values x with
  | some y => y
  | none => segmentGatherDotFormula offsets values map x

/-- On the stores of the two tables, `segmentGatherDotArray` is the formula. -/
theorem segmentGatherDotArray_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) (sp : Store ι) (hp : size sp = nSegments + 1)
    (sx : Store κ) (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = offsets.table)
    (hlx : Quot.mk _ (wrap sx hx) = map.table) :
    segmentGatherDotArray offsets values map x sp hp sx hx hlx = segmentGatherDotFormula offsets values map x := by
  unfold segmentGatherDotArray
  split
  · rename_i y hy
    exact Tensor.Lemmas.ext fun s => by
      rw [getElem_segmentGatherDotKernel offsets values map sp hp sx hx hlp hlx _ x hy s,
        getElem_segmentGatherDotFormula]
  · rfl

/-- The dispatch on the storage of the table of `map`, on the store `sp` of the table of `offsets` (linked by
`hlp`): one `withStorage`, whose function is one call of `segmentGatherDotArray`. -/
@[specialize] def segmentGatherDotInner (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) (sp : Store ι) (hp : size sp = nSegments + 1)
    (hlp : Quot.mk _ (wrap sp hp) = offsets.table) : Tensor R (Fin nSegments) :=
  withStorage map.table (fun _ => segmentGatherDotFormula offsets values map x)
    (fun sx hx _ hlx => segmentGatherDotArray offsets values map x sp hp sx hx hlx)
    (fun sx hx _ hlx => segmentGatherDotArray_eq offsets values map x sp hp sx hx hlp hlx)

theorem segmentGatherDotInner_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) (sp : Store ι) (hp : size sp = nSegments + 1)
    (hlp : Quot.mk _ (wrap sp hp) = offsets.table) :
    segmentGatherDotInner offsets values map x sp hp hlp = segmentGatherDotFormula offsets values map x :=
  withStorage_eq _ _ _ _

/-- The tensor whose entry `s` adds `values[k] * x[map.get k]` over the positions `k` of the segment `s` of
`offsets`, in increasing position, from `0`: one match on the storage of the table of the offsets, whose branch runs
the dispatch on the table of `map`. The function passed to `withStorage` is one call. -/
@[inline] def segmentGatherDot (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) : Tensor R (Fin nSegments) :=
  withStorage offsets.table (fun _ => segmentGatherDotFormula offsets values map x)
    (fun sp hp _ hlp => segmentGatherDotInner offsets values map x sp hp hlp)
    (fun sp hp _ hlp => segmentGatherDotInner_eq offsets values map x sp hp hlp)

/-- `segmentGatherDot` is its formula. -/
theorem segmentGatherDot_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) :
    segmentGatherDot offsets values map x = segmentGatherDotFormula offsets values map x :=
  withStorage_eq _ _ _ _

/-- Entry `s` of `segmentGatherDot`: the fold over the segment `s`. -/
theorem getElem_segmentGatherDot (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (x : Tensor R (Fin n)) (s : Fin nSegments) :
    (segmentGatherDot offsets values map x)[s] =
      offsets.foldSegment s 0 fun acc k => acc + values[k] * x[map.get k] := by
  rw [segmentGatherDot_eq, getElem_segmentGatherDotFormula]

end Tensor.Ragged.Internal

end NumLean
