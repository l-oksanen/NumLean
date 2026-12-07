/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Lookup
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Tensor.Internal.Ragged.RowsKernelsSpec

/-!
# `Tensor.Ragged.Internal.segmentGatherRowsDot` and `scatterAddScaledRows`: the dispatch of the row-block kernels

`segmentGatherRowsDot offsets values map B` is the flat row-major matrix whose entry `(s, l)`, at `s * w + l`, adds
`values[k] * B[map.get k, l]` over the positions `k` of the segment `s` of `offsets`, in increasing position, from `0`.
`scatterAddScaledRows offsets values map scale dst` is `dst` with `values[k] * scale[s, l]` added at the entry
`(map.get k, l)` for the segments `s` in order and the positions `k` of each in order. `Ragged.segmentGatherRowsDot` and
`Ragged.scatterAddScaledRows` (`Tensor/Indirect.lean`) are one call of them, on the offsets and the values of the ragged
tensor and the dense operands read as `Tensor R (Fin (n * w))` (`Tensor.reindex`, no copy). Their meanings are the cold
formulas `segmentGatherRowsDotFormula` (the `foldSegment` of `getElem_segmentGatherRowsKernel`) and
`scatterAddScaledRowsFormula` (the fold of `getElem_scatterAddScaledRowsKernel`), built from `ArrayType.ofFn` over the flat
position `q` with `Fin.divNat` and `Fin.modNat`. The code is the two-input form of the template of
`Storage/Internal/IndexArray/WithStorage.lean`, as `segmentGatherDot` (`DotDispatch.lean`): the outer `withStorage` on the
table of the offsets applies one call (`…Inner`), whose `withStorage` on the table of `map` applies one call (`…Array`).

* `segmentGatherRowsDotArray` runs the kernel and falls back to the formula where it gives `none`; the `some` case is
  the specification (`RowsKernelsSpec.lean`);
* `scatterAddScaledRowsArray` tests that the sizes fit a `USize` (`SegmentRowsFit`) and runs the kernel, or the formula
  where they do not: the test is before the call, so that `dst` is passed to the kernel on its last use and is updated in
  place when it is exclusive (see `ScatterDispatch.lean`).
-/

@[expose] public section

namespace NumLean

namespace Tensor.Ragged.Internal

open IndexInteger IndexArray.Internal

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [Add R] [Mul R]
  {nSegments nValues n w : Nat}

/-- Every position of a flat matrix of `a` rows and `m` columns is `o * m + l`. -/
theorem exists_mul_add_of_fin {a m : Nat} (q : Fin (a * m)) :
    ∃ (o : Fin a) (l : Fin m), q = ⟨o.1 * m + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ :=
  ⟨q.divNat, q.modNat, Fin.ext (by
    show q.1 = q.divNat.1 * m + q.modNat.1
    rw [Fin.coe_divNat, Fin.coe_modNat]
    exact (Nat.div_add_mod' q.1 m).symm)⟩

/-- The flat position `o * m + l` has the row `o` and the column `l`. -/
theorem divNat_modNat_mul_add {a m : Nat} (o : Fin a) (l : Fin m) :
    (⟨o.1 * m + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (a * m)).divNat = o ∧
      (⟨o.1 * m + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right o.2 l.2⟩ : Fin (a * m)).modNat.1 = l.1 := by
  have hl := l.2
  have hpos : 0 < m := Nat.lt_of_le_of_lt (Nat.zero_le _) hl
  refine ⟨Fin.ext ?_, ?_⟩
  · rw [Fin.coe_divNat]
    show (o.1 * m + l.1) / m = o.1
    rw [Nat.mul_comm o.1, Nat.mul_add_div hpos, Nat.div_eq_of_lt hl, Nat.add_zero]
  · rw [Fin.coe_modNat]
    exact Nat.mul_add_mod_of_lt hl

section Gather

variable [Zero R]

/-- The meaning of `segmentGatherRowsDot`: the entry at the flat position `q` is the fold over the segment `q / w` of
`acc + values[k] * B[map.get k * w + q % w]`. Built from `ArrayType.ofFn` directly. The cold branch of the size rules
and the fallback of the kernel. -/
@[noinline] def segmentGatherRowsDotFormula (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) :
    Tensor R (Fin (nSegments * w)) :=
  ⟨ArrayType.ofFn (nSegments * w) fun q =>
      offsets.foldSegment q.divNat 0 fun acc k =>
        acc + values[k] * B[(⟨(map.get k).1 * w + q.modNat.1,
          Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get k).2 q.modNat.2⟩ : Fin (n * w))],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `(s, l)` of `segmentGatherRowsDotFormula`. -/
theorem getElem_segmentGatherRowsDotFormula (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (B : Tensor R (Fin (n * w)))
    (s : Fin nSegments) (l : Fin w) :
    (segmentGatherRowsDotFormula offsets values map B)[(⟨s.1 * w + l.1,
        Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2⟩ : Fin (nSegments * w))] =
      offsets.foldSegment s 0 fun acc k =>
        acc + values[k] * B[(⟨(map.get k).1 * w + l.1,
          Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get k).2 l.2⟩ : Fin (n * w))] := by
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    rw [(segmentGatherRowsDotFormula offsets values map B).size_data, Nat.mul_one]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2)]
  simp only [segmentGatherRowsDotFormula, ArrayType.get_ofFn]
  obtain ⟨hd, hm⟩ := divNat_modNat_mul_add s l
  rw [hd]
  congr 1
  funext acc k
  congr 2
  exact congrArg (fun z => B[z]) (Fin.ext (by simp only [hm]))

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The gather kernel on the store `sp` of the table of `offsets` and the store `sx` of the table of `map` (linked by
`hlx`); the formula where the kernel gives `none`. -/
@[specialize] def segmentGatherRowsDotArray (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) (sp : Store ι)
    (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlx : Quot.mk _ (wrap sx hx) = map.table) : Tensor R (Fin (nSegments * w)) :=
  match segmentGatherRowsKernel sp hp sx hx (toNat_uget_lt_of_entry_lt hlx map.bounded) values B with
  | some y => y
  | none => segmentGatherRowsDotFormula offsets values map B

/-- On the stores of the two tables, `segmentGatherRowsDotArray` is the formula. -/
theorem segmentGatherRowsDotArray_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) (sp : Store ι) (hp : size sp = nSegments + 1)
    (sx : Store κ) (hx : size sx = nValues) (hlp : Quot.mk _ (wrap sp hp) = offsets.table)
    (hlx : Quot.mk _ (wrap sx hx) = map.table) :
    segmentGatherRowsDotArray offsets values map B sp hp sx hx hlx =
      segmentGatherRowsDotFormula offsets values map B := by
  unfold segmentGatherRowsDotArray
  split
  · rename_i y hy
    refine Tensor.Lemmas.ext fun q => ?_
    obtain ⟨s, l, rfl⟩ := exists_mul_add_of_fin q
    rw [getElem_segmentGatherRowsKernel offsets values map sp hp sx hx hlp hlx _ B hy s l,
      getElem_segmentGatherRowsDotFormula]
  · rfl

/-- The dispatch on the storage of the table of `map`, on the store `sp` of the table of `offsets` (linked by `hlp`):
one `withStorage`, whose function is one call of `segmentGatherRowsDotArray`. -/
@[specialize] def segmentGatherRowsDotInner (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) (sp : Store ι)
    (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = offsets.table) :
    Tensor R (Fin (nSegments * w)) :=
  withStorage map.table (fun _ => segmentGatherRowsDotFormula offsets values map B)
    (fun sx hx _ hlx => segmentGatherRowsDotArray offsets values map B sp hp sx hx hlx)
    (fun sx hx _ hlx => segmentGatherRowsDotArray_eq offsets values map B sp hp sx hx hlp hlx)

theorem segmentGatherRowsDotInner_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) (sp : Store ι) (hp : size sp = nSegments + 1)
    (hlp : Quot.mk _ (wrap sp hp) = offsets.table) :
    segmentGatherRowsDotInner offsets values map B sp hp hlp =
      segmentGatherRowsDotFormula offsets values map B :=
  withStorage_eq _ _ _ _

/-- The flat matrix whose entry `(s, l)` adds `values[k] * B[map.get k, l]` over the positions `k` of the segment `s`
of `offsets`, in increasing position, from `0`: one match on the storage of the table of the offsets, whose branch runs
the dispatch on the table of `map`. The function passed to `withStorage` is one call. -/
@[inline] def segmentGatherRowsDot (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) : Tensor R (Fin (nSegments * w)) :=
  withStorage offsets.table (fun _ => segmentGatherRowsDotFormula offsets values map B)
    (fun sp hp _ hlp => segmentGatherRowsDotInner offsets values map B sp hp hlp)
    (fun sp hp _ hlp => segmentGatherRowsDotInner_eq offsets values map B sp hp hlp)

/-- `segmentGatherRowsDot` is its formula. -/
theorem segmentGatherRowsDot_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) :
    segmentGatherRowsDot offsets values map B = segmentGatherRowsDotFormula offsets values map B :=
  withStorage_eq _ _ _ _

/-- Entry `(s, l)` of `segmentGatherRowsDot`: the fold over the segment `s`. -/
theorem getElem_segmentGatherRowsDot (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (B : Tensor R (Fin (n * w))) (s : Fin nSegments) (l : Fin w) :
    (segmentGatherRowsDot offsets values map B)[(⟨s.1 * w + l.1,
        Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2⟩ : Fin (nSegments * w))] =
      offsets.foldSegment s 0 fun acc k =>
        acc + values[k] * B[(⟨(map.get k).1 * w + l.1,
          Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get k).2 l.2⟩ : Fin (n * w))] := by
  rw [segmentGatherRowsDot_eq, getElem_segmentGatherRowsDotFormula]

end Gather

/-- The meaning of `scatterAddScaledRows`: the entry at the flat position `q` is `dst[q]` with the products
`values[k] * scale[s * w + q % w]` of the positions `k` of the segments `s` with `map.get k = q / w` added in increasing
position. Built from `ArrayType.ofFn` directly. The cold branch of the size rules and the fallback of the dispatch. -/
@[noinline] def scatterAddScaledRowsFormula (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w)))
    (dst : Tensor R (Fin (n * w))) : Tensor R (Fin (n * w)) :=
  ⟨ArrayType.ofFn (n * w) fun q =>
      Fin.foldl nSegments (fun acc s => offsets.foldSegment s acc fun acc' k =>
        if map.get k = q.divNat then
          acc' + values[k] * scale[(⟨s.1 * w + q.modNat.1,
            Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 q.modNat.2⟩ : Fin (nSegments * w))]
        else acc') dst[q],
    by rw [ArrayType.size_ofFn, Nat.mul_one]⟩

/-- Entry `(i, l)` of `scatterAddScaledRowsFormula`. -/
theorem getElem_scatterAddScaledRowsFormula (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w)))
    (dst : Tensor R (Fin (n * w))) (i : Fin n) (l : Fin w) :
    (scatterAddScaledRowsFormula offsets values map scale dst)[(⟨i.1 * w + l.1,
        Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w))] =
      Fin.foldl nSegments (fun acc s => offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then
          acc' + values[k] * scale[(⟨s.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2⟩ :
            Fin (nSegments * w))]
        else acc')
        dst[(⟨i.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w))] := by
  rw [Tensor.Lemmas.getElem_eq_get_data _ _ (by
    rw [(scatterAddScaledRowsFormula offsets values map scale dst).size_data, Nat.mul_one]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2)]
  simp only [scatterAddScaledRowsFormula, ArrayType.get_ofFn]
  obtain ⟨hd, hm⟩ := divNat_modNat_mul_add i l
  simp only [hd, hm]

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The kernel on the store `sp` of the table of `offsets` and the store `sx` of the table of `map` (linked by `hlx`) if
the sizes fit a `USize`; the formula where they do not. -/
@[specialize] def scatterAddScaledRowsArray (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w)))
    (dst : Tensor R (Fin (n * w))) (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ)
    (hx : size sx = nValues) (hlx : Quot.mk _ (wrap sx hx) = map.table) : Tensor R (Fin (n * w)) :=
  if hfit : SegmentRowsFit nSegments n w nValues then
    scatterAddScaledRowsKernel hfit sp hp sx hx (toNat_uget_lt_of_entry_lt hlx map.bounded) values scale dst
  else
    scatterAddScaledRowsFormula offsets values map scale dst

/-- On the stores of the two tables, `scatterAddScaledRowsArray` is the formula. -/
theorem scatterAddScaledRowsArray_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w))) (dst : Tensor R (Fin (n * w)))
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = offsets.table) (hlx : Quot.mk _ (wrap sx hx) = map.table) :
    scatterAddScaledRowsArray offsets values map scale dst sp hp sx hx hlx =
      scatterAddScaledRowsFormula offsets values map scale dst := by
  unfold scatterAddScaledRowsArray
  split
  · rename_i hfit
    refine Tensor.Lemmas.ext fun q => ?_
    obtain ⟨i, l, rfl⟩ := exists_mul_add_of_fin q
    rw [getElem_scatterAddScaledRowsKernel hfit offsets values map sp hp sx hx hlp hlx _ scale dst i l,
      getElem_scatterAddScaledRowsFormula]
  · rfl

/-- The dispatch on the storage of the table of `map`, on the store `sp` of the table of `offsets` (linked by `hlp`):
one `withStorage`, whose function is one call of `scatterAddScaledRowsArray`. -/
@[specialize] def scatterAddScaledRowsInner (offsets : Offsets nSegments nValues)
    (values : Tensor R (Fin nValues)) (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w)))
    (dst : Tensor R (Fin (n * w))) (sp : Store ι) (hp : size sp = nSegments + 1)
    (hlp : Quot.mk _ (wrap sp hp) = offsets.table) : Tensor R (Fin (n * w)) :=
  withStorage map.table (fun _ => scatterAddScaledRowsFormula offsets values map scale dst)
    (fun sx hx _ hlx => scatterAddScaledRowsArray offsets values map scale dst sp hp sx hx hlx)
    (fun sx hx _ hlx => scatterAddScaledRowsArray_eq offsets values map scale dst sp hp sx hx hlp hlx)

theorem scatterAddScaledRowsInner_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w))) (dst : Tensor R (Fin (n * w)))
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = offsets.table) :
    scatterAddScaledRowsInner offsets values map scale dst sp hp hlp =
      scatterAddScaledRowsFormula offsets values map scale dst :=
  withStorage_eq _ _ _ _

/-- `dst`, a flat matrix, with `values[k] * scale[s, l]` added at the entry `(map.get k, l)` for the segments `s` of
`offsets` in order and the positions `k` of each in order: one match on the storage of the table of the offsets, whose
branch runs the dispatch on the table of `map`. The function passed to `withStorage` is one call. -/
@[inline] def scatterAddScaledRows (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w))) (dst : Tensor R (Fin (n * w))) :
    Tensor R (Fin (n * w)) :=
  withStorage offsets.table (fun _ => scatterAddScaledRowsFormula offsets values map scale dst)
    (fun sp hp _ hlp => scatterAddScaledRowsInner offsets values map scale dst sp hp hlp)
    (fun sp hp _ hlp => scatterAddScaledRowsInner_eq offsets values map scale dst sp hp hlp)

/-- `scatterAddScaledRows` is its formula. -/
theorem scatterAddScaledRows_eq (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w))) (dst : Tensor R (Fin (n * w))) :
    scatterAddScaledRows offsets values map scale dst = scatterAddScaledRowsFormula offsets values map scale dst :=
  withStorage_eq _ _ _ _

/-- Entry `(i, l)` of `scatterAddScaledRows`: the fold over the segments of the additions at the positions with entry
`i`, from `dst[i, l]`. -/
theorem getElem_scatterAddScaledRows (offsets : Offsets nSegments nValues) (values : Tensor R (Fin nValues))
    (map : LookupMap nValues n) (scale : Tensor R (Fin (nSegments * w))) (dst : Tensor R (Fin (n * w)))
    (i : Fin n) (l : Fin w) :
    (scatterAddScaledRows offsets values map scale dst)[(⟨i.1 * w + l.1,
        Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w))] =
      Fin.foldl nSegments (fun acc s => offsets.foldSegment s acc fun acc' k =>
        if map.get k = i then
          acc' + values[k] * scale[(⟨s.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right s.2 l.2⟩ :
            Fin (nSegments * w))]
        else acc')
        dst[(⟨i.1 * w + l.1, Nat.mul_add_lt_mul_of_lt_of_lt_right i.2 l.2⟩ : Fin (n * w))] := by
  rw [scatterAddScaledRows_eq, getElem_scatterAddScaledRowsFormula]

end Tensor.Ragged.Internal

end NumLean
