/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Internal.Offsets.Positions.KernelsSpec

/-!
# `Tensor.Offsets.Internal.positions`: the dispatch of the expansion kernel

`positions o values so si bound h` is the array of `o.segmentOf k * so + values[k] * si`, all below `bound`, over
the positions `k` of the values. Its meaning is the cold formula `positionsFormula` (`IndexArray.ofFn` of the
values, with the segment `o.segmentOf k` searched), and its code is the template of
`Storage/Internal/IndexArray/WithStorage.lean` on two input arrays, the table of the offsets and the values:

* the output kind is chosen from `bound` outside the loops: `UInt32` entries if `bound ≤ 2 ^ 31`, `UInt64`
  if `bound ≤ 2 ^ 63`, `Nat` otherwise, as `IndexArray.ofFn` chooses; the arithmetic is on `USize` when
  `bound ≤ USize.size` (`positionsKernel`) and on `Nat` above (`positionsKernelNat`, `Nat` output). The test
  `bound ≤ 2 ^ 31` comes first and needs no comparison with `USize.size` (`USize.size ≥ 2 ^ 32`), so a caller
  with a literal bound below it compiles to one dispatch. A fixed output width above `USize.size` (only on a
  32-bit platform) runs the formula;
* the outer `withStorage` on the table of the offsets applies one call, `positionsInner` (or `positionsInnerNat`),
  which takes the store of the table and its link; its `withStorage` on the values applies one call,
  `positionsArray` (or `positionsArrayNat`), at each of the 9 pairs of storages;
* `positionsArray` runs the kernel and falls back to the formula where it gives `none` (a size that does not
  fit a `USize`, or a table that is not valid offsets, which the link excludes):
  `match kernel … with | some r => Quot.mk _ r | none => positionsFormula …`. On the stores of offsets its
  `some` result is the formula (`positionsKernel_eq`, `positionsKernelNat_eq`), so each level is the formula
  (`positionsArray_eq`, `positionsInner_eq`, by `withStorage_eq`) and `positions_eq` holds.

The kernels are generic over the output entry type `μ`: the instance is a constant at every call, and the
specialiser gives each output kind and each pair of input storages its own copy of the loops. The public operation
is `Tensor.Offsets.positions` (`Tensor/Indirect.lean`), this definition compiled once.
-/

@[expose] public section

namespace NumLean

namespace Tensor.Offsets.Internal

open IndexInteger IndexArray.Internal

variable {nSegments nValues : Nat}

open NumLean.Tensor.Lemmas

/-- The meaning of `positions`: the values `o.segmentOf k * so + values[k] * si`, all below `bound`, in the
storage that `bound` chooses. The cold branch of the size rule and the fallback of the kernels. -/
@[noinline] def positionsFormula (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound) : IndexArray nValues :=
  IndexArray.ofFn bound (fun k => (o.segmentOf k).1 * so + values[k] * si) h

variable {ι κ : Type} [IndexInteger ι] [IndexInteger κ]

/-- The expansion with the `USize` arithmetic into `μ` entries on the stores of the table of the offsets and
the values, as an array; the formula where the kernel gives `none`. -/
@[specialize] def positionsArray (μ : Type) [IndexInteger μ] (o : Offsets nSegments nValues) (values : IndexArray nValues)
    (so si bound : Nat) (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues) :
    IndexArray nValues :=
  match positionsKernel μ sp hp sx hx so.toUSize si.toUSize with
  | some r => Quot.mk _ r
  | none => positionsFormula o values so si bound h

/-- On the stores of `o.table` and `values`, `positionsArray` is the formula, if `bound ≤ USize.size` and `μ` holds the
values below `bound` (`hμ`). -/
theorem positionsArray_eq (μ : Type) [IndexInteger μ] (o : Offsets nSegments nValues) (values : IndexArray nValues)
    (so si bound : Nat) (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (hb : bound ≤ USize.size) (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hlx : Quot.mk _ (wrap sx hx) = values) :
    positionsArray μ o values so si bound h sp hp sx hx = positionsFormula o values so si bound h := by
  unfold positionsArray
  split
  · rename_i r hr
    exact positionsKernel_eq μ o values sp hp sx hx hlp hlx hb hμ h hr
  · rfl

/-- The expansion with the `Nat` arithmetic into `Nat` entries, as an array; the formula where the kernel
gives `none`. -/
@[specialize] def positionsArrayNat (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues) :
    IndexArray nValues :=
  match positionsKernelNat sp hp sx hx so si with
  | some r => Quot.mk _ r
  | none => positionsFormula o values so si bound h

/-- On the stores of `o.table` and `values`, `positionsArrayNat` is the formula. -/
theorem positionsArrayNat_eq (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (sp : Store ι) (hp : size sp = nSegments + 1) (sx : Store κ) (hx : size sx = nValues)
    (hlp : Quot.mk _ (wrap sp hp) = o.table) (hlx : Quot.mk _ (wrap sx hx) = values) :
    positionsArrayNat o values so si bound h sp hp sx hx = positionsFormula o values so si bound h := by
  unfold positionsArrayNat
  split
  · rename_i r hr
    exact positionsKernelNat_eq o values sp hp sx hx hlp hlx h hr
  · rfl

/-- The dispatch on the storage of the values, on the store `sp` of the table of the offsets (linked by `hlp`):
the size rule, then `positionsArray` at the entry type of the values. The function passed to `withStorage`
is one call. -/
@[specialize] def positionsInner (μ : Type) [IndexInteger μ] (o : Offsets nSegments nValues) (values : IndexArray nValues)
    (so si bound : Nat) (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (hb : bound ≤ USize.size) (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = o.table) :
    IndexArray nValues :=
  withStorage values (fun _ => positionsFormula o values so si bound h)
    (fun sx hx _ _ => positionsArray μ o values so si bound h sp hp sx hx)
    (fun sx hx _ hlx => positionsArray_eq μ o values so si bound h hb hμ sp hp sx hx hlp hlx)

theorem positionsInner_eq (μ : Type) [IndexInteger μ] (o : Offsets nSegments nValues) (values : IndexArray nValues)
    (so si bound : Nat) (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (hb : bound ≤ USize.size) (hμ : ∀ v, v < bound → toNat (ofNatUSize v v.toUSize : μ) = v)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = o.table) :
    positionsInner μ o values so si bound h hb hμ sp hp hlp = positionsFormula o values so si bound h :=
  withStorage_eq _ _ _ _

/-- The dispatch on the storage of the values for the `Nat` arithmetic, as `positionsInner`. -/
@[specialize] def positionsInnerNat (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = o.table) :
    IndexArray nValues :=
  withStorage values (fun _ => positionsFormula o values so si bound h)
    (fun sx hx _ _ => positionsArrayNat o values so si bound h sp hp sx hx)
    (fun sx hx _ hlx => positionsArrayNat_eq o values so si bound h sp hp sx hx hlp hlx)

theorem positionsInnerNat_eq (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound)
    (sp : Store ι) (hp : size sp = nSegments + 1) (hlp : Quot.mk _ (wrap sp hp) = o.table) :
    positionsInnerNat o values so si bound h sp hp hlp = positionsFormula o values so si bound h :=
  withStorage_eq _ _ _ _

/-- The positions `o.segmentOf k * so + values[k] * si`, all below `bound`: the output kind chosen from `bound`
(module docstring), then the size rule and one match on the storage of the table of the offsets, whose branch runs
the dispatch on the values. `Tensor.Offsets.positions` (`Tensor/Indirect.lean`) is this definition compiled once. -/
@[inline] def positions (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound) : IndexArray nValues :=
  if h1 : bound ≤ 2 ^ 31 then
    withStorage o.table (fun _ => positionsFormula o values so si bound h)
      (fun sp hp _ hlp => positionsInner UInt32 o values so si bound h
        (by have := USize.le_size; omega) (toNat_ofNatUSize_uint32 h1) sp hp hlp)
      (fun sp hp _ hlp => positionsInner_eq UInt32 o values so si bound h
        (by have := USize.le_size; omega) (toNat_ofNatUSize_uint32 h1) sp hp hlp)
  else if bound ≤ 2 ^ 63 then
    if h3 : bound ≤ USize.size then
      withStorage o.table (fun _ => positionsFormula o values so si bound h)
        (fun sp hp _ hlp => positionsInner UInt64 o values so si bound h h3
          (toNat_ofNatUSize_uint64_of_le h3) sp hp hlp)
        (fun sp hp _ hlp => positionsInner_eq UInt64 o values so si bound h h3
          (toNat_ofNatUSize_uint64_of_le h3) sp hp hlp)
    else
      positionsFormula o values so si bound h
  else if h3 : bound ≤ USize.size then
    withStorage o.table (fun _ => positionsFormula o values so si bound h)
      (fun sp hp _ hlp => positionsInner Nat o values so si bound h h3
        (fun v _ => toNat_ofNatUSize_nat v _) sp hp hlp)
      (fun sp hp _ hlp => positionsInner_eq Nat o values so si bound h h3
        (fun v _ => toNat_ofNatUSize_nat v _) sp hp hlp)
  else
    withStorage o.table (fun _ => positionsFormula o values so si bound h)
      (fun sp hp _ hlp => positionsInnerNat o values so si bound h sp hp hlp)
      (fun sp hp _ hlp => positionsInnerNat_eq o values so si bound h sp hp hlp)

/-- `positions` is its formula. -/
theorem positions_eq (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound) :
    positions o values so si bound h = positionsFormula o values so si bound h := by
  unfold positions
  split_ifs <;> first
    | rfl
    | exact withStorage_eq _ _ _ fun _ _ _ _ => positionsInner_eq ..
    | exact withStorage_eq _ _ _ fun _ _ _ _ => positionsInnerNat_eq ..

/-- Entry `k` of `positions` is `o.segmentOf k * so + values[k] * si`. -/
theorem getElem_positions (o : Offsets nSegments nValues) (values : IndexArray nValues) (so si bound : Nat)
    (h : ∀ k : Fin nValues, (o.segmentOf k).1 * so + values[k] * si < bound) (k : Fin nValues) :
    (positions o values so si bound h)[k] = (o.segmentOf k).1 * so + values[k] * si := by
  rw [positions_eq]
  exact IndexArray.Lemmas.getElem_ofFn _ _ _ k

end Tensor.Offsets.Internal

end NumLean
