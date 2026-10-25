module

public import NumLean.Interfaces.TensorType
public import NumLean.Data.Tensor.LayoutWalk

/-!
# Run-time bodies of the generic `TensorType` instance

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Data/ArrayType/TensorType.lean`. Offsets and strides are `USize`,
read from the layouts by `Tensor.walk2` (`NumLean/Data/Tensor/LayoutWalk.lean`: recursion on the
profile, no vector), whose bodies are the strided kernels below; bounds are `lcProof`: the layouts
are in bounds by the hypotheses of the logical definitions, and arrays have fewer than
`USize.size` elements at run time. The loops are `@[specialize]`d, so at a concrete storage
(`Buffer Float64`, …) the element access is the storage's inline `uget`/`uset`.

`copySlice` of two contiguous layouts is not a loop: it is one `ArrayType.copyRange` (one `memcpy`
for `Buffer`), chosen at run time by `Tensor.layoutContiguous` on the strides; every other layout
runs `walk2` with the loop `copyStrided`. `layoutGatherImpl` (the run-time `View.extract`) runs
`walk1` and pushes the elements onto a result allocated once with its final capacity
(`gatherStrided`); a contiguous layout is one `copyRange` there too.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

set_option backward.do.legacy false

variable {Ks : Type} {K : Type} [ArrayType Ks K]

/-- Copies `count` elements: `dst[dstIdx + k * dstStride] := src[srcIdx + k * srcStride]` for
`k < count`, advancing both offsets by their strides. -/
@[specialize] unsafe def copyStrided (src : Ks) (srcIdx srcStride : USize) (dst : Ks)
    (dstIdx dstStride : USize) (count : USize) : Ks :=
  if count == 0 then
    dst
  else
    copyStrided src (srcIdx + srcStride) srcStride
      (ArrayType.uset dst dstIdx (ArrayType.uget src srcIdx lcProof) lcProof)
      (dstIdx + dstStride) dstStride (count - 1)

/-- Copies `count` elements of `data`:
`data[dstIdx + k * dstStride] := data[srcIdx + k * srcStride]` for `k < count` (the source and
destination elements are disjoint). -/
@[specialize] unsafe def copyStridedSelf (data : Ks) (srcIdx srcStride dstIdx dstStride : USize)
    (count : USize) : Ks :=
  if count == 0 then
    data
  else
    copyStridedSelf
      (ArrayType.uset data dstIdx (ArrayType.uget data srcIdx lcProof) lcProof)
      (srcIdx + srcStride) srcStride (dstIdx + dstStride) dstStride (count - 1)

/-- Swaps `count` pairs of elements of `data`: `data[idx + k * stride]` and
`data[idx' + k * stride']` for `k < count` (the two sets are disjoint). -/
@[specialize] unsafe def swapStrided (data : Ks) (idx stride idx' stride' : USize)
    (count : USize) : Ks :=
  if count == 0 then
    data
  else
    let x := ArrayType.uget data idx lcProof
    let x' := ArrayType.uget data idx' lcProof
    let data := ArrayType.uset data idx x' lcProof
    let data := ArrayType.uset data idx' x lcProof
    swapStrided data (idx + stride) stride (idx' + stride') stride' (count - 1)

/-- Pushes `count` elements onto `acc`: `src[idx + k * stride]` for `k < count`, advancing the
offset by the stride. -/
@[specialize] unsafe def gatherStrided (src : Ks) (idx stride count : USize) (acc : Ks) : Ks :=
  if count == 0 then
    acc
  else
    gatherStrided src (idx + stride) stride (count - 1)
      (ArrayType.push acc (ArrayType.uget src idx lcProof))

variable [HasDefaultFlatRepr K Ks]

/-- One `ofFnBlocks` on uninitialised memory: the block value is the first source element of the
block (`srcMap` entry times `width`, as a `USize`), the components are `uget`s from it.
The table is a `Buffer UInt64`; its entry is read by an inline 8-byte `memcpy` and converted by
`UInt64.toUSize`, which is free on the 64-bit targets.
Sound because the table entries are below `n` by the type of `srcMap`, so every `uget` is in range, and
arrays have fewer than `USize.size` elements, so `entry * width + j` does not wrap; the size `m * width`
is that of the `ofFnBlocks` it fills. -/
@[inline] unsafe def copyGatherImpl {m n width : Nat} (src : Tensor K (Fin (n * width)))
    (srcMap : Tensor.LookupMap m n) : Tensor K (Fin (m * width)) :=
  let w := width.toUSize
  { data := ArrayType.ofFnBlocks m width
      (fun i => (srcMap.table.uget i.val.toUSize lcProof).toUSize * w)
      (fun base j => ArrayType.uget src.data (base + j.val.toUSize) lcProof)
    size_data := by simp }

/-- `d` as a tensor of `m` scalars, trusting that it holds `m` elements (the `unsafe` loops below
keep the size of their storage). A separate function, so the size proof does not mention the
`unsafe` loops. -/
@[inline] unsafe def tensorOfData {m : Nat} (d : Ks) : Tensor K (Fin m) :=
  { data := d, size_data := lcProof }

/-- All elements of the layout `map` on `src`, in row-major order of its source shape:
element `k` is `src[map idx]` for the multi-index `idx` of `k`. Run-time body of `View.extract`
(through `View.extractImpl`).

`walk1` runs the index space of `shape` in that order (leaves left to right, outer axes first) and
`gatherStrided` pushes each run of the last leaf onto the result, which is allocated once, empty
with capacity `m`, so every `push` is in place (for `Buffer`: no reallocation, no boxing). When the
last leaf of a product has extent `1` (the shape `jshape.prod h(1)` that `View.extract` gathers at
a scalar element), `jshape` alone is walked: the element offsets are the same, and the runs are the
rows of `jshape` instead of single elements. A contiguous layout (`layoutContiguous`) of a nonempty
shape is one `ArrayType.copyRange` of `count` elements (one `memcpy` for `Buffer`) into
`replicate m` of its first element (`ArrayType` has no allocation without a fill for `copyRange` to
write into).

Trusts that the layout is in bounds (it is, by its type: every offset is below `n`, so the `uget`s
are in range, `lcProof`) and that `m` is the number of elements of `shape` (`tensorOfData`). -/
@[inline] unsafe def layoutGatherImpl {n m : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (map : Layout shape h(n)) : Tensor K (Fin m) :=
  let off := map.offset.toScalar.toUSize
  let count := layoutCount r shape
  if count != 0 && layoutContiguous r shape map.stride then
    tensorOfData (ArrayType.copyRange src.data off.toNat
      (ArrayType.replicate m (ArrayType.uget src.data off lcProof)) 0 count.toNat lcProof lcProof)
  else
    let gather := fun idx stride count acc => gatherStrided src.data idx stride count acc
    let dst := ArrayType.emptyWithCapacity m
    tensorOfData <| match r, shape, map.stride with
      | .prod p .leaf, s@(.prod shapeP (.leaf e)), st@(.prod stridesP _) =>
        if e.toUSize == 1 then walk1 gather p shapeP stridesP off dst
        else walk1 gather _ s st off dst
      | _, s, st => walk1 gather _ s st off dst

/-- Run-time body of `ArrayType.copySlice` (copy of a layout of `src` into a layout of `dst`),
attached with `@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by
`walk2`, and elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because
arrays have fewer than `USize.size` elements and the offsets stay in range by the layout
hypotheses of the logical function. The result is wrapped by `tensorOfData`, which trusts that the
size of `dst` is kept.

When both layouts are contiguous (`layoutContiguous`: every axis of extent `≠ 1` has the product of
the later extents as its stride) and the shape is not empty (`layoutCount ≠ 0`), the copy is one
`ArrayType.copyRange` of `count` (the product of the extents) elements from `srcOff` to `dstOff`:
one `memcpy` for `Buffer`. This is the loop below, run in one go. Both layouts visit
`off, off + 1, …, off + count - 1` in the order of the walk, so the loop writes
`dst[dstOff + k] := src[srcOff + k]` for `k < count`, which is `copyRange`; and the layouts are in
bounds by their type, so the largest index `off + count - 1` is below the size and both ranges are
in bounds (`lcProof`). An empty shape copies nothing, and its offsets are not constrained by the
type, so it takes the loop. Every other layout (a sub-block of wider rows, a stride other than the
contiguous one, a transpose, a broadcast source) runs `walk2` with the element loop
`copyStrided`. -/
@[inline] unsafe def copySliceImpl {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m))
    (_hdst : dstMap.Injective) : Tensor K (Fin m) :=
  let srcOff := srcMap.offset.toScalar.toUSize
  let dstOff := dstMap.offset.toScalar.toUSize
  let count := layoutCount r shape
  if count != 0 && layoutContiguous r shape srcMap.stride && layoutContiguous r shape dstMap.stride
  then
    tensorOfData (ArrayType.copyRange src.data srcOff.toNat dst.data dstOff.toNat count.toNat
      lcProof lcProof)
  else
    tensorOfData <| walk2
      (fun srcIdx srcStride dstIdx dstStride count dstData =>
        copyStrided src.data srcIdx srcStride dstData dstIdx dstStride count)
      r shape srcMap.stride dstMap.stride srcOff dstOff dst.data

/-- Run-time body of `ArrayType.copySliceSelf` (copy between two disjoint layouts of one
storage), attached with `@[implemented_by]`. Offsets and strides are `USize`, read from the layouts
by `walk2`, and elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because
arrays have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size is
kept; disjointness makes the in-place copy agree with the logical function. -/
@[inline] unsafe def copySliceSelfImpl {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n) :=
  tensorOfData <| walk2
    (fun srcIdx srcStride dstIdx dstStride count buf =>
      copyStridedSelf buf srcIdx srcStride dstIdx dstStride count)
    r shape srcMap.stride dstMap.stride srcMap.offset.toScalar.toUSize
    dstMap.offset.toScalar.toUSize data.data

/-- Run-time body of `ArrayType.swapSliceSelf` (swap of two disjoint layouts of one storage),
attached with `@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by
`walk2`, and elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because
arrays have fewer than `USize.size` elements and the offsets stay in range by the layout
hypotheses of the logical function. The result is wrapped by `tensorOfData`, which trusts that the
size is kept; disjointness makes the in-place swap agree with the logical function. -/
@[inline] unsafe def swapSliceSelfImpl {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (_hmap : map.Injective) (_hmap' : map'.Injective) (_h : Disjoint map.range map'.range) :
    Tensor K (Fin n) :=
  tensorOfData <| walk2
    (fun idx stride idx' stride' count buf => swapStrided buf idx stride idx' stride' count)
    r shape map.stride map'.stride map.offset.toScalar.toUSize map'.offset.toScalar.toUSize
    data.data

end ArrayType

end NumLean
