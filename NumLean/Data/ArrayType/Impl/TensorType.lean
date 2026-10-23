module

public import NumLean.Interfaces.TensorType
public import NumLean.Data.Tensor.LoopShape

/-!
# Run-time bodies of the generic `TensorType` instance

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Data/ArrayType/TensorType.lean`. Offsets and strides are `USize`
(from `loopShape`/`loopStrides` of the layouts), bounds are `lcProof`: the layouts are in bounds by
the hypotheses of the logical definitions, and arrays have fewer than `USize.size` elements at run
time. The loops are `@[specialize]`d, so at a concrete storage (`Buffer Float`, …) the element
access is the storage's inline `uget`/`uset`.

`copySlice` of two contiguous layouts is not a loop: it is one `ArrayType.copyRange` (one `memcpy`
for `Buffer`), chosen at run time by `Tensor.loopContiguous` on the strides; every other layout runs
the loop `copySliceRec`.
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

/-- `copySlice` from axis `dim` on: the axes before the last loop over their extent, the last one
is `copyStrided`. -/
@[specialize] unsafe def copySliceRec {r : Nat} (dim : Nat) (shape : Vector USize r)
    (src : Ks) (srcOff : USize) (srcStrides : Vector USize r)
    (dst : Ks) (dstOff : USize) (dstStrides : Vector USize r) : Ks := Id.run do
  let mut dst := dst
  if dim + 1 < r then
    let size := shape[dim]!
    let srcStride := srcStrides[dim]!
    let dstStride := dstStrides[dim]!
    for_all i in 0...size do
      dst := copySliceRec (dim + 1) shape
               src (srcOff + i * srcStride) srcStrides
               dst (dstOff + i * dstStride) dstStrides
  else if dim < r then
    dst := copyStrided src srcOff srcStrides[dim]! dst dstOff dstStrides[dim]! shape[dim]!
  return dst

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

/-- `copySliceSelf` from axis `dim` on. -/
@[specialize] unsafe def copySliceSelfRec {r : Nat} (dim : Nat) (shape : Vector USize r)
    (data : Ks) (srcOff : USize) (srcStrides : Vector USize r)
    (dstOff : USize) (dstStrides : Vector USize r) : Ks := Id.run do
  let mut data := data
  if dim + 1 < r then
    let size := shape[dim]!
    let srcStride := srcStrides[dim]!
    let dstStride := dstStrides[dim]!
    for_all i in 0...size do
      data := copySliceSelfRec (dim + 1) shape
                data (srcOff + i * srcStride) srcStrides
                (dstOff + i * dstStride) dstStrides
  else if dim < r then
    data := copyStridedSelf data srcOff srcStrides[dim]! dstOff dstStrides[dim]! shape[dim]!
  return data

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

/-- `swapSliceSelf` from axis `dim` on. -/
@[specialize] unsafe def swapSliceSelfRec {r : Nat} (dim : Nat) (shape : Vector USize r)
    (data : Ks) (off : USize) (strides : Vector USize r)
    (off' : USize) (strides' : Vector USize r) : Ks := Id.run do
  let mut data := data
  if dim + 1 < r then
    let size := shape[dim]!
    let stride := strides[dim]!
    let stride' := strides'[dim]!
    for_all i in 0...size do
      data := swapSliceSelfRec (dim + 1) shape
                data (off + i * stride) strides
                (off' + i * stride') strides'
  else if dim < r then
    data := swapStrided data off strides[dim]! off' strides'[dim]! shape[dim]!
  return data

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

/-- The source offset of the first element of block `b` of `layoutGatherImpl`: `b` is split over the
extents of the axes `0 … d - 1` (the last of them varying fastest), and the offset is advanced by
the index times the stride of each. Per block, not per element. -/
unsafe def layoutBlockBase {r : Nat} (ext strides : Vector USize r) (d : Nat) (b base : USize) :
    USize :=
  if d == 0 then
    base
  else
    let d := d - 1
    let e := ext[d]!
    layoutBlockBase ext strides d (b / e) (base + (b % e) * strides[d]!)

/-- All elements of the layout `map` on `src`, in row-major order of its source shape:
element `k` is `src[map idx]` for the multi-index `idx` of `k`. One `ofFnBlocks` on uninitialised
memory with one block per row of the last axis: the block value is the `USize` offset of the row
(computed once per row), and each element is an `ArrayType.uget` at the offset plus `j` times the
stride of the last axis. Trusts that the layout is in bounds (it is, by its type) and that `m` is
the number of elements of `shape`. -/
@[inline] unsafe def layoutGatherImpl {n m : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (map : Layout shape h(n)) : Tensor K (Fin m) :=
  let ext := loopShape (shape.toVector.map (·.toUSize))
  let strides := loopStrides (map.stride.toVector.map (·.toScalar.toUSize))
  let off := map.offset.toScalar.toUSize
  let last := (max r.size 1) - 1
  let rows := Nat.fold last (fun d _ rows => rows * ext[d]!.toNat) 1
  let lastStride := strides[last]!
  tensorOfData (ArrayType.ofFnBlocks rows ext[last]!.toNat
    (fun b => layoutBlockBase ext strides last b.val.toUSize off)
    (fun base j => ArrayType.uget src.data (base + j.val.toUSize * lastStride) lcProof))

/-- Run-time body of `ArrayType.copySlice` (copy of a layout of `src` into a layout of `dst`),
attached with `@[implemented_by]`. Offsets and strides are `USize` (from
`loopShape`/`loopStrides`) and elements are read with `ArrayType.uget`/`uset` with `lcProof`
bounds: sound because arrays have fewer than `USize.size` elements and the offsets stay in
range by the layout hypotheses of the logical function. The result is wrapped by
`tensorOfData`, which trusts that the size of `dst` is kept.

When both layouts are contiguous (`loopContiguous`: every axis of extent `≠ 1` has the product of
the later extents as its stride) and the shape is not empty, the copy is one `ArrayType.copyRange` of
`count` (the product of the extents) elements from `srcOff` to `dstOff`: one `memcpy` for `Buffer`.
This is the loop below, run in one go. Both layouts visit `off, off + 1, …, off + count - 1` in the
row-major order of the shape, so the loop writes `dst[dstOff + k] := src[srcOff + k]` for
`k < count`, which is `copyRange`; and the layouts are in bounds by their type, so the largest index
`off + count - 1` is below the size and both ranges are in bounds (`lcProof`). An empty shape copies
nothing, and its offsets are not constrained by the type, so it takes the loop. Every other layout
(a sub-block of wider rows, a stride other than the contiguous one, a transpose, a broadcast source)
runs the element loop `copySliceRec` unchanged. -/
@[inline] unsafe def copySliceImpl {m n : Nat} {r : Rank} {shape : Shape r}
    (src : Tensor K (Fin n)) (srcMap : Layout shape h(n))
    (dst : Tensor K (Fin m)) (dstMap : Layout shape h(m))
    (_hdst : dstMap.Injective) : Tensor K (Fin m) :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := loopStrides (srcMap.stride.toVector.map (·.toScalar.toUSize))
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := loopStrides (dstMap.stride.toVector.map (·.toScalar.toUSize))
  let count := loopCount shape
  if count != 0 && loopContiguous shape srcStrides && loopContiguous shape dstStrides then
    tensorOfData (ArrayType.copyRange src.data srcOff.toNat dst.data dstOff.toNat count.toNat
      lcProof lcProof)
  else
    tensorOfData (copySliceRec 0 shape src.data srcOff srcStrides dst.data dstOff dstStrides)

/-- Run-time body of `ArrayType.copySliceSelf` (copy between two disjoint layouts of one
storage), attached with `@[implemented_by]`. Offsets and strides are `USize` (from
`loopShape`/`loopStrides`) and elements are read with `ArrayType.uget`/`uset` with `lcProof`
bounds: sound because arrays have fewer than `USize.size` elements and the offsets stay in
range by the layout hypotheses of the logical function. The result is wrapped by
`tensorOfData`, which trusts that the size is kept; disjointness makes the in-place copy
agree with the logical function. -/
@[inline] unsafe def copySliceSelfImpl {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n) :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := loopStrides (srcMap.stride.toVector.map (·.toScalar.toUSize))
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := loopStrides (dstMap.stride.toVector.map (·.toScalar.toUSize))
  tensorOfData (copySliceSelfRec 0 shape data.data srcOff srcStrides dstOff dstStrides)

/-- Run-time body of `ArrayType.swapSliceSelf` (swap of two disjoint layouts of one storage),
attached with `@[implemented_by]`. Offsets and strides are `USize` (from
`loopShape`/`loopStrides`) and elements are read with `ArrayType.uget`/`uset` with `lcProof`
bounds: sound because arrays have fewer than `USize.size` elements and the offsets stay in
range by the layout hypotheses of the logical function. The result is wrapped by
`tensorOfData`, which trusts that the size is kept; disjointness makes the in-place swap
agree with the logical function. -/
@[inline] unsafe def swapSliceSelfImpl {n : Nat} {r : Rank} {shape : Shape r}
    (data : Tensor K (Fin n)) (map : Layout shape h(n)) (map' : Layout shape h(n))
    (_hmap : map.Injective) (_hmap' : map'.Injective) (_h : Disjoint map.range map'.range) :
    Tensor K (Fin n) :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let off := map.offset.toScalar.toUSize
  let strides := loopStrides (map.stride.toVector.map (·.toScalar.toUSize))
  let off' := map'.offset.toScalar.toUSize
  let strides' := loopStrides (map'.stride.toVector.map (·.toScalar.toUSize))
  tensorOfData (swapSliceSelfRec 0 shape data.data off strides off' strides')

end ArrayType

end NumLean
