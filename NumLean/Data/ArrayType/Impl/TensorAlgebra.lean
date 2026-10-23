module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Data.ArrayType.Impl.TensorType
public import NumLean.Data.Tensor.LoopShape
public import NumLean.Data.Tensor.LayoutWalk

/-!
# Run-time bodies of the generic `TensorRingOps` instance

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Data/ArrayType/TensorAlgebra.lean`. They port the earlier
`Float`-specific kernels to every storage:

* Offsets and strides are `USize`; bounds are `lcProof` (the layouts are in bounds, and arrays
  have fewer than `USize.size` elements at run time).
* The last axis is a count-down loop advancing the offsets by their strides (`…Strided`). The
  BLAS-1 kernels (`tensorSum`, `tensorDot`, `tensorAxpy`, `tensorAxpySelf`, `tensorScal`,
  `tensorMul`) run the axes before it with `Tensor.walk1`/`walk2`
  (`NumLean/Data/Tensor/LayoutWalk.lean`), which recurse on the profile and read the shape and
  the strides straight from the layout's `HTuple`s: at a literal profile the recursion unrolls and
  no array is built, and at rank 1 the call is the strided kernel alone. The matrix kernels
  (`tensorGemv`, `tensorGer`, `tensorGemm`) still loop over `loopShape`/`loopStrides` vectors of
  the layouts with `for_all` and recurse on the axis number (`…Rec`).
* Both traversals have the order of the logical `for_all` loops (outer axes first, the last leaf
  innermost), so reductions add in the same order and give the same floating-point results.
* Each element is combined exactly as in the `Vector` specification (`yᵢ + a * xᵢ`, `acc + star xᵢ
  * yᵢ`, …). Scalar constants (the `0` of the accumulators, `alpha`, `beta`, `alpha * xᵢ` of
  `tensorGer`) are computed by the wrappers or per row and passed in, never written as literals
  inside the loops.
* Everything is `@[specialize]` (loops) or `@[inline]` (wrappers), so at a concrete storage the
  element access is its inline `uget`/`uset` and the arithmetic its scalar operations.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra

set_option backward.do.legacy false

section Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K] [RingOps K]

/-! ### Reductions -/

/-- `acc + xs[idx] + xs[idx + stride] + …` (`count` terms, left to right). -/
@[specialize] unsafe def sumStrided (xs : Ks) (idx stride count : USize) (acc : K) : K :=
  if count == 0 then
    acc
  else
    sumStrided xs (idx + stride) stride (count - 1) (acc + ArrayType.uget xs idx lcProof)

/-- `acc + star xs[xIdx] * ys[yIdx] + …` (`count` terms, left to right). -/
@[specialize] unsafe def dotStrided [Star K] (xs : Ks) (xIdx xStride : USize)
    (ys : Ks) (yIdx yStride : USize) (count : USize) (acc : K) : K :=
  if count == 0 then
    acc
  else
    dotStrided xs (xIdx + xStride) xStride ys (yIdx + yStride) yStride (count - 1)
      (acc + star (ArrayType.uget xs xIdx lcProof) * ArrayType.uget ys yIdx lcProof)

/-- `acc + as[aIdx] * xs[xIdx] + …` (`count` terms, left to right, no `star`): the inner sums of
`tensorGemv` and `tensorGemm`. -/
@[specialize] unsafe def mulAddStrided (as : Ks) (aIdx aStride : USize)
    (xs : Ks) (xIdx xStride : USize) (count : USize) (acc : K) : K :=
  if count == 0 then
    acc
  else
    mulAddStrided as (aIdx + aStride) aStride xs (xIdx + xStride) xStride (count - 1)
      (acc + ArrayType.uget as aIdx lcProof * ArrayType.uget xs xIdx lcProof)

/-- `∑ as[a] * xs[x]` over a shape from axis `dim` on, accumulating into `acc`. -/
@[specialize] unsafe def mulAddRec {r : Nat} (dim : Nat) (shape : Vector USize r)
    (as : Ks) (aOff : USize) (aStrides : Vector USize r)
    (xs : Ks) (xOff : USize) (xStrides : Vector USize r) (acc : K) : K := Id.run do
  let mut acc := acc
  if dim + 1 < r then
    let size := shape[dim]!
    let aStride := aStrides[dim]!
    let xStride := xStrides[dim]!
    for_all i in 0...size do
      acc := mulAddRec (dim + 1) shape as (aOff + i * aStride) aStrides
        xs (xOff + i * xStride) xStrides acc
  else if dim < r then
    acc := mulAddStrided as aOff aStrides[dim]! xs xOff xStrides[dim]! shape[dim]! acc
  return acc

/-! ### Element-wise updates -/

/-- `ys[yIdx] := ys[yIdx] + a * xs[xIdx]` for `count` strided pairs. -/
@[specialize] unsafe def axpyStrided (a : K) (xs : Ks) (xIdx xStride : USize)
    (ys : Ks) (yIdx yStride : USize) (count : USize) : Ks :=
  if count == 0 then
    ys
  else
    let y := ArrayType.uget ys yIdx lcProof + a * ArrayType.uget xs xIdx lcProof
    axpyStrided a xs (xIdx + xStride) xStride (ArrayType.uset ys yIdx y lcProof)
      (yIdx + yStride) yStride (count - 1)

/-- `data[dstIdx] := data[dstIdx] + a * data[srcIdx]` for `count` strided pairs (the source and
destination elements are disjoint, so reading the updated `data` reads the original sources). -/
@[specialize] unsafe def axpySelfStrided (a : K) (data : Ks)
    (srcIdx srcStride dstIdx dstStride : USize) (count : USize) : Ks :=
  if count == 0 then
    data
  else
    let y := ArrayType.uget data dstIdx lcProof + a * ArrayType.uget data srcIdx lcProof
    axpySelfStrided a (ArrayType.uset data dstIdx y lcProof) (srcIdx + srcStride) srcStride
      (dstIdx + dstStride) dstStride (count - 1)

/-- `xs[idx] := a * xs[idx]` for `count` strided elements. -/
@[specialize] unsafe def scalStrided (a : K) (xs : Ks) (idx stride count : USize) : Ks :=
  if count == 0 then
    xs
  else
    let x := a * ArrayType.uget xs idx lcProof
    scalStrided a (ArrayType.uset xs idx x lcProof) (idx + stride) stride (count - 1)

/-- `ys[yIdx] := ys[yIdx] * xs[xIdx]` for `count` strided pairs. -/
@[specialize] unsafe def mulStrided (xs : Ks) (xIdx xStride : USize)
    (ys : Ks) (yIdx yStride : USize) (count : USize) : Ks :=
  if count == 0 then
    ys
  else
    let y := ArrayType.uget ys yIdx lcProof * ArrayType.uget xs xIdx lcProof
    mulStrided xs (xIdx + xStride) xStride (ArrayType.uset ys yIdx y lcProof)
      (yIdx + yStride) yStride (count - 1)

/-! ### Matrix kernels -/

/-- Rows of `tensorGemv` along the last row axis: `y[yIdx] := alpha * (∑ⱼ A[aIdx + …] * x[…]) +
beta * y[yIdx]` for `count` rows, the inner sum starting from `zero`. -/
@[specialize] unsafe def gemvRowsStrided {rc : Nat} (cols : Vector USize rc) (alpha beta zero : K)
    (A : Ks) (aIdx aRowStride : USize) (aColStrides : Vector USize rc)
    (x : Ks) (xOff : USize) (xStrides : Vector USize rc)
    (y : Ks) (yIdx yStride : USize) (count : USize) : Ks :=
  if count == 0 then
    y
  else
    let acc := mulAddRec 0 cols A aIdx aColStrides x xOff xStrides zero
    let v := alpha * acc + beta * ArrayType.uget y yIdx lcProof
    gemvRowsStrided cols alpha beta zero A (aIdx + aRowStride) aRowStride aColStrides
      x xOff xStrides (ArrayType.uset y yIdx v lcProof) (yIdx + yStride) yStride (count - 1)

/-- `tensorGemv` from row axis `dim` on. -/
@[specialize] unsafe def gemvRowsRec {rr rc : Nat} (dim : Nat)
    (rows : Vector USize rr) (cols : Vector USize rc) (alpha beta zero : K)
    (A : Ks) (aOff : USize) (aRowStrides : Vector USize rr) (aColStrides : Vector USize rc)
    (x : Ks) (xOff : USize) (xStrides : Vector USize rc)
    (y : Ks) (yOff : USize) (yStrides : Vector USize rr) : Ks := Id.run do
  let mut y := y
  if dim + 1 < rr then
    let size := rows[dim]!
    let aRowStride := aRowStrides[dim]!
    let yStride := yStrides[dim]!
    for_all i in 0...size do
      y := gemvRowsRec (dim + 1) rows cols alpha beta zero
        A (aOff + i * aRowStride) aRowStrides aColStrides x xOff xStrides
        y (yOff + i * yStride) yStrides
  else if dim < rr then
    y := gemvRowsStrided cols alpha beta zero A aOff aRowStrides[dim]! aColStrides
      x xOff xStrides y yOff yStrides[dim]! rows[dim]!
  return y

/-- `A[aIdx] := A[aIdx] + ax * y[yIdx]` for `count` strided pairs, where `ax = alpha * x[i]` is
the row factor. -/
@[specialize] unsafe def gerColsStrided (ax : K) (y : Ks) (yIdx yStride : USize)
    (A : Ks) (aIdx aStride : USize) (count : USize) : Ks :=
  if count == 0 then
    A
  else
    let v := ArrayType.uget A aIdx lcProof + ax * ArrayType.uget y yIdx lcProof
    gerColsStrided ax y (yIdx + yStride) yStride (ArrayType.uset A aIdx v lcProof)
      (aIdx + aStride) aStride (count - 1)

/-- The columns of one row of `tensorGer` from column axis `dim` on. -/
@[specialize] unsafe def gerColsRec {rc : Nat} (dim : Nat) (cols : Vector USize rc) (ax : K)
    (y : Ks) (yOff : USize) (yStrides : Vector USize rc)
    (A : Ks) (aOff : USize) (aColStrides : Vector USize rc) : Ks := Id.run do
  let mut A := A
  if dim + 1 < rc then
    let size := cols[dim]!
    let yStride := yStrides[dim]!
    let aColStride := aColStrides[dim]!
    for_all j in 0...size do
      A := gerColsRec (dim + 1) cols ax y (yOff + j * yStride) yStrides
        A (aOff + j * aColStride) aColStrides
  else if dim < rc then
    A := gerColsStrided ax y yOff yStrides[dim]! A aOff aColStrides[dim]! cols[dim]!
  return A

/-- `tensorGer` from row axis `dim` on; the row factor `alpha * x[i]` is computed once per row. -/
@[specialize] unsafe def gerRowsRec {rr rc : Nat} (dim : Nat)
    (rows : Vector USize rr) (cols : Vector USize rc) (alpha : K)
    (x : Ks) (xOff : USize) (xStrides : Vector USize rr)
    (y : Ks) (yOff : USize) (yStrides : Vector USize rc)
    (A : Ks) (aOff : USize) (aRowStrides : Vector USize rr) (aColStrides : Vector USize rc) :
    Ks := Id.run do
  let mut A := A
  if dim < rr then
    let size := rows[dim]!
    let xStride := xStrides[dim]!
    let aRowStride := aRowStrides[dim]!
    if dim + 1 < rr then
      for_all i in 0...size do
        A := gerRowsRec (dim + 1) rows cols alpha x (xOff + i * xStride) xStrides
          y yOff yStrides A (aOff + i * aRowStride) aRowStrides aColStrides
    else
      for_all i in 0...size do
        let ax := alpha * ArrayType.uget x (xOff + i * xStride) lcProof
        A := gerColsRec 0 cols ax y yOff yStrides A (aOff + i * aRowStride) aColStrides
  return A

/-- The columns `j` of one row of `tensorGemm` along the last column axis:
`C[cIdx] := alpha * (∑ₖ A[…] * B[bIdx + …]) + beta * C[cIdx]` for `count` columns. -/
@[specialize] unsafe def gemmColsStrided {rk : Nat} (ks : Vector USize rk) (alpha beta zero : K)
    (A : Ks) (aOff : USize) (aKStrides : Vector USize rk)
    (B : Ks) (bIdx bJStride : USize) (bKStrides : Vector USize rk)
    (C : Ks) (cIdx cJStride : USize) (count : USize) : Ks :=
  if count == 0 then
    C
  else
    let acc := mulAddRec 0 ks A aOff aKStrides B bIdx bKStrides zero
    let v := alpha * acc + beta * ArrayType.uget C cIdx lcProof
    gemmColsStrided ks alpha beta zero A aOff aKStrides B (bIdx + bJStride) bJStride bKStrides
      (ArrayType.uset C cIdx v lcProof) (cIdx + cJStride) cJStride (count - 1)

/-- The columns of one row of `tensorGemm` from column axis `dim` on. -/
@[specialize] unsafe def gemmColsRec {rj rk : Nat} (dim : Nat)
    (js : Vector USize rj) (ks : Vector USize rk) (alpha beta zero : K)
    (A : Ks) (aOff : USize) (aKStrides : Vector USize rk)
    (B : Ks) (bOff : USize) (bJStrides : Vector USize rj) (bKStrides : Vector USize rk)
    (C : Ks) (cOff : USize) (cJStrides : Vector USize rj) : Ks := Id.run do
  let mut C := C
  if dim + 1 < rj then
    let size := js[dim]!
    let bJStride := bJStrides[dim]!
    let cJStride := cJStrides[dim]!
    for_all j in 0...size do
      C := gemmColsRec (dim + 1) js ks alpha beta zero A aOff aKStrides
        B (bOff + j * bJStride) bJStrides bKStrides C (cOff + j * cJStride) cJStrides
  else if dim < rj then
    C := gemmColsStrided ks alpha beta zero A aOff aKStrides B bOff bJStrides[dim]! bKStrides
      C cOff cJStrides[dim]! js[dim]!
  return C

/-- `tensorGemm` from row axis `dim` on. -/
@[specialize] unsafe def gemmRowsRec {ri rj rk : Nat} (dim : Nat)
    (is : Vector USize ri) (js : Vector USize rj) (ks : Vector USize rk) (alpha beta zero : K)
    (A : Ks) (aOff : USize) (aIStrides : Vector USize ri) (aKStrides : Vector USize rk)
    (B : Ks) (bOff : USize) (bJStrides : Vector USize rj) (bKStrides : Vector USize rk)
    (C : Ks) (cOff : USize) (cIStrides : Vector USize ri) (cJStrides : Vector USize rj) :
    Ks := Id.run do
  let mut C := C
  if dim < ri then
    let size := is[dim]!
    let aIStride := aIStrides[dim]!
    let cIStride := cIStrides[dim]!
    if dim + 1 < ri then
      for_all i in 0...size do
        C := gemmRowsRec (dim + 1) is js ks alpha beta zero
          A (aOff + i * aIStride) aIStrides aKStrides B bOff bJStrides bKStrides
          C (cOff + i * cIStride) cIStrides cJStrides
    else
      for_all i in 0...size do
        C := gemmColsRec 0 js ks alpha beta zero A (aOff + i * aIStride) aKStrides
          B bOff bJStrides bKStrides C (cOff + i * cIStride) cJStrides
  return C

end Loops

/-! ### Wrappers with the signatures of the logical definitions -/

section Wrappers

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K]

/-- Run-time body of `ArrayType.tensorSum` (sum of the elements of a layout), attached with
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by `walk1`, and
elements are read with `ArrayType.uget` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. -/
@[inline] unsafe def tensorSumImpl {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  walk1 (fun off stride count acc => sumStrided xs.data off stride count acc)
    r shape xmap.stride xmap.offset.toScalar.toUSize 0

/-- Run-time body of `ArrayType.tensorAxpy` (`y + a • x` through two layouts), attached with
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by `walk2`, and
elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
of `ys` is kept. -/
@[inline] unsafe def tensorAxpyImpl {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Tensor K (Fin m) :=
  tensorOfData <| walk2
    (fun xIdx xStride yIdx yStride count yData =>
      axpyStrided a xs.data xIdx xStride yData yIdx yStride count)
    r shape xmap.stride ymap.stride xmap.offset.toScalar.toUSize ymap.offset.toScalar.toUSize
    ys.data

/-- Run-time body of `ArrayType.tensorAxpySelf` (axpy within one storage), attached with
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by `walk2`, and
elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
is kept; the disjointness hypothesis makes the in-place updates agree with the logical
function. -/
@[inline] unsafe def tensorAxpySelfImpl {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n) :=
  tensorOfData <| walk2
    (fun srcIdx srcStride dstIdx dstStride count buf =>
      axpySelfStrided a buf srcIdx srcStride dstIdx dstStride count)
    r shape srcMap.stride dstMap.stride srcMap.offset.toScalar.toUSize
    dstMap.offset.toScalar.toUSize data.data

/-- Run-time body of `ArrayType.tensorScal` (scaling through a layout), attached with
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by `walk1`, and
elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
is kept. -/
@[inline] unsafe def tensorScalImpl {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Tensor K (Fin n) :=
  tensorOfData <| walk1 (fun idx stride count xData => scalStrided a xData idx stride count)
    r shape xmap.stride xmap.offset.toScalar.toUSize xs.data

/-- Run-time body of `ArrayType.tensorDot` (inner product of two layouts), attached with
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by `walk2`, and
elements are read with `ArrayType.uget` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. -/
@[inline] unsafe def tensorDotImpl [Star K] {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : K :=
  walk2
    (fun xIdx xStride yIdx yStride count acc =>
      dotStrided xs.data xIdx xStride ys.data yIdx yStride count acc)
    r shape xmap.stride ymap.stride xmap.offset.toScalar.toUSize ymap.offset.toScalar.toUSize 0

/-- Run-time body of `ArrayType.tensorMul` (pointwise product into the layout of `ys`), attached
with `@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by `walk2`,
and elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because
arrays have fewer than `USize.size` elements and the offsets stay in range by the layout
hypotheses of the logical function. The result is wrapped by `tensorOfData`, which trusts
that the size of `ys` is kept. -/
@[inline] unsafe def tensorMulImpl {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Tensor K (Fin m) :=
  tensorOfData <| walk2
    (fun xIdx xStride yIdx yStride count yData =>
      mulStrided xs.data xIdx xStride yData yIdx yStride count)
    r shape xmap.stride ymap.stride xmap.offset.toScalar.toUSize ymap.offset.toScalar.toUSize
    ys.data

/-- Run-time body of `ArrayType.tensorGemv` (`beta • y + alpha • A x`), attached with
`@[implemented_by]`. Offsets and strides are `USize` (from `loopShape`/`loopStrides`) and
elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
of `y` is kept. -/
@[inline] unsafe def tensorGemvImpl {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Tensor K (Fin yn) :=
  let rows := loopShape (rows.toVector.map (·.toUSize))
  let cols := loopShape (cols.toVector.map (·.toUSize))
  let aOff := amap.offset.toScalar.toUSize
  let aRowStrides := loopStrides (amap.stride.fst.toVector.map (·.toScalar.toUSize))
  let aColStrides := loopStrides (amap.stride.snd.toVector.map (·.toScalar.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorOfData (gemvRowsRec 0 rows cols alpha beta 0 A.data aOff aRowStrides aColStrides
    x.data xOff xStrides y.data yOff yStrides)

/-- Run-time body of `ArrayType.tensorGer` (rank-one update of `A`), attached with
`@[implemented_by]`. Offsets and strides are `USize` (from `loopShape`/`loopStrides`) and
elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
of `A` is kept. -/
@[inline] unsafe def tensorGerImpl {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr}
    {cols : Shape rc} (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Tensor K (Fin an) :=
  let rows := loopShape (rows.toVector.map (·.toUSize))
  let cols := loopShape (cols.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  let aOff := amap.offset.toScalar.toUSize
  let aRowStrides := loopStrides (amap.stride.fst.toVector.map (·.toScalar.toUSize))
  let aColStrides := loopStrides (amap.stride.snd.toVector.map (·.toScalar.toUSize))
  tensorOfData (gerRowsRec 0 rows cols alpha x.data xOff xStrides y.data yOff yStrides
    A.data aOff aRowStrides aColStrides)

/-- Run-time body of `ArrayType.tensorGemm` (`beta • C + alpha • A B`), attached with
`@[implemented_by]`. Offsets and strides are `USize` (from `loopShape`/`loopStrides`) and
elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
of `C` is kept. -/
@[inline] unsafe def tensorGemmImpl {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod is ks) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod ks js) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Tensor K (Fin cn) :=
  let is := loopShape (is.toVector.map (·.toUSize))
  let js := loopShape (js.toVector.map (·.toUSize))
  let ks := loopShape (ks.toVector.map (·.toUSize))
  let aOff := amap.offset.toScalar.toUSize
  let aIStrides := loopStrides (amap.stride.fst.toVector.map (·.toScalar.toUSize))
  let aKStrides := loopStrides (amap.stride.snd.toVector.map (·.toScalar.toUSize))
  let bOff := bmap.offset.toScalar.toUSize
  let bKStrides := loopStrides (bmap.stride.fst.toVector.map (·.toScalar.toUSize))
  let bJStrides := loopStrides (bmap.stride.snd.toVector.map (·.toScalar.toUSize))
  let cOff := cmap.offset.toScalar.toUSize
  let cIStrides := loopStrides (cmap.stride.fst.toVector.map (·.toScalar.toUSize))
  let cJStrides := loopStrides (cmap.stride.snd.toVector.map (·.toScalar.toUSize))
  tensorOfData (gemmRowsRec 0 is js ks alpha beta 0 A.data aOff aIStrides aKStrides
    B.data bOff bJStrides bKStrides C.data cOff cIStrides cJStrides)

end Wrappers

end ArrayType

end NumLean
