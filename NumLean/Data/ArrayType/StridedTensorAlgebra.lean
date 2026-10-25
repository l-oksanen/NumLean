module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Data.ArrayType.StridedTensorType
public import NumLean.Data.Tensor.LayoutWalk

/-!
# Run-time bodies of the generic `TensorRingOps` instance

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Data/ArrayType/TensorAlgebra.lean`. They port the earlier
`Float64`-specific kernels to every storage:

* Offsets and strides are `USize`; bounds are `lcProof` (the layouts are in bounds, and arrays
  have fewer than `USize.size` elements at run time).
* The last axis is a count-down loop advancing the offsets by their strides (`…Strided`). The
  axes before it are run by `Tensor.walk1`/`walk2` (`NumLean/Data/Tensor/LayoutWalk.lean`), which
  recurse on the profile and read the shape and the strides straight from the layout's `HTuple`s:
  at a literal profile the recursion unrolls and no array is built, and at rank 1 the call is the
  strided kernel alone. The matrix kernels nest the walks: `tensorGemv` walks the row group and,
  per row, the column group (`gemvRowsStrided`); `tensorGer` the rows and, per row, the columns
  (`gerRowsStrided`); `tensorGemm` the rows, per row the columns (`gemmRowsStrided`) and per entry
  the `k` group (`gemmColsStrided`). Each nested walk is inside the body of the outer one, and the
  helper that holds it is specialized on the inner profile.
* The walks have the order of the logical `for_all` loops (outer axes first, the last leaf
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

/-! ### Matrix kernels

The row group is walked by `walk2` in the wrappers; its body (`…RowsStrided`) runs `count` rows
and walks the column group of each row with a nested `walk2` (and, for `tensorGemm`, the `k`
group of each entry with a third). The nested walks are in the bodies, so each is specialized on
its own profile (`@[specialize rc]` etc.). -/

/-- `acc + ∑ as[a] * xs[x]` over `shape` through two layouts, outer axes first: the inner sums of
`tensorGemv` and `tensorGemm`. -/
@[inline] unsafe def mulAddWalk {r : Rank} (shape : Shape r)
    (as : Ks) (aOff : USize) (aStrides : HTuple (HTuple Nat .leaf) r)
    (xs : Ks) (xOff : USize) (xStrides : HTuple (HTuple Nat .leaf) r) (acc : K) : K :=
  walk2 (fun aIdx aStride xIdx xStride count acc =>
      mulAddStrided as aIdx aStride xs xIdx xStride count acc)
    r shape aStrides xStrides aOff xOff acc

/-- `count` rows of `tensorGemv` along the last row axis: `y[yIdx] := alpha * (∑ⱼ A[aIdx + …] *
x[…]) + beta * y[yIdx]`, the inner sum over the column group `cols` starting from `zero`. -/
@[specialize rc] unsafe def gemvRowsStrided {rc : Rank} (cols : Shape rc)
    (aColStrides xStrides : HTuple (HTuple Nat .leaf) rc) (alpha beta zero : K)
    (A : Ks) (aIdx aRowStride : USize) (x : Ks) (xOff : USize)
    (y : Ks) (yIdx yStride : USize) (count : USize) : Ks :=
  if count == 0 then
    y
  else
    let acc := mulAddWalk cols A aIdx aColStrides x xOff xStrides zero
    let v := alpha * acc + beta * ArrayType.uget y yIdx lcProof
    gemvRowsStrided cols aColStrides xStrides alpha beta zero A (aIdx + aRowStride) aRowStride
      x xOff (ArrayType.uset y yIdx v lcProof) (yIdx + yStride) yStride (count - 1)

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

/-- `count` rows of `tensorGer` along the last row axis: the row factor `ax = alpha * x[xIdx]`
once per row, then the column group `cols` of the row through `gerColsStrided`. -/
@[specialize rc] unsafe def gerRowsStrided {rc : Rank} (cols : Shape rc)
    (yStrides aColStrides : HTuple (HTuple Nat .leaf) rc) (alpha : K)
    (x : Ks) (xIdx xStride : USize) (y : Ks) (yOff : USize)
    (A : Ks) (aIdx aRowStride : USize) (count : USize) : Ks :=
  if count == 0 then
    A
  else
    let ax := alpha * ArrayType.uget x xIdx lcProof
    let A := walk2 (fun yIdx yStride aIdx aStride count A =>
        gerColsStrided ax y yIdx yStride A aIdx aStride count)
      rc cols yStrides aColStrides yOff aIdx A
    gerRowsStrided cols yStrides aColStrides alpha x (xIdx + xStride) xStride y yOff
      A (aIdx + aRowStride) aRowStride (count - 1)

/-- `count` columns `j` of one row of `tensorGemm` along the last column axis:
`C[cIdx] := alpha * (∑ₖ A[aOff + …] * B[bIdx + …]) + beta * C[cIdx]`, the sum over the `k`
group `ks` starting from `zero`. -/
@[specialize rk] unsafe def gemmColsStrided {rk : Rank} (ks : Shape rk)
    (aKStrides bKStrides : HTuple (HTuple Nat .leaf) rk) (alpha beta zero : K)
    (A : Ks) (aOff : USize) (B : Ks) (bIdx bJStride : USize)
    (C : Ks) (cIdx cJStride : USize) (count : USize) : Ks :=
  if count == 0 then
    C
  else
    let acc := mulAddWalk ks A aOff aKStrides B bIdx bKStrides zero
    let v := alpha * acc + beta * ArrayType.uget C cIdx lcProof
    gemmColsStrided ks aKStrides bKStrides alpha beta zero A aOff B (bIdx + bJStride) bJStride
      (ArrayType.uset C cIdx v lcProof) (cIdx + cJStride) cJStride (count - 1)

/-- `count` rows of `tensorGemm` along the last row axis: the column group `js` of each row
through `gemmColsStrided`. -/
@[specialize rj rk] unsafe def gemmRowsStrided {rj rk : Rank} (js : Shape rj) (ks : Shape rk)
    (bJStrides cJStrides : HTuple (HTuple Nat .leaf) rj)
    (aKStrides bKStrides : HTuple (HTuple Nat .leaf) rk) (alpha beta zero : K)
    (A : Ks) (aIdx aIStride : USize) (B : Ks) (bOff : USize)
    (C : Ks) (cIdx cIStride : USize) (count : USize) : Ks :=
  if count == 0 then
    C
  else
    let C := walk2 (fun bIdx bJStride cIdx cJStride count C =>
        gemmColsStrided ks aKStrides bKStrides alpha beta zero A aIdx B bIdx bJStride
          C cIdx cJStride count)
      rj js bJStrides cJStrides bOff cIdx C
    gemmRowsStrided js ks bJStrides cJStrides aKStrides bKStrides alpha beta zero
      A (aIdx + aIStride) aIStride B bOff C (cIdx + cIStride) cIStride (count - 1)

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
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by nested `walk2`s,
and elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
of `y` is kept. -/
@[inline] unsafe def tensorGemvImpl {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (alpha beta : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Tensor K (Fin yn) :=
  let zero : K := 0
  let aColStrides := amap.stride.snd
  let xOff := xmap.offset.toScalar.toUSize
  tensorOfData <| walk2
    (fun aIdx aRowStride yIdx yStride count yData =>
      gemvRowsStrided cols aColStrides xmap.stride alpha beta zero A.data aIdx aRowStride
        x.data xOff yData yIdx yStride count)
    ra rows amap.stride.fst ymap.stride amap.offset.toScalar.toUSize
    ymap.offset.toScalar.toUSize y.data

/-- Run-time body of `ArrayType.tensorGer` (rank-one update of `A`), attached with
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by nested `walk2`s,
and elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
have fewer than `USize.size` elements and the offsets stay in range by the layout hypotheses
of the logical function. The result is wrapped by `tensorOfData`, which trusts that the size
of `A` is kept. -/
@[inline] unsafe def tensorGerImpl {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr}
    {cols : Shape rc} (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Tensor K (Fin an) :=
  let aColStrides := amap.stride.snd
  let yOff := ymap.offset.toScalar.toUSize
  tensorOfData <| walk2
    (fun xIdx xStride aIdx aRowStride count aData =>
      gerRowsStrided cols ymap.stride aColStrides alpha x.data xIdx xStride y.data yOff
        aData aIdx aRowStride count)
    rr rows xmap.stride amap.stride.fst xmap.offset.toScalar.toUSize
    amap.offset.toScalar.toUSize A.data

/-- Run-time body of `ArrayType.tensorGemm` (`beta • C + alpha • A B`), attached with
`@[implemented_by]`. Offsets and strides are `USize`, read from the layouts by nested `walk2`s,
and elements are read with `ArrayType.uget`/`uset` with `lcProof` bounds: sound because arrays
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
  let zero : K := 0
  let aKStrides := amap.stride.snd
  let bKStrides := bmap.stride.fst
  let bJStrides := bmap.stride.snd
  let cJStrides := cmap.stride.snd
  let bOff := bmap.offset.toScalar.toUSize
  tensorOfData <| walk2
    (fun aIdx aIStride cIdx cIStride count cData =>
      gemmRowsStrided js ks bJStrides cJStrides aKStrides bKStrides alpha beta zero
        A.data aIdx aIStride B.data bOff cData cIdx cIStride count)
    ri is amap.stride.fst cmap.stride.fst amap.offset.toScalar.toUSize
    cmap.offset.toScalar.toUSize C.data

end Wrappers

end ArrayType

end NumLean
