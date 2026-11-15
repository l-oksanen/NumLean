module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Interface.TensorAlgebraLemmas
public import NumLean.Interface.Host.Internal.StridedTensorType
public import NumLean.Interface.Host.Internal.LayoutWalk

/-!
# Run-time bodies of the generic `TensorRingOps` instance

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Interface/Host/Internal/TensorAlgebra.lean`. They port the earlier
`Float64`-specific kernels to every storage:

* Offsets and strides are `USize`; bounds are `lcProof` (the layouts are in bounds, and arrays
  have fewer than `USize.size` elements at run time).
* The last axis is a count-down loop advancing the offsets by their strides (`…Strided`). The
  axes before it are run by `Tensor.walk1`/`walk2`/`walk3`
  (`NumLean/Interface/Host/Internal/LayoutWalk.lean`), which recurse on the profile and read the shape and the
  strides straight from the layout's `HTuple`s: at a literal profile the recursion unrolls and no
  array is built, and at rank 1 the call is the strided kernel alone. The matrix kernels nest the
  walks: `tensorGemv` walks the row group and, per row, the column group (`gemvRowsStrided`);
  `tensorGer` the rows and, per row, the columns (`gerRowsStrided`); `tensorGemm` the batch group
  with `walk3` over the three layouts (outermost), per batch entry the rows (`gemmBatchStrided`),
  per row the columns (`gemmRowsStrided`) and per entry the `k` group (`gemmColsStrided`). Each
  nested walk is inside the body of the outer one, and the helper that holds it is specialized on
  the inner profile.
* The batch group of `tensorGemm` is the first factor of the three layouts; a rank-0 batch
  (`.unit`) is one entry, and an operand shared by the batch has batch stride `0`.
* The flags of `tensorGemv`/`tensorGemm` are resolved once per call, outside all loops: `conjA`,
  `conjB` by a `match` in the wrapper into the operand maps (`fun a => a` or `star`), `beta` by
  `gemvWithBeta`/`gemmWithBeta` into the entry store `store : Ks → USize → K → Ks` (`uset y i (s + β *
  uget y i)` for `some β`, `uset y i s` for `none`, which does not read the destination). The maps
  and the store are specialization arguments of the loops, so each combination has its own loops with no branch on a
  flag and no closure call per element.
* The whole-tensor operations (`x + y`, `x - y`, `a • x`, `Axpy.axpy`, `dot`/`inner`,
  `Tensor/Algebra/Ops.lean`) flatten both operands to the rank-1 `Layout.id`, so a call is one call of the
  strided `USize` kernel and builds no heap object.
* The fresh outputs (`tensorGemvNew`, `tensorGemmNew`) push each entry in walk order onto an array allocated
  once with its final capacity, so they have no fill pass.
* The walks have the order of the logical `for_all` loops (outer axes first, the last leaf
  innermost), so reductions add in the same order and give the same floating-point results.
* Each element is combined exactly as in the `Vector` specification (`yᵢ + a * xᵢ`, `acc + star xᵢ
  * yᵢ`, `alpha * acc + β * cᵢⱼ` with `acc` folded left from `0` over `opA a * opB b`, …), so the
  results are bit-identical to it. Scalar constants (the `0` of the accumulators, `alpha`, `β`,
  `alpha * xᵢ` of `tensorGer`) are computed by the wrappers or per row and passed in, never written
  as literals inside the loops.
* Everything is `@[specialize]` (loops) or `@[inline]` (wrappers), so at a concrete storage the
  element access is its inline `uget`/`uset` and the arithmetic its scalar operations.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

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

/-- `acc + opA as[aIdx] * opB xs[xIdx] + …` (`count` terms, left to right): the inner sums of
`tensorGemv` and `tensorGemm`. `opA`/`opB` are the operand maps chosen by the conjugation flags
(`fun a => a` or `star`); they are specialization arguments, so at a call with literal maps the loop
has no closure call. -/
@[specialize] unsafe def mulAddStrided (opA opB : K → K) (as : Ks) (aIdx aStride : USize)
    (xs : Ks) (xIdx xStride : USize) (count : USize) (acc : K) : K :=
  if count == 0 then
    acc
  else
    mulAddStrided opA opB as (aIdx + aStride) aStride xs (xIdx + xStride) xStride (count - 1)
      (acc + opA (ArrayType.uget as aIdx lcProof) * opB (ArrayType.uget xs xIdx lcProof))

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
group of each entry with a third). The batch group of `tensorGemm` is walked by `walk3` outside
all of them, and its body (`gemmBatchStrided`) runs `count` batch entries. The nested walks are in
the bodies, so each is specialized on its own profile (`@[specialize rc]` etc.).

The conjugation flags and `beta` are resolved by the wrappers before any loop starts, into the
operand maps `opA opB : K → K` (`fun a => a` or `star`) and the entry store
`store : Ks → USize → K → Ks`, which writes the value `s = alpha * acc` of an entry into the
destination at an index (`uset y i (s + β * uget y i)` for `some β`, `uset y i s` for `none`). They are
specialization arguments of every loop below, so each of the flag combinations gets its own loops
with the maps inlined: no branch on a flag and no closure call per element. -/

/-- `acc + ∑ opA as[a] * opB xs[x]` over `shape` through two layouts, outer axes first: the inner
sums of `tensorGemv` and `tensorGemm`. -/
@[inline] unsafe def mulAddWalk {r : Rank} (opA opB : K → K) (shape : Shape r)
    (as : Ks) (aOff : USize) (aStrides : HTuple (HTuple Nat .leaf) r)
    (xs : Ks) (xOff : USize) (xStrides : HTuple (HTuple Nat .leaf) r) (acc : K) : K :=
  walk2 (fun aIdx aStride xIdx xStride count acc =>
      mulAddStrided opA opB as aIdx aStride xs xIdx xStride count acc)
    r shape aStrides xStrides aOff xOff acc

/-- `count` rows of `tensorGemv` along the last row axis:
`y := store y yIdx (alpha * (∑ⱼ opA A[aIdx + …] * x[…]))`, the inner sum over the column
group `cols` starting from `zero`. -/
@[specialize rc opA store] unsafe def gemvRowsStrided {rc : Rank} (opA : K → K)
    (store : Ks → USize → K → Ks) (cols : Shape rc)
    (aColStrides xStrides : HTuple (HTuple Nat .leaf) rc) (alpha zero : K)
    (A : Ks) (aIdx aRowStride : USize) (x : Ks) (xOff : USize)
    (y : Ks) (yIdx yStride : USize) (count : USize) : Ks :=
  if count == 0 then
    y
  else
    let acc := mulAddWalk opA (fun b => b) cols A aIdx aColStrides x xOff xStrides zero
    gemvRowsStrided opA store cols aColStrides xStrides alpha zero A (aIdx + aRowStride)
      aRowStride x xOff (store y yIdx (alpha * acc)) (yIdx + yStride) yStride (count - 1)

/-- `count` rows of `tensorGer` along the last row axis: the row factor `ax = alpha * x[xIdx]`
once per row, then the column group `cols` of the row through `axpyStrided`. -/
@[specialize rc] unsafe def gerRowsStrided {rc : Rank} (cols : Shape rc)
    (yStrides aColStrides : HTuple (HTuple Nat .leaf) rc) (alpha : K)
    (x : Ks) (xIdx xStride : USize) (y : Ks) (yOff : USize)
    (A : Ks) (aIdx aRowStride : USize) (count : USize) : Ks :=
  if count == 0 then
    A
  else
    let ax := alpha * ArrayType.uget x xIdx lcProof
    let A := walk2 (fun yIdx yStride aIdx aStride count A =>
        axpyStrided ax y yIdx yStride A aIdx aStride count)
      rc cols yStrides aColStrides yOff aIdx A
    gerRowsStrided cols yStrides aColStrides alpha x (xIdx + xStride) xStride y yOff
      A (aIdx + aRowStride) aRowStride (count - 1)

/-- `count` columns `j` of one row of `tensorGemm` along the last column axis:
`C := store C cIdx (alpha * (∑ₖ opA A[aOff + …] * opB B[bIdx + …]))`, the sum over the
`k` group `ks` starting from `zero`. -/
@[specialize rk opA opB store] unsafe def gemmColsStrided {rk : Rank} (opA opB : K → K)
    (store : Ks → USize → K → Ks) (ks : Shape rk)
    (aKStrides bKStrides : HTuple (HTuple Nat .leaf) rk) (alpha zero : K)
    (A : Ks) (aOff : USize) (B : Ks) (bIdx bJStride : USize)
    (C : Ks) (cIdx cJStride : USize) (count : USize) : Ks :=
  if count == 0 then
    C
  else
    let acc := mulAddWalk opA opB ks A aOff aKStrides B bIdx bKStrides zero
    gemmColsStrided opA opB store ks aKStrides bKStrides alpha zero A aOff B (bIdx + bJStride)
      bJStride (store C cIdx (alpha * acc)) (cIdx + cJStride) cJStride (count - 1)

/-- `count` rows of one batch entry of `tensorGemm` along the last row axis: the column group
`js` of each row through `gemmColsStrided`. `bOff` is the offset of the batch entry in `B`. -/
@[specialize rj rk opA opB store] unsafe def gemmRowsStrided {rj rk : Rank} (opA opB : K → K)
    (store : Ks → USize → K → Ks) (js : Shape rj) (ks : Shape rk)
    (bJStrides cJStrides : HTuple (HTuple Nat .leaf) rj)
    (aKStrides bKStrides : HTuple (HTuple Nat .leaf) rk) (alpha zero : K)
    (A : Ks) (aIdx aIStride : USize) (B : Ks) (bOff : USize)
    (C : Ks) (cIdx cIStride : USize) (count : USize) : Ks :=
  if count == 0 then
    C
  else
    let C := walk2 (fun bIdx bJStride cIdx cJStride count C =>
        gemmColsStrided opA opB store ks aKStrides bKStrides alpha zero A aIdx B bIdx bJStride
          C cIdx cJStride count)
      rj js bJStrides cJStrides bOff cIdx C
    gemmRowsStrided opA opB store js ks bJStrides cJStrides aKStrides bKStrides alpha zero
      A (aIdx + aIStride) aIStride B bOff C (cIdx + cIStride) cIStride (count - 1)

/-- `count` batch entries of `tensorGemm` along the last batch axis, the offsets of `A`, `B` and
`C` advancing by their batch strides (`0` for an operand shared by the batch). Each entry walks
its row group `is` through `gemmRowsStrided`. -/
@[specialize ri rj rk opA opB store] unsafe def gemmBatchStrided {ri rj rk : Rank}
    (opA opB : K → K) (store : Ks → USize → K → Ks) (is : Shape ri) (js : Shape rj) (ks : Shape rk)
    (aIStrides cIStrides : HTuple (HTuple Nat .leaf) ri)
    (bJStrides cJStrides : HTuple (HTuple Nat .leaf) rj)
    (aKStrides bKStrides : HTuple (HTuple Nat .leaf) rk) (alpha zero : K)
    (A : Ks) (aIdx aStride : USize) (B : Ks) (bIdx bStride : USize)
    (C : Ks) (cIdx cStride : USize) (count : USize) : Ks :=
  if count == 0 then
    C
  else
    let C := walk2 (fun aIdx aIStride cIdx cIStride count C =>
        gemmRowsStrided opA opB store js ks bJStrides cJStrides aKStrides bKStrides alpha zero
          A aIdx aIStride B bIdx C cIdx cIStride count)
      ri is aIStrides cIStrides aIdx cIdx C
    gemmBatchStrided opA opB store is js ks aIStrides cIStrides bJStrides cJStrides
      aKStrides bKStrides alpha zero A (aIdx + aStride) aStride B (bIdx + bStride) bStride
      C (cIdx + cStride) cStride (count - 1)

end Loops

/-! ### Matrix products with resolved flags

`gemvRun`/`gemmRun` run the loops for given operand maps and entry store, on the destination
storage `yData`/`cData` with its layout; `gemvWithBeta`/`gemmWithBeta` resolve `beta` into the store.
Both are `@[inline]`, so the `match` of `gemvDispatch`/`gemmDispatch` reaches the loops with literal
maps. -/

section Products

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K]

/-- The loops of `tensorGemv` for the operand map `opA` and the entry store `store`, on the
destination storage `yData` with the layout `ymap`. -/
@[inline] unsafe def gemvRun {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (opA : K → K) (store : Ks → USize → K → Ks) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (yData : Ks) (ymap : Layout rows h(yn)) : Ks :=
  let zero : K := 0
  let aColStrides := amap.stride.snd
  let xOff := xmap.offsetUSize
  walk2
    (fun aIdx aRowStride yIdx yStride count yData =>
      gemvRowsStrided opA store cols aColStrides xmap.stride alpha zero A.data aIdx aRowStride
        x.data xOff yData yIdx yStride count)
    ra rows amap.stride.fst ymap.stride amap.offsetUSize ymap.offsetUSize yData

/-- `gemvRun` with the store of `beta`: `uset y i (s + β * uget y i)` for `some β`, `uset y i s` (the
destination is not read) for `none`. -/
@[inline] unsafe def gemvWithBeta {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (opA : K → K) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (yData : Ks) (ymap : Layout rows h(yn)) : Ks :=
  match beta with
  | some β =>
    gemvRun opA (fun y i s => ArrayType.uset y i (s + β * ArrayType.uget y i lcProof) lcProof)
      alpha A amap x xmap yData ymap
  | none => gemvRun opA (fun y i s => ArrayType.uset y i s lcProof) alpha A amap x xmap yData ymap

/-- The loops of `tensorGemm` for the operand maps `opA`, `opB` and the entry store `store`, on the
destination storage `cData` with the layout `cmap`: `walk3` over the batch group `bs` (the first factor of the three layouts), each
batch entry through `gemmBatchStrided`. A rank-0 batch is one entry. -/
@[inline] unsafe def gemmRun {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (opA opB : K → K) (store : Ks → USize → K → Ks) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (cData : Ks) (cmap : Layout (.prod bs (.prod is js)) h(cn)) : Ks :=
  let zero : K := 0
  let aIStrides := amap.stride.snd.fst
  let aKStrides := amap.stride.snd.snd
  let bKStrides := bmap.stride.snd.fst
  let bJStrides := bmap.stride.snd.snd
  let cIStrides := cmap.stride.snd.fst
  let cJStrides := cmap.stride.snd.snd
  walk3
    (fun aIdx aStride bIdx bStride cIdx cStride count cData =>
      gemmBatchStrided opA opB store is js ks aIStrides cIStrides bJStrides cJStrides
        aKStrides bKStrides alpha zero A.data aIdx aStride B.data bIdx bStride
        cData cIdx cStride count)
    rb bs amap.stride.fst bmap.stride.fst cmap.stride.fst
    amap.offsetUSize bmap.offsetUSize cmap.offsetUSize cData

/-- `gemmRun` with the store of `beta`: `uset c i (s + β * uget c i)` for `some β`, `uset c i s` (the
destination is not read) for `none`. -/
@[inline] unsafe def gemmWithBeta {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (opA opB : K → K) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (cData : Ks) (cmap : Layout (.prod bs (.prod is js)) h(cn)) : Ks :=
  match beta with
  | some β =>
    gemmRun opA opB
      (fun c i s => ArrayType.uset c i (s + β * ArrayType.uget c i lcProof) lcProof)
      alpha A amap B bmap cData cmap
  | none =>
    gemmRun opA opB (fun c i s => ArrayType.uset c i s lcProof) alpha A amap B bmap cData cmap

end Products

/-! ### Wrappers with the signatures of the logical definitions -/

section Wrappers

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] [Star K]

/-- The flag of a conjugated operand, resolved once per call: `k` is run with the operand map
`fun a => a` (`conjA = false`) or `star` (`conjA = true`). `@[macro_inline]`, so that with a literal
`k` each branch reaches the loops with a literal map, which `gemvRun` specialises on. (With
`@[inline]` the compiler keeps `k` as a local function used in several branches, calls it through a
closure, and the loops lose their specialisation: 20-60 times slower.) -/
@[macro_inline] unsafe def gemvDispatch (conjA : Bool) (k : (K → K) → Ks) : Ks :=
  match conjA with
  | false => k (fun a => a)
  | true => k star

/-- `gemvDispatch` for the two operands of a product: `k` is run with the operand maps of the four
flag pairs, `fun a => a` or `star` for each. -/
@[macro_inline] unsafe def gemmDispatch (conjA conjB : Bool) (k : (K → K) → (K → K) → Ks) :
    Ks :=
  match conjA, conjB with
  | false, false => k (fun a => a) (fun b => b)
  | false, true => k (fun a => a) star
  | true, false => k star (fun b => b)
  | true, true => k star star

/-- Run-time body of `ArrayType.tensorSum` (sum of the elements of a layout), attached with
`@[implemented_by]`. The layouts are read by `walk1`; offsets, strides and bounds are as in the
module doc. -/
@[inline] unsafe def tensorSumImpl {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  walk1 (fun off stride count acc => sumStrided xs.data off stride count acc)
    r shape xmap.stride xmap.offsetUSize 0

/-- Run-time body of `ArrayType.tensorAxpy` (`y + a • x` through two layouts), attached with
`@[implemented_by]`. The layouts are read by `walk2`; offsets, strides and bounds are as in the
module doc. The result is wrapped by `tensorOfData`, which trusts that the size of `ys` is kept. -/
@[inline] unsafe def tensorAxpyImpl {r : Rank} {m n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Tensor K (Fin m) :=
  tensorOfData <| walk2
    (fun xIdx xStride yIdx yStride count yData =>
      axpyStrided a xs.data xIdx xStride yData yIdx yStride count)
    r shape xmap.stride ymap.stride xmap.offsetUSize ymap.offsetUSize
    ys.data

/-- Run-time body of `ArrayType.tensorAxpySelf` (axpy within one storage), attached with
`@[implemented_by]`. The layouts are read by `walk2`; offsets, strides and bounds are as in the
module doc. The result is wrapped by `tensorOfData`, which trusts that the size is kept; the
disjointness hypothesis makes the in-place updates agree with the logical function. -/
@[inline] unsafe def tensorAxpySelfImpl {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (data : Tensor K (Fin n)) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Tensor K (Fin n) :=
  tensorOfData <| walk2
    (fun srcIdx srcStride dstIdx dstStride count buf =>
      axpySelfStrided a buf srcIdx srcStride dstIdx dstStride count)
    r shape srcMap.stride dstMap.stride srcMap.offsetUSize
    dstMap.offsetUSize data.data

/-- Run-time body of `ArrayType.tensorScal` (scaling through a layout), attached with
`@[implemented_by]`. The layouts are read by `walk1`; offsets, strides and bounds are as in the
module doc. The result is wrapped by `tensorOfData`, which trusts that the size is kept. -/
@[inline] unsafe def tensorScalImpl {r : Rank} {n : Nat} {shape : Shape r} (a : K)
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Tensor K (Fin n) :=
  tensorOfData <| walk1 (fun idx stride count xData => scalStrided a xData idx stride count)
    r shape xmap.stride xmap.offsetUSize xs.data

/-- Run-time body of `ArrayType.tensorDot` (inner product of two layouts), attached with
`@[implemented_by]`. The layouts are read by `walk2`; offsets, strides and bounds are as in the
module doc. -/
@[inline] unsafe def tensorDotImpl {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : K :=
  walk2
    (fun xIdx xStride yIdx yStride count acc =>
      dotStrided xs.data xIdx xStride ys.data yIdx yStride count acc)
    r shape xmap.stride ymap.stride xmap.offsetUSize ymap.offsetUSize 0

/-- Run-time body of `ArrayType.tensorMul` (pointwise product into the layout of `ys`), attached
with `@[implemented_by]`. The layouts are read by `walk2`; offsets, strides and bounds are as in the
module doc. The result is wrapped by `tensorOfData`, which trusts that the size of `ys` is kept. -/
@[inline] unsafe def tensorMulImpl {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Tensor K (Fin m) :=
  tensorOfData <| walk2
    (fun xIdx xStride yIdx yStride count yData =>
      mulStrided xs.data xIdx xStride yData yIdx yStride count)
    r shape xmap.stride ymap.stride xmap.offsetUSize ymap.offsetUSize
    ys.data

/-- Run-time body of `ArrayType.tensorGemv` (`y ← alpha * op(A) x + beta * y`, `op(A)` conjugated
when `conjA`), attached with `@[implemented_by]`. The flag is resolved once per call by
`gemvDispatch` into the operand map, and `beta` into the entry store by `gemvWithBeta`, before any
loop starts; the loops are `gemvRun`. Offsets, strides and bounds are as in the module doc. The
result is wrapped by `tensorOfData`, which trusts that the size of `y` is kept. -/
@[inline] unsafe def tensorGemvImpl {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Tensor K (Fin yn) :=
  tensorOfData <|
    gemvDispatch conjA fun opA => gemvWithBeta opA alpha beta A amap x xmap y.data ymap

/-- Run-time body of `ArrayType.tensorGer` (rank-one update of `A`), attached with
`@[implemented_by]`. The layouts are read by nested `walk2`s; offsets, strides and bounds are as in
the module doc. The result is wrapped by `tensorOfData`, which trusts that the size of
`A` is kept. -/
@[inline] unsafe def tensorGerImpl {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr}
    {cols : Shape rc} (alpha : K)
    (x : Tensor K (Fin xn)) (xmap : Layout rows h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn))
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Tensor K (Fin an) :=
  let aColStrides := amap.stride.snd
  let yOff := ymap.offsetUSize
  tensorOfData <| walk2
    (fun xIdx xStride aIdx aRowStride count aData =>
      gerRowsStrided cols ymap.stride aColStrides alpha x.data xIdx xStride y.data yOff
        aData aIdx aRowStride count)
    rr rows xmap.stride amap.stride.fst xmap.offsetUSize
    amap.offsetUSize A.data

/-- Run-time body of `ArrayType.tensorGemm` (`C[b] ← alpha * op(A[b]) op(B[b]) + beta * C[b]` for
every batch index `b`, `op` conjugating when `conjA`/`conjB`), attached with `@[implemented_by]`.
The flags are resolved once per call by `gemmDispatch` into the operand maps, and
`beta` into the entry store by `gemmWithBeta`, before any loop starts; the loops are `gemmRun`
(the batch group outermost, through `walk3`). Offsets, strides and bounds are as in the module
doc. The result is wrapped by `tensorOfData`, which trusts that the size of `C` is kept. -/
@[inline] unsafe def tensorGemmImpl {an bn cn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : Tensor K (Fin cn)) (cmap : Layout (.prod bs (.prod is js)) h(cn))
    (_hcmap : cmap.Injective) : Tensor K (Fin cn) :=
  tensorOfData <|
    gemmDispatch conjA conjB fun opA opB =>
      gemmWithBeta opA opB alpha beta A amap B bmap C.data cmap

/-- Run-time body of `ArrayType.tensorGemvNew` (`alpha * op(A) x` into a fresh dense output, `op(A)`
conjugated when `conjA`), attached with `@[implemented_by]`. The flag is resolved once per call by
`gemvDispatch` into the operand map. The result is allocated once, empty, with capacity `rows.numel`; the
loops are `gemvRun` at the row-major layout of `rows` with `store := push`, so no zero fill and no
read of the destination.

Trusted, as in `layoutGatherImpl`: the walks visit the rows `i` in row-major order (outer axes
first, the last leaf innermost) and push once per row, so the `k`-th push is entry `k`, which is the
entry at the row-major flat index `k` of the output layout. An empty row shape pushes nothing, so
the size of the result is `rows.numel` (`tensorOfData`). -/
@[inline] unsafe def tensorGemvNewImpl {an xn : Nat} {ra rc : Rank} {rows : Shape ra}
    {cols : Shape rc} (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an))
    (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) : Tensor K (Fin rows.numel) :=
  let dst : Ks := ArrayType.emptyWithCapacity rows.numel
  let ymap := FinHTupleMap.rowMajorMap rows
  tensorOfData <|
    gemvDispatch conjA fun opA =>
      gemvRun opA (fun y _ s => ArrayType.push y s) alpha A amap x xmap dst ymap

/-- Run-time body of `ArrayType.tensorGemmNew` (`alpha * op(A[b]) op(B[b])` for every batch index
`b`, into a fresh dense output), attached with `@[implemented_by]`. The flags are resolved once per
call by `gemmDispatch` into the operand maps. The result is allocated once, empty, with capacity
`(bs.prod (is.prod js)).numel`; the loops are `gemmRun` at the row-major layout of
`bs.prod (is.prod js)` with `store := push`, so no zero fill and no read of the destination.

Trusted, as in `layoutGatherImpl`: the walks visit `(b, i, j)` in row-major order (the batch
outermost, outer axes first, the last leaf innermost) and push once per entry, so the `k`-th push is
entry `k`, which is the entry at the row-major flat index `k` of the output layout. An empty shape
(any extent `0` in `bs`, `is` or `js`) pushes nothing, so the size of the result is
`(bs.prod (is.prod js)).numel` (`tensorOfData`); an empty `ks` still pushes `0`s. -/
@[inline] unsafe def tensorGemmNewImpl {an bn : Nat} {rb ri rj rk : Rank}
    {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : Tensor K (Fin bn)) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    Tensor K (Fin (bs.prod (is.prod js)).numel) :=
  let dst : Ks := ArrayType.emptyWithCapacity (bs.prod (is.prod js)).numel
  let cmap := FinHTupleMap.rowMajorMap (bs.prod (is.prod js))
  tensorOfData <|
    gemmDispatch conjA conjB fun opA opB =>
      gemmRun opA opB (fun c _ s => ArrayType.push c s) alpha A amap B bmap dst cmap

end Wrappers

end ArrayType

end NumLean
