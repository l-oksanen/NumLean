module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.VectorType
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Data.Scalars.Complex64.NativeKernels
public import NumLean.Data.Tensor.LoopShape

@[expose] public section

namespace NumLean
namespace Complex64Vector

set_option backward.do.legacy false

open Tensor VectorType

@[inline]
unsafe def pairIndex (i : USize) : USize := 2 * i

@[inline]
unsafe def usetData (xs : Complex64Vector n) (i : USize) (x : Float) : Complex64Vector n :=
  ⟨xs.data.uset i x lcProof, by simpa using xs.size_data⟩

/-- Packed ordered scatter-add.  Traversal is outer-to-inner logical-layout order. -/
unsafe def tensorScatterAddImplRec {r} (dim : Nat) (shape : Vector USize r)
    (src : FloatArray) (srcOff : USize) (srcStrides : Vector USize r)
    (dst : Complex64Vector n) (dstOff : USize) (dstStrides : Vector USize r) :
    Complex64Vector n := Id.run do
  let mut dst := dst
  if r = 0 then
    let srcIdx := pairIndex srcOff
    let dstIdx := pairIndex dstOff
    dst := usetData dst dstIdx (dst.data.uget dstIdx lcProof + src.uget srcIdx lcProof)
    dst := usetData dst (dstIdx + 1)
      (dst.data.uget (dstIdx + 1) lcProof + src.uget (srcIdx + 1) lcProof)
  else if dim < r then
    let size := shape[dim]!
    let srcStride := srcStrides[dim]!
    let dstStride := dstStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        dst := tensorScatterAddImplRec (dim + 1) shape
          src (srcOff + i * srcStride) srcStrides
          dst (dstOff + i * dstStride) dstStrides
    else if dim == r - 1 then
      for_all i in 0...size do
        let srcIdx := pairIndex (srcOff + i * srcStride)
        let dstIdx := pairIndex (dstOff + i * dstStride)
        dst := usetData dst dstIdx (dst.data.uget dstIdx lcProof + src.uget srcIdx lcProof)
        dst := usetData dst (dstIdx + 1)
          (dst.data.uget (dstIdx + 1) lcProof + src.uget (srcIdx + 1) lcProof)
  return dst

unsafe def tensorScatterAddImpl {r} {m n : Nat} {shape : Shape r}
    (src : Complex64Vector n) (srcMap : Layout shape h(n))
    (dst : Complex64Vector m) (dstMap : Layout shape h(m)) : Complex64Vector m :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := loopStrides (srcMap.stride.toVector.map (·.toScalar.toUSize))
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := loopStrides (dstMap.stride.toVector.map (·.toScalar.toUSize))
  tensorScatterAddImplRec 0 shape src.data srcOff srcStrides dst dstOff dstStrides

unsafe def tensorSumImplRec {r} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r) (acc : Complex64) :
    Complex64 := Id.run do
  let mut acc := acc
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        acc := tensorSumImplRec (dim + 1) shape xs (xOff + i * xStride) xStrides acc
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := pairIndex (xOff + i * xStride)
        acc := ⟨acc.re + xs.uget xIdx lcProof, acc.im + xs.uget (xIdx + 1) lcProof⟩
  return acc

unsafe def tensorSumImpl {r} {n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n)) : Complex64 :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  tensorSumImplRec 0 shape xs.data xOff xStrides 0

unsafe def tensorAxpyImplRec {r} (dim : Nat) (shape : Vector USize r) (a : Complex64)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : Complex64Vector m) (yOff : USize) (yStrides : Vector USize r) :
    Complex64Vector m := Id.run do
  let mut ys := ys
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        ys := tensorAxpyImplRec (dim + 1) shape a
          xs (xOff + i * xStride) xStrides ys (yOff + i * yStride) yStrides
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := pairIndex (xOff + i * xStride)
        let yIdx := pairIndex (yOff + i * yStride)
        let xRe := xs.uget xIdx lcProof
        let xIm := xs.uget (xIdx + 1) lcProof
        let yRe := ys.data.uget yIdx lcProof
        let yIm := ys.data.uget (yIdx + 1) lcProof
        let axRe := a.re * xRe - a.im * xIm
        let axIm := a.re * xIm + a.im * xRe
        ys := usetData ys yIdx (yRe + axRe)
        ys := usetData ys (yIdx + 1) (yIm + axIm)
  return ys

unsafe def tensorAxpyImpl {r} {m n : Nat} {shape : Shape r} (a : Complex64)
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Complex64Vector m :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorAxpyImplRec 0 shape a xs.data xOff xStrides ys yOff yStrides

unsafe def tensorAxpySelfImpl {r} {n : Nat} {shape : Shape r} (a : Complex64)
    (data : Complex64Vector n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Complex64Vector n :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := loopStrides (srcMap.stride.toVector.map (·.toScalar.toUSize))
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := loopStrides (dstMap.stride.toVector.map (·.toScalar.toUSize))
  tensorAxpyImplRec 0 shape a data.data srcOff srcStrides data dstOff dstStrides

unsafe def tensorScalImplRec {r} (dim : Nat) (shape : Vector USize r) (a : Complex64)
    (xs : Complex64Vector n) (xOff : USize) (xStrides : Vector USize r) :
    Complex64Vector n := Id.run do
  let mut xs := xs
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        xs := tensorScalImplRec (dim + 1) shape a xs (xOff + i * xStride) xStrides
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := pairIndex (xOff + i * xStride)
        let xRe := xs.data.uget xIdx lcProof
        let xIm := xs.data.uget (xIdx + 1) lcProof
        xs := usetData xs xIdx (a.re * xRe - a.im * xIm)
        xs := usetData xs (xIdx + 1) (a.re * xIm + a.im * xRe)
  return xs

unsafe def tensorScalImpl {r} {n : Nat} {shape : Shape r} (a : Complex64)
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Complex64Vector n :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  tensorScalImplRec 0 shape a xs xOff xStrides

unsafe def tensorDotImplRec {r} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : FloatArray) (yOff : USize) (yStrides : Vector USize r) (acc : Complex64) :
    Complex64 := Id.run do
  let mut acc := acc
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        acc := tensorDotImplRec (dim + 1) shape
          xs (xOff + i * xStride) xStrides ys (yOff + i * yStride) yStrides acc
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := pairIndex (xOff + i * xStride)
        let yIdx := pairIndex (yOff + i * yStride)
        let xRe := xs.uget xIdx lcProof
        let xIm := xs.uget (xIdx + 1) lcProof
        let yRe := ys.uget yIdx lcProof
        let yIm := ys.uget (yIdx + 1) lcProof
        let productRe := xRe * yRe - xIm * yIm
        let productIm := xRe * yIm + xIm * yRe
        acc := ⟨acc.re + productRe, acc.im + productIm⟩
  return acc

/-- `tensorDotImplRec` with the `x` entries conjugated: `acc + star x * y`, written as the
reference evaluates it (`star ⟨a, b⟩ = ⟨a, -b⟩`, then the complex product), so the result is
bit-identical to `Complex64Vector.tensorDot`. -/
unsafe def tensorCDotImplRec {r} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : FloatArray) (yOff : USize) (yStrides : Vector USize r) (acc : Complex64) :
    Complex64 := Id.run do
  let mut acc := acc
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        acc := tensorCDotImplRec (dim + 1) shape
          xs (xOff + i * xStride) xStrides ys (yOff + i * yStride) yStrides acc
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := pairIndex (xOff + i * xStride)
        let yIdx := pairIndex (yOff + i * yStride)
        let xRe := xs.uget xIdx lcProof
        let xIm := -xs.uget (xIdx + 1) lcProof
        let yRe := ys.uget yIdx lcProof
        let yIm := ys.uget (yIdx + 1) lcProof
        let productRe := xRe * yRe - xIm * yIm
        let productIm := xRe * yIm + xIm * yRe
        acc := ⟨acc.re + productRe, acc.im + productIm⟩
  return acc

/-- Sesquilinear dot (Lean baseline of the native kernel): `x` is conjugated. -/
unsafe def tensorDotImpl {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m)) : Complex64 :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorCDotImplRec 0 shape xs.data xOff xStrides ys.data yOff yStrides 0

unsafe def tensorMulImplRec {r} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : Complex64Vector m) (yOff : USize) (yStrides : Vector USize r) :
    Complex64Vector m := Id.run do
  let mut ys := ys
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        ys := tensorMulImplRec (dim + 1) shape
          xs (xOff + i * xStride) xStrides ys (yOff + i * yStride) yStrides
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := pairIndex (xOff + i * xStride)
        let yIdx := pairIndex (yOff + i * yStride)
        let xRe := xs.uget xIdx lcProof
        let xIm := xs.uget (xIdx + 1) lcProof
        let yRe := ys.data.uget yIdx lcProof
        let yIm := ys.data.uget (yIdx + 1) lcProof
        ys := usetData ys yIdx (yRe * xRe - yIm * xIm)
        ys := usetData ys (yIdx + 1) (yRe * xIm + yIm * xRe)
  return ys

unsafe def tensorMulImpl {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Complex64Vector m :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorMulImplRec 0 shape xs.data xOff xStrides ys yOff yStrides

unsafe def tensorGemvRowsImplRec {rr rc} (dim : Nat)
    (rows : Vector USize rr) (cols : Vector USize rc) (alpha beta : Complex64)
    (A : FloatArray) (aOff : USize) (aRowStrides : Vector USize rr) (aColStrides : Vector USize rc)
    (x : FloatArray) (xOff : USize) (xStrides : Vector USize rc)
    (y : Complex64Vector n) (yOff : USize) (yStrides : Vector USize rr) :
    Complex64Vector n := Id.run do
  let mut y := y
  if dim < rr then
    let size := rows[dim]!
    let aRowStride := aRowStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < rr - 1 then
      for_all i in 0...size do
        y := tensorGemvRowsImplRec (dim + 1) rows cols alpha beta
          A (aOff + i * aRowStride) aRowStrides aColStrides
          x xOff xStrides y (yOff + i * yStride) yStrides
    else if dim == rr - 1 then
      for_all i in 0...size do
        let aBase := aOff + i * aRowStride
        let yIdx := pairIndex (yOff + i * yStride)
        let acc := tensorDotImplRec 0 cols A aBase aColStrides x xOff xStrides 0
        let yRe := y.data.uget yIdx lcProof
        let yIm := y.data.uget (yIdx + 1) lcProof
        let alphaAccRe := alpha.re * acc.re - alpha.im * acc.im
        let alphaAccIm := alpha.re * acc.im + alpha.im * acc.re
        let betaYRe := beta.re * yRe - beta.im * yIm
        let betaYIm := beta.re * yIm + beta.im * yRe
        y := usetData y yIdx (alphaAccRe + betaYRe)
        y := usetData y (yIdx + 1) (alphaAccIm + betaYIm)
  return y

unsafe def tensorGemvImpl {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Complex64)
    (A : Complex64Vector an) (amap : Layout (.prod rows cols) h(an))
    (x : Complex64Vector xn) (xmap : Layout cols h(xn))
    (y : Complex64Vector yn) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Complex64Vector yn :=
  let rows := loopShape (rows.toVector.map (·.toUSize))
  let cols := loopShape (cols.toVector.map (·.toUSize))
  let aOff := amap.offset.toScalar.toUSize
  let aRowStrides := loopStrides (amap.stride.fst.toVector.map (·.toScalar.toUSize))
  let aColStrides := loopStrides (amap.stride.snd.toVector.map (·.toScalar.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorGemvRowsImplRec 0 rows cols alpha beta
    A.data aOff aRowStrides aColStrides x.data xOff xStrides y yOff yStrides

unsafe def tensorGerColsImplRec {rc} (dim : Nat) (cols : Vector USize rc)
    (alpha : Complex64) (xRe xIm : Float)
    (y : FloatArray) (yOff : USize) (yStrides : Vector USize rc)
    (A : Complex64Vector n) (aOff : USize) (aColStrides : Vector USize rc) :
    Complex64Vector n := Id.run do
  let mut A := A
  if dim < rc then
    let size := cols[dim]!
    let yStride := yStrides[dim]!
    let aColStride := aColStrides[dim]!
    if dim < rc - 1 then
      for_all j in 0...size do
        A := tensorGerColsImplRec (dim + 1) cols alpha xRe xIm
          y (yOff + j * yStride) yStrides A (aOff + j * aColStride) aColStrides
    else if dim == rc - 1 then
      for_all j in 0...size do
        let yIdx := pairIndex (yOff + j * yStride)
        let aIdx := pairIndex (aOff + j * aColStride)
        let yRe := y.uget yIdx lcProof
        let yIm := y.uget (yIdx + 1) lcProof
        let aRe := A.data.uget aIdx lcProof
        let aIm := A.data.uget (aIdx + 1) lcProof
        let axRe := alpha.re * xRe - alpha.im * xIm
        let axIm := alpha.re * xIm + alpha.im * xRe
        let productRe := axRe * yRe - axIm * yIm
        let productIm := axRe * yIm + axIm * yRe
        A := usetData A aIdx (aRe + productRe)
        A := usetData A (aIdx + 1) (aIm + productIm)
  return A

unsafe def tensorGerRowsImplRec {rr rc} (dim : Nat)
    (rows : Vector USize rr) (cols : Vector USize rc) (alpha : Complex64)
    (x : FloatArray) (xOff : USize) (xStrides : Vector USize rr)
    (y : FloatArray) (yOff : USize) (yStrides : Vector USize rc)
    (A : Complex64Vector n) (aOff : USize) (aRowStrides : Vector USize rr) (aColStrides : Vector USize rc) :
    Complex64Vector n := Id.run do
  let mut A := A
  if dim < rr then
    let size := rows[dim]!
    let xStride := xStrides[dim]!
    let aRowStride := aRowStrides[dim]!
    if dim < rr - 1 then
      for_all i in 0...size do
        A := tensorGerRowsImplRec (dim + 1) rows cols alpha
          x (xOff + i * xStride) xStrides y yOff yStrides
          A (aOff + i * aRowStride) aRowStrides aColStrides
    else if dim == rr - 1 then
      for_all i in 0...size do
        let xIdx := pairIndex (xOff + i * xStride)
        let aBase := aOff + i * aRowStride
        A := tensorGerColsImplRec 0 cols alpha (x.uget xIdx lcProof) (x.uget (xIdx + 1) lcProof)
          y yOff yStrides A aBase aColStrides
  return A

unsafe def tensorGerImpl {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : Complex64)
    (x : Complex64Vector xn) (xmap : Layout rows h(xn))
    (y : Complex64Vector yn) (ymap : Layout cols h(yn))
    (A : Complex64Vector an) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Complex64Vector an :=
  let rows := loopShape (rows.toVector.map (·.toUSize))
  let cols := loopShape (cols.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  let aOff := amap.offset.toScalar.toUSize
  let aRowStrides := loopStrides (amap.stride.fst.toVector.map (·.toScalar.toUSize))
  let aColStrides := loopStrides (amap.stride.snd.toVector.map (·.toScalar.toUSize))
  tensorGerRowsImplRec 0 rows cols alpha
    x.data xOff xStrides y.data yOff yStrides A aOff aRowStrides aColStrides

unsafe def tensorGemmJsImplRec {rj rk} (dim : Nat)
    (js : Vector USize rj) (ks : Vector USize rk) (alpha beta : Complex64)
    (A : FloatArray) (aOff : USize) (aKStrides : Vector USize rk)
    (B : FloatArray) (bOff : USize) (bJStrides : Vector USize rj) (bKStrides : Vector USize rk)
    (C : Complex64Vector n) (cOff : USize) (cJStrides : Vector USize rj) :
    Complex64Vector n := Id.run do
  let mut C := C
  if dim < rj then
    let size := js[dim]!
    let bJStride := bJStrides[dim]!
    let cJStride := cJStrides[dim]!
    if dim < rj - 1 then
      for_all j in 0...size do
        C := tensorGemmJsImplRec (dim + 1) js ks alpha beta
          A aOff aKStrides B (bOff + j * bJStride) bJStrides bKStrides
          C (cOff + j * cJStride) cJStrides
    else if dim == rj - 1 then
      for_all j in 0...size do
        let bBase := bOff + j * bJStride
        let cIdx := pairIndex (cOff + j * cJStride)
        let acc := tensorDotImplRec 0 ks A aOff aKStrides B bBase bKStrides 0
        let cRe := C.data.uget cIdx lcProof
        let cIm := C.data.uget (cIdx + 1) lcProof
        let alphaAccRe := alpha.re * acc.re - alpha.im * acc.im
        let alphaAccIm := alpha.re * acc.im + alpha.im * acc.re
        let betaCRe := beta.re * cRe - beta.im * cIm
        let betaCIm := beta.re * cIm + beta.im * cRe
        C := usetData C cIdx (alphaAccRe + betaCRe)
        C := usetData C (cIdx + 1) (alphaAccIm + betaCIm)
  return C

unsafe def tensorGemmIsImplRec {ri rj rk} (dim : Nat)
    (is : Vector USize ri) (js : Vector USize rj) (ks : Vector USize rk) (alpha beta : Complex64)
    (A : FloatArray) (aOff : USize) (aIStrides : Vector USize ri) (aKStrides : Vector USize rk)
    (B : FloatArray) (bOff : USize) (bJStrides : Vector USize rj) (bKStrides : Vector USize rk)
    (C : Complex64Vector n) (cOff : USize) (cIStrides : Vector USize ri) (cJStrides : Vector USize rj) :
    Complex64Vector n := Id.run do
  let mut C := C
  if dim < ri then
    let size := is[dim]!
    let aIStride := aIStrides[dim]!
    let cIStride := cIStrides[dim]!
    if dim < ri - 1 then
      for_all i in 0...size do
        C := tensorGemmIsImplRec (dim + 1) is js ks alpha beta
          A (aOff + i * aIStride) aIStrides aKStrides B bOff bJStrides bKStrides
          C (cOff + i * cIStride) cIStrides cJStrides
    else if dim == ri - 1 then
      for_all i in 0...size do
        C := tensorGemmJsImplRec 0 js ks alpha beta
          A (aOff + i * aIStride) aKStrides B bOff bJStrides bKStrides
          C (cOff + i * cIStride) cJStrides
  return C

unsafe def tensorGemmImpl {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Complex64)
    (A : Complex64Vector an) (amap : Layout (.prod is ks) h(an))
    (B : Complex64Vector bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Complex64Vector cn) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Complex64Vector cn :=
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
  tensorGemmIsImplRec 0 is js ks alpha beta
    A.data aOff aIStrides aKStrides B.data bOff bJStrides bKStrides
    C cOff cIStrides cJStrides

/-! ### Native kernels

`dot`, `gemv` and `gemm` dispatch to the C kernels in `c/complex64_tensor_ops.c` (bound in
`Complex64.NativeKernels`).  They accept the same layouts as the Lean implementations above
(arbitrary ranks of every index group, offsets, arbitrary strides including `0`) and evaluate in
the order of the reference definitions in `Complex64/TensorAlgebra.lean`. -/

/-- Append the entries of an index tuple (shape or offset) in row-major axis order. -/
def pushIndex : {p : Rank} → Array Nat → HTuple Nat p → Array Nat
  | _, acc, .unit => acc
  | _, acc, .leaf n => acc.push n
  | _, acc, .prod x y => pushIndex (pushIndex acc x) y

/-- Append the strides of a layout into one-dimensional storage, in row-major axis order. -/
def pushStrides : {p : Rank} → Array Nat → HTuple (HTuple Nat .leaf) p → Array Nat
  | _, acc, .unit => acc
  | _, acc, .leaf s => acc.push s.toScalar
  | _, acc, .prod x y => pushStrides (pushStrides acc x) y

unsafe def tensorDotNative {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m)) : Complex64 :=
  let desc := Array.emptyWithCapacity (3 + 3 * r.size) |>.push r.size
  let desc := pushIndex desc shape
  let desc := pushStrides (pushIndex desc xmap.offset) xmap.stride
  let desc := pushStrides (pushIndex desc ymap.offset) ymap.stride
  let z := Native.dot desc xs.data ys.data
  ⟨z.re, z.im⟩

unsafe def tensorGemvNative {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Complex64)
    (A : Complex64Vector an) (amap : Layout (.prod rows cols) h(an))
    (x : Complex64Vector xn) (xmap : Layout cols h(xn))
    (y : Complex64Vector yn) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Complex64Vector yn :=
  let desc := Array.emptyWithCapacity (5 + 3 * (ra.size + rc.size)) |>.push ra.size |>.push rc.size
  let desc := pushIndex (pushIndex desc rows) cols
  let desc := pushStrides (pushIndex desc amap.offset) amap.stride
  let desc := pushStrides (pushIndex desc xmap.offset) xmap.stride
  let desc := pushStrides (pushIndex desc ymap.offset) ymap.stride
  ⟨Native.gemv alpha.re alpha.im beta.re beta.im desc A.data x.data y.data, lcProof⟩

unsafe def tensorGemmNative {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Complex64)
    (A : Complex64Vector an) (amap : Layout (.prod is ks) h(an))
    (B : Complex64Vector bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Complex64Vector cn) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Complex64Vector cn :=
  let desc := Array.emptyWithCapacity (6 + 3 * (ri.size + rj.size + rk.size))
    |>.push ri.size |>.push rj.size |>.push rk.size
  let desc := pushIndex (pushIndex (pushIndex desc is) js) ks
  let desc := pushStrides (pushIndex desc amap.offset) amap.stride
  let desc := pushStrides (pushIndex desc bmap.offset) bmap.stride
  let desc := pushStrides (pushIndex desc cmap.offset) cmap.stride
  ⟨Native.gemm alpha.re alpha.im beta.re beta.im desc A.data B.data C.data, lcProof⟩

/-! ### Real action

`realScal`, `realAxpy` and `realDot` run over the whole interleaved storage (`re` and `im` are
treated alike), so they take no layout. -/

unsafe def realScalNative {n : Nat} (a : Float) (xs : Complex64Vector n) : Complex64Vector n :=
  ⟨Native.realScal a xs.data, lcProof⟩

unsafe def realAxpyNative {n : Nat} (a : Float) (xs ys : Complex64Vector n) : Complex64Vector n :=
  ⟨Native.realAxpy a xs.data ys.data, lcProof⟩

unsafe def realDotNative {n : Nat} (xs ys : Complex64Vector n) : Float :=
  Native.realDot xs.data ys.data

end Complex64Vector
end NumLean
