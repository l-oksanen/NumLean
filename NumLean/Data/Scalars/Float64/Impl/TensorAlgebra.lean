module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Data.Scalars.Float64.VectorType
public import NumLean.Data.Scalars.Float64.Algebra
public import NumLean.Data.Tensor.LoopShape

@[expose] public section

namespace NumLean
namespace Float64Vector

set_option backward.do.legacy false

open Tensor VectorType

/-- Packed ordered scatter-add.  The recursive loops visit the outer logical axes before the
inner ones, matching `for_all i in 0...shape` and therefore fixing Float rounding order. -/
unsafe def tensorScatterAddImplRec {r m} (dim : Nat) (shape : Vector USize r)
    (src : FloatArray) (srcOff : USize) (srcStrides : Vector USize r)
    (dst : Float64Vector m) (dstOff : USize) (dstStrides : Vector USize r) :
    Float64Vector m := Id.run do
  let mut dst := dst
  if r = 0 then
    dst := ⟨dst.data.uset dstOff (dst.data.uget dstOff lcProof + src.uget srcOff lcProof) lcProof,
      (FloatArray.size_uset ..).trans dst.size_data⟩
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
        let srcIdx := srcOff + i * srcStride
        let dstIdx := dstOff + i * dstStride
        dst := ⟨dst.data.uset dstIdx (dst.data.uget dstIdx lcProof + src.uget srcIdx lcProof) lcProof,
          (FloatArray.size_uset ..).trans dst.size_data⟩
  return dst

unsafe def tensorScatterAddImpl {r} {m n : Nat} {shape : Shape r}
    (src : Float64Vector n) (srcMap : Layout shape h(n))
    (dst : Float64Vector m) (dstMap : Layout shape h(m)) : Float64Vector m :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := loopStrides (srcMap.stride.toVector.map (·.toScalar.toUSize))
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := loopStrides (dstMap.stride.toVector.map (·.toScalar.toUSize))
  tensorScatterAddImplRec 0 shape src.data srcOff srcStrides dst dstOff dstStrides

unsafe def tensorSumImplRec {r} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r) (acc : Float) :
    Float := Id.run do
  let mut acc := acc
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        acc := tensorSumImplRec (dim + 1) shape xs (xOff + i * xStride) xStrides acc
    else if dim == r - 1 then
      for_all i in 0...size do
        acc := acc + xs.uget (xOff + i * xStride) lcProof
  return acc

unsafe def tensorSumImpl {r} {n : Nat} {shape : Shape r}
    (xs : Float64Vector n) (xmap : Layout shape h(n)) : Float :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  tensorSumImplRec 0 shape xs.data xOff xStrides 0

unsafe def tensorAxpyImplRec {r m} (dim : Nat) (shape : Vector USize r) (a : Float)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : Float64Vector m) (yOff : USize) (yStrides : Vector USize r) :
    Float64Vector m := Id.run do
  let mut ys := ys
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        ys := tensorAxpyImplRec (dim + 1) shape a
                xs (xOff + i * xStride) xStrides
                ys (yOff + i * yStride) yStrides
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := xOff + i * xStride
        let yIdx := yOff + i * yStride
        ys := ⟨ys.data.uset yIdx (ys.data.uget yIdx lcProof + a * xs.uget xIdx lcProof) lcProof,
          (FloatArray.size_uset ..).trans ys.size_data⟩
  return ys

unsafe def tensorAxpyImpl {r} {m n : Nat} {shape : Shape r} (a : Float)
    (xs : Float64Vector n) (xmap : Layout shape h(n))
    (ys : Float64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Float64Vector m :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorAxpyImplRec 0 shape a xs.data xOff xStrides ys yOff yStrides

-- todo: this is not good implementation we can't use tensorAxpyImplRec but have to implement
--       brand new tensorAxpySelfImplRec
unsafe def tensorAxpySelfImpl {r} {n : Nat} {shape : Shape r} (a : Float)
    (data : Float64Vector n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Float64Vector n :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := loopStrides (srcMap.stride.toVector.map (·.toScalar.toUSize))
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := loopStrides (dstMap.stride.toVector.map (·.toScalar.toUSize))
  tensorAxpyImplRec 0 shape a data.data srcOff srcStrides data dstOff dstStrides

unsafe def tensorScalImplRec {r n} (dim : Nat) (shape : Vector USize r) (a : Float)
    (xs : Float64Vector n) (xOff : USize) (xStrides : Vector USize r) :
    Float64Vector n := Id.run do
  let mut xs := xs
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        xs := tensorScalImplRec (dim + 1) shape a xs (xOff + i * xStride) xStrides
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := xOff + i * xStride
        xs := ⟨xs.data.uset xIdx (a * xs.data.uget xIdx lcProof) lcProof,
          (FloatArray.size_uset ..).trans xs.size_data⟩
  return xs

unsafe def tensorScalImpl {r} {n : Nat} {shape : Shape r} (a : Float)
    (xs : Float64Vector n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Float64Vector n :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  tensorScalImplRec 0 shape a xs xOff xStrides

unsafe def tensorDotImplRec {r} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : FloatArray) (yOff : USize) (yStrides : Vector USize r) (acc : Float) :
    Float := Id.run do
  let mut acc := acc
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        acc := tensorDotImplRec (dim + 1) shape
                xs (xOff + i * xStride) xStrides
                ys (yOff + i * yStride) yStrides acc
    else if dim == r - 1 then
      for_all i in 0...size do
        acc := acc + xs.uget (xOff + i * xStride) lcProof * ys.uget (yOff + i * yStride) lcProof
  return acc

unsafe def tensorDotImpl {r} {m n : Nat} {shape : Shape r}
    (xs : Float64Vector n) (xmap : Layout shape h(n))
    (ys : Float64Vector m) (ymap : Layout shape h(m)) : Float :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorDotImplRec 0 shape xs.data xOff xStrides ys.data yOff yStrides 0

unsafe def tensorMulImplRec {r m} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : Float64Vector m) (yOff : USize) (yStrides : Vector USize r) :
    Float64Vector m := Id.run do
  let mut ys := ys
  if dim < r then
    let size := shape[dim]!
    let xStride := xStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < r - 1 then
      for_all i in 0...size do
        ys := tensorMulImplRec (dim + 1) shape
                xs (xOff + i * xStride) xStrides
                ys (yOff + i * yStride) yStrides
    else if dim == r - 1 then
      for_all i in 0...size do
        let xIdx := xOff + i * xStride
        let yIdx := yOff + i * yStride
        ys := ⟨ys.data.uset yIdx (ys.data.uget yIdx lcProof * xs.uget xIdx lcProof) lcProof,
          (FloatArray.size_uset ..).trans ys.size_data⟩
  return ys

unsafe def tensorMulImpl {r} {m n : Nat} {shape : Shape r}
    (xs : Float64Vector n) (xmap : Layout shape h(n))
    (ys : Float64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Float64Vector m :=
  let shape := loopShape (shape.toVector.map (·.toUSize))
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := loopStrides (xmap.stride.toVector.map (·.toScalar.toUSize))
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := loopStrides (ymap.stride.toVector.map (·.toScalar.toUSize))
  tensorMulImplRec 0 shape xs.data xOff xStrides ys yOff yStrides

unsafe def tensorGemvRowsImplRec {rr rc yn} (dim : Nat)
    (rows : Vector USize rr) (cols : Vector USize rc) (alpha beta : Float)
    (A : FloatArray) (aOff : USize) (aRowStrides : Vector USize rr) (aColStrides : Vector USize rc)
    (x : FloatArray) (xOff : USize) (xStrides : Vector USize rc)
    (y : Float64Vector yn) (yOff : USize) (yStrides : Vector USize rr) :
    Float64Vector yn := Id.run do
  let mut y := y
  if dim < rr then
    let size := rows[dim]!
    let aRowStride := aRowStrides[dim]!
    let yStride := yStrides[dim]!
    if dim < rr - 1 then
      for_all i in 0...size do
        y := tensorGemvRowsImplRec (dim + 1) rows cols alpha beta
              A (aOff + i * aRowStride) aRowStrides aColStrides
              x xOff xStrides
              y (yOff + i * yStride) yStrides
    else if dim == rr - 1 then
      for_all i in 0...size do
        let aBase := aOff + i * aRowStride
        let yIdx := yOff + i * yStride
        let acc := tensorDotImplRec 0 cols A aBase aColStrides x xOff xStrides 0
        y := ⟨y.data.uset yIdx (alpha * acc + beta * y.data.uget yIdx lcProof) lcProof,
          (FloatArray.size_uset ..).trans y.size_data⟩
  return y

unsafe def tensorGemvImpl {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Float)
    (A : Float64Vector an) (amap : Layout (.prod rows cols) h(an))
    (x : Float64Vector xn) (xmap : Layout cols h(xn))
    (y : Float64Vector yn) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Float64Vector yn :=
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
    A.data aOff aRowStrides aColStrides
    x.data xOff xStrides
    y yOff yStrides

unsafe def tensorGerColsImplRec {rc an} (dim : Nat) (cols : Vector USize rc) (alpha xVal : Float)
    (y : FloatArray) (yOff : USize) (yStrides : Vector USize rc)
    (A : Float64Vector an) (aOff : USize) (aColStrides : Vector USize rc) :
    Float64Vector an := Id.run do
  let mut A := A
  if dim < rc then
    let size := cols[dim]!
    let yStride := yStrides[dim]!
    let aColStride := aColStrides[dim]!
    if dim < rc - 1 then
      for_all j in 0...size do
        A := tensorGerColsImplRec (dim + 1) cols alpha xVal
              y (yOff + j * yStride) yStrides
              A (aOff + j * aColStride) aColStrides
    else if dim == rc - 1 then
      for_all j in 0...size do
        let yIdx := yOff + j * yStride
        let aIdx := aOff + j * aColStride
        A := ⟨A.data.uset aIdx (A.data.uget aIdx lcProof + alpha * xVal * y.uget yIdx lcProof) lcProof,
          (FloatArray.size_uset ..).trans A.size_data⟩
  return A

unsafe def tensorGerRowsImplRec {rr rc an} (dim : Nat)
    (rows : Vector USize rr) (cols : Vector USize rc) (alpha : Float)
    (x : FloatArray) (xOff : USize) (xStrides : Vector USize rr)
    (y : FloatArray) (yOff : USize) (yStrides : Vector USize rc)
    (A : Float64Vector an) (aOff : USize) (aRowStrides : Vector USize rr) (aColStrides : Vector USize rc) :
    Float64Vector an := Id.run do
  let mut A := A
  if dim < rr then
    let size := rows[dim]!
    let xStride := xStrides[dim]!
    let aRowStride := aRowStrides[dim]!
    if dim < rr - 1 then
      for_all i in 0...size do
        A := tensorGerRowsImplRec (dim + 1) rows cols alpha
              x (xOff + i * xStride) xStrides
              y yOff yStrides
              A (aOff + i * aRowStride) aRowStrides aColStrides
    else if dim == rr - 1 then
      for_all i in 0...size do
        let xIdx := xOff + i * xStride
        let aBase := aOff + i * aRowStride
        A := tensorGerColsImplRec 0 cols alpha (x.uget xIdx lcProof)
              y yOff yStrides A aBase aColStrides
  return A

unsafe def tensorGerImpl {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : Float)
    (x : Float64Vector xn) (xmap : Layout rows h(xn))
    (y : Float64Vector yn) (ymap : Layout cols h(yn))
    (A : Float64Vector an) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Float64Vector an :=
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
    x.data xOff xStrides
    y.data yOff yStrides
    A aOff aRowStrides aColStrides

unsafe def tensorGemmJsImplRec {rj rk cn} (dim : Nat)
    (js : Vector USize rj) (ks : Vector USize rk) (alpha beta : Float)
    (A : FloatArray) (aOff : USize) (aKStrides : Vector USize rk)
    (B : FloatArray) (bOff : USize) (bJStrides : Vector USize rj) (bKStrides : Vector USize rk)
    (C : Float64Vector cn) (cOff : USize) (cJStrides : Vector USize rj) :
    Float64Vector cn := Id.run do
  let mut C := C
  if dim < rj then
    let size := js[dim]!
    let bJStride := bJStrides[dim]!
    let cJStride := cJStrides[dim]!
    if dim < rj - 1 then
      for_all j in 0...size do
        C := tensorGemmJsImplRec (dim + 1) js ks alpha beta
              A aOff aKStrides
              B (bOff + j * bJStride) bJStrides bKStrides
              C (cOff + j * cJStride) cJStrides
    else if dim == rj - 1 then
      for_all j in 0...size do
        let bBase := bOff + j * bJStride
        let cIdx := cOff + j * cJStride
        let acc := tensorDotImplRec 0 ks A aOff aKStrides B bBase bKStrides 0
        C := ⟨C.data.uset cIdx (alpha * acc + beta * C.data.uget cIdx lcProof) lcProof,
          (FloatArray.size_uset ..).trans C.size_data⟩
  return C

unsafe def tensorGemmIsImplRec {ri rj rk cn} (dim : Nat)
    (is : Vector USize ri) (js : Vector USize rj) (ks : Vector USize rk) (alpha beta : Float)
    (A : FloatArray) (aOff : USize) (aIStrides : Vector USize ri) (aKStrides : Vector USize rk)
    (B : FloatArray) (bOff : USize) (bJStrides : Vector USize rj) (bKStrides : Vector USize rk)
    (C : Float64Vector cn) (cOff : USize) (cIStrides : Vector USize ri) (cJStrides : Vector USize rj) :
    Float64Vector cn := Id.run do
  let mut C := C
  if dim < ri then
    let size := is[dim]!
    let aIStride := aIStrides[dim]!
    let cIStride := cIStrides[dim]!
    if dim < ri - 1 then
      for_all i in 0...size do
        C := tensorGemmIsImplRec (dim + 1) is js ks alpha beta
              A (aOff + i * aIStride) aIStrides aKStrides
              B bOff bJStrides bKStrides
              C (cOff + i * cIStride) cIStrides cJStrides
    else if dim == ri - 1 then
      for_all i in 0...size do
        C := tensorGemmJsImplRec 0 js ks alpha beta
              A (aOff + i * aIStride) aKStrides
              B bOff bJStrides bKStrides
              C (cOff + i * cIStride) cJStrides
  return C

unsafe def tensorGemmImpl {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Float)
    (A : Float64Vector an) (amap : Layout (.prod is ks) h(an))
    (B : Float64Vector bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Float64Vector cn) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Float64Vector cn :=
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
    A.data aOff aIStrides aKStrides
    B.data bOff bJStrides bKStrides
    C cOff cIStrides cJStrides

end Float64Vector
end NumLean
