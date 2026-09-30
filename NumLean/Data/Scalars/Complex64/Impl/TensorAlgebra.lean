module

public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.VectorType
public import NumLean.Data.Scalars.Complex64.Algebra

@[expose] public section

namespace NumLean
namespace Complex64Vector

set_option backward.do.legacy false

open Tensor VectorType

@[inline]
unsafe def pairIndex (i : USize) : USize := 2 * i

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
  let shape := shape.toVector.map (·.toUSize)
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := xmap.stride.toVector.map (·.toScalar.toUSize)
  tensorSumImplRec 0 shape xs.data xOff xStrides 0

unsafe def tensorAxpyImplRec {r} (dim : Nat) (shape : Vector USize r) (a : Complex64)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : FloatArray) (yOff : USize) (yStrides : Vector USize r) :
    FloatArray := Id.run do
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
        let yRe := ys.uget yIdx lcProof
        let yIm := ys.uget (yIdx + 1) lcProof
        ys := ys.uset yIdx (yRe + a.re * xRe - a.im * xIm) lcProof
        ys := ys.uset (yIdx + 1) (yIm + a.re * xIm + a.im * xRe) lcProof
  return ys

unsafe def tensorAxpyImpl {r} {m n : Nat} {shape : Shape r} (a : Complex64)
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Complex64Vector m :=
  let shape := shape.toVector.map (·.toUSize)
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := xmap.stride.toVector.map (·.toScalar.toUSize)
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := ymap.stride.toVector.map (·.toScalar.toUSize)
  let data := tensorAxpyImplRec 0 shape a xs.data xOff xStrides ys.data yOff yStrides
  ⟨data, lcProof⟩

unsafe def tensorAxpySelfImpl {r} {n : Nat} {shape : Shape r} (a : Complex64)
    (data : Complex64Vector n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Complex64Vector n :=
  let shape := shape.toVector.map (·.toUSize)
  let srcOff := srcMap.offset.toScalar.toUSize
  let srcStrides := srcMap.stride.toVector.map (·.toScalar.toUSize)
  let dstOff := dstMap.offset.toScalar.toUSize
  let dstStrides := dstMap.stride.toVector.map (·.toScalar.toUSize)
  let data := tensorAxpyImplRec 0 shape a data.data srcOff srcStrides data.data dstOff dstStrides
  ⟨data, lcProof⟩

unsafe def tensorScalImplRec {r} (dim : Nat) (shape : Vector USize r) (a : Complex64)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r) :
    FloatArray := Id.run do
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
        let xRe := xs.uget xIdx lcProof
        let xIm := xs.uget (xIdx + 1) lcProof
        xs := xs.uset xIdx (a.re * xRe - a.im * xIm) lcProof
        xs := xs.uset (xIdx + 1) (a.re * xIm + a.im * xRe) lcProof
  return xs

unsafe def tensorScalImpl {r} {n : Nat} {shape : Shape r} (a : Complex64)
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Complex64Vector n :=
  let shape := shape.toVector.map (·.toUSize)
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := xmap.stride.toVector.map (·.toScalar.toUSize)
  let data := tensorScalImplRec 0 shape a xs.data xOff xStrides
  ⟨data, lcProof⟩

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
        acc := ⟨acc.re + xRe * yRe - xIm * yIm, acc.im + xRe * yIm + xIm * yRe⟩
  return acc

unsafe def tensorDotImpl {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m)) : Complex64 :=
  let shape := shape.toVector.map (·.toUSize)
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := xmap.stride.toVector.map (·.toScalar.toUSize)
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := ymap.stride.toVector.map (·.toScalar.toUSize)
  tensorDotImplRec 0 shape xs.data xOff xStrides ys.data yOff yStrides 0

unsafe def tensorMulImplRec {r} (dim : Nat) (shape : Vector USize r)
    (xs : FloatArray) (xOff : USize) (xStrides : Vector USize r)
    (ys : FloatArray) (yOff : USize) (yStrides : Vector USize r) :
    FloatArray := Id.run do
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
        let yRe := ys.uget yIdx lcProof
        let yIm := ys.uget (yIdx + 1) lcProof
        ys := ys.uset yIdx (yRe * xRe - yIm * xIm) lcProof
        ys := ys.uset (yIdx + 1) (yRe * xIm + yIm * xRe) lcProof
  return ys

unsafe def tensorMulImpl {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Complex64Vector m :=
  let shape := shape.toVector.map (·.toUSize)
  let xOff := xmap.offset.toScalar.toUSize
  let xStrides := xmap.stride.toVector.map (·.toScalar.toUSize)
  let yOff := ymap.offset.toScalar.toUSize
  let yStrides := ymap.stride.toVector.map (·.toScalar.toUSize)
  let data := tensorMulImplRec 0 shape xs.data xOff xStrides ys.data yOff yStrides
  ⟨data, lcProof⟩

end Complex64Vector
end NumLean
