module

public import NumLean.Data.Scalars.Complex64.VectorType
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Data.Scalars.Complex64.Impl.TensorAlgebra

@[expose] public section

namespace NumLean
namespace Complex64Vector

set_option backward.do.legacy false

open Tensor VectorType

@[implemented_by tensorSumImpl]
def tensorSum {r} {n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n)) : Complex64 := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + xs[xmap i]
  return acc

@[implemented_by tensorAxpyImpl]
def tensorAxpy {r} {m n : Nat} {shape : Shape r} (a : Complex64)
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Complex64Vector m := Id.run do
  let mut ys := ys
  for_all i in 0...shape do
    ys := set ys (ymap i) (get ys (ymap i) + a * get xs (xmap i))
  return ys

@[implemented_by tensorAxpySelfImpl]
def tensorAxpySelf {r} {n : Nat} {shape : Shape r} (a : Complex64)
    (data : Complex64Vector n) (srcMap : Layout shape h(n)) (dstMap : Layout shape h(n))
    (_hdst : dstMap.Injective) (_h : Disjoint srcMap.range dstMap.range) : Complex64Vector n := Id.run do
  let mut data := data
  for_all i in 0...shape do
    data := set data (dstMap i) (get data (dstMap i) + a * get data (srcMap i))
  return data

@[implemented_by tensorScalImpl]
def tensorScal {r} {n : Nat} {shape : Shape r} (a : Complex64)
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Complex64Vector n := Id.run do
  let mut xs := xs
  for_all i in 0...shape do
    xs := set xs (xmap i) (a * get xs (xmap i))
  return xs

@[implemented_by tensorDotImpl]
def tensorDot {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m)) : Complex64 := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + xs[xmap i] * ys[ymap i]
  return acc

@[implemented_by tensorMulImpl]
def tensorMul {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m))
    (_hymap : ymap.Injective) : Complex64Vector m := Id.run do
  let mut ys := ys
  for_all i in 0...shape do
    ys := set ys (ymap i) (get ys (ymap i) * get xs (xmap i))
  return ys

end Complex64Vector
end NumLean
