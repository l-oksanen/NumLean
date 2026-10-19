module

public import NumLean.Data.Scalars.Complex64.VectorType
public import NumLean.Data.Scalars.Complex64.Algebra
public import NumLean.Interfaces.TensorAlgebra
public import NumLean.Interfaces.TensorScatter
public import NumLean.Data.Scalars.Complex64.Impl.TensorAlgebra

@[expose] public section

namespace NumLean
namespace Complex64Vector

set_option backward.do.legacy false

open Tensor VectorType

/-- Ordered scatter-add through arbitrary layouts.  Repeated destinations are updated in logical
`for_all i in 0...shape` traversal order; Float-backed Complex storage has no lawful instance. -/
@[implemented_by tensorScatterAddImpl]
def tensorScatterAdd {r} {m n : Nat} {shape : Shape r}
    (src : Complex64Vector n) (srcMap : Layout shape h(n))
    (dst : Complex64Vector m) (dstMap : Layout shape h(m)) : Complex64Vector m := Id.run do
  let mut dst := dst
  for_all i in 0...shape do
    dst := set dst (dstMap i) (get dst (dstMap i) + get src (srcMap i))
  return dst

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

/-- Sesquilinear dot `∑ star xᵢ * yᵢ` (the first argument is conjugated). -/
@[implemented_by tensorDotNative]
def tensorDot {r} {m n : Nat} {shape : Shape r}
    (xs : Complex64Vector n) (xmap : Layout shape h(n))
    (ys : Complex64Vector m) (ymap : Layout shape h(m)) : Complex64 := Id.run do
  let mut acc := 0
  for_all i in 0...shape do
    acc := acc + star xs[xmap i] * ys[ymap i]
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

@[implemented_by tensorGemvNative]
def tensorGemv {an xn yn : Nat} {ra rc : Rank} {rows : Shape ra} {cols : Shape rc}
    (alpha beta : Complex64)
    (A : Complex64Vector an) (amap : Layout (.prod rows cols) h(an))
    (x : Complex64Vector xn) (xmap : Layout cols h(xn))
    (y : Complex64Vector yn) (ymap : Layout rows h(yn))
    (_hymap : ymap.Injective) : Complex64Vector yn := Id.run do
  let mut y := y
  for_all i in 0...rows do
    let mut acc := 0
    for_all j in 0...cols do
      acc := acc + get A (amap (i.prod j)) * get x (xmap j)
    y := set y (ymap i) (alpha * acc + beta * get y (ymap i))
  return y

@[implemented_by tensorGerImpl]
def tensorGer {an xn yn : Nat} {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}
    (alpha : Complex64)
    (x : Complex64Vector xn) (xmap : Layout rows h(xn))
    (y : Complex64Vector yn) (ymap : Layout cols h(yn))
    (A : Complex64Vector an) (amap : Layout (.prod rows cols) h(an))
    (_hamap : amap.Injective) : Complex64Vector an := Id.run do
  let mut A := A
  for_all i in 0...rows do
    for_all j in 0...cols do
      A := set A (amap (i.prod j))
        (get A (amap (i.prod j)) + alpha * get x (xmap i) * get y (ymap j))
  return A

@[implemented_by tensorGemmNative]
def tensorGemm {an bn cn : Nat} {ri rj rk : Rank}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk}
    (alpha beta : Complex64)
    (A : Complex64Vector an) (amap : Layout (.prod is ks) h(an))
    (B : Complex64Vector bn) (bmap : Layout (.prod ks js) h(bn))
    (C : Complex64Vector cn) (cmap : Layout (.prod is js) h(cn))
    (_hcmap : cmap.Injective) : Complex64Vector cn := Id.run do
  let mut C := C
  for_all i in 0...is do
    for_all j in 0...js do
      let mut acc := 0
      for_all k in 0...ks do
        acc := acc + get A (amap (i.prod k)) * get B (bmap (k.prod j))
      C := set C (cmap (i.prod j)) (alpha * acc + beta * get C (cmap (i.prod j)))
  return C

/-! ### Real action on the interleaved data

Reference definitions of the native kernels `Native.realScal/realAxpy/realDot`
(`c/complex64_tensor_ops.c`).  They are documentation only: NumLean states no laws about
floating-point arithmetic (design rule 9).  The kernels act on `re` and `im` alike and the dot
sums the products of the interleaved components in four lanes. -/

/-- `a • xs`: `a` times every component. -/
@[implemented_by realScalNative]
def realScal {n : Nat} (a : Float) (xs : Complex64Vector n) : Complex64Vector n :=
  ofVector (_root_.Vector.ofFn fun i =>
    ⟨a * (xs.toVector[i]).re, a * (xs.toVector[i]).im⟩)

/-- `ys + a • xs` componentwise. -/
@[implemented_by realAxpyNative]
def realAxpy {n : Nat} (a : Float) (xs ys : Complex64Vector n) : Complex64Vector n :=
  ofVector (_root_.Vector.ofFn fun i =>
    ⟨(ys.toVector[i]).re + a * (xs.toVector[i]).re, (ys.toVector[i]).im + a * (xs.toVector[i]).im⟩)

/-- `∑ₖ xs[k] * ys[k]` over the interleaved components (`re₀, im₀, re₁, …`), summed in four lanes:
lane `j` takes the `k ≡ j (mod 4)` in index order from `0`, and the result is
`(l₀ + l₁) + (l₂ + l₃)`. -/
@[implemented_by realDotNative]
def realDot {n : Nat} (xs ys : Complex64Vector n) : Float :=
  let lane (j : Nat) : Float :=
    (List.range (2 * n)).foldl (fun acc k =>
      if k % 4 = j then acc + xs.data[k]! * ys.data[k]! else acc) 0.0
  (lane 0 + lane 1) + (lane 2 + lane 3)

instance : TensorRingOps Complex64Vector Complex64 where
  tensorSum := tensorSum
  tensorAxpy := tensorAxpy
  tensorAxpySelf := tensorAxpySelf
  tensorScal := tensorScal
  tensorDot := tensorDot
  tensorMul := tensorMul
  tensorGemv := tensorGemv
  tensorGer := tensorGer
  tensorGemm := tensorGemm

instance : TensorScatterAddOps Complex64Vector Complex64 where
  tensorScatterAdd := tensorScatterAdd

end Complex64Vector
end NumLean
