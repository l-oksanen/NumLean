module

public import NumLean.Interfaces.TensorKernel
public import NumLean.Interfaces.ComplexTensorKernel
public import NumLean.Data.ArrayType.StridedTensorType
public import NumLean.Data.Tensor.LayoutWalk

/-!
# Run-time bodies of the generic `TensorKernelOps` and `ComplexTensorKernelOps` instances

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Data/ArrayType/TensorKernel.lean` (real scalars) and
`NumLean/Data/ArrayType/ComplexTensorKernel.lean` (complex scalars, real-valued reductions). The
loops are shared: `mapStrided`/`zipStrided` need only `ArrayType`, and the reductions are over any
result type `R` with `Add`/`ROps`. They are written like the loops
of `NumLean/Data/ArrayType/StridedTensorAlgebra.lean` (`scalStrided`, `mulStrided`, `sumStrided`),
with the callback `f` in place of the fixed arithmetic:

* The callback `f` is called directly. The run-time bodies ignore the kernel tree `k`, its
  parameters and the proof: a host runs `f`. The loops are `@[specialize]`, so at a concrete `f`
  the call is inlined and no closure is called per element.
* Offsets and strides are `USize`; bounds are `lcProof`, as in the BLAS-1 loops.
* The last axis is a count-down loop (`…Strided`); the axes before it are run by
  `Tensor.walk1`/`walk2`, in the order of the logical `for_all` loops, so the reductions combine in
  the order of the specifications.
* The accumulator constant `0` of the sum is evaluated once, outside the loops.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor

set_option backward.do.legacy false

section Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K]

/-- `xs[idx] := f xs[idx]` for `count` strided elements. -/
@[specialize] unsafe def mapStrided (f : K → K) (xs : Ks) (idx stride count : USize) : Ks :=
  if count == 0 then
    xs
  else
    let x := f (ArrayType.uget xs idx lcProof)
    mapStrided f (ArrayType.uset xs idx x lcProof) (idx + stride) stride (count - 1)

/-- `xs[xIdx] := f xs[xIdx] ys[yIdx]` for `count` strided pairs. -/
@[specialize] unsafe def zipStrided (f : K → K → K) (xs : Ks) (xIdx xStride : USize)
    (ys : Ks) (yIdx yStride count : USize) : Ks :=
  if count == 0 then
    xs
  else
    let x := f (ArrayType.uget xs xIdx lcProof) (ArrayType.uget ys yIdx lcProof)
    zipStrided f (ArrayType.uset xs xIdx x lcProof) (xIdx + xStride) xStride ys
      (yIdx + yStride) yStride (count - 1)

/-- `acc + f xs[idx] + f xs[idx + stride] + …` (`count` terms, left to right). -/
@[specialize] unsafe def mapSumStrided {R : Type} [Add R] (f : K → R) (xs : Ks)
    (idx stride count : USize) (acc : R) : R :=
  if count == 0 then
    acc
  else
    mapSumStrided f xs (idx + stride) stride (count - 1)
      (acc + f (ArrayType.uget xs idx lcProof))

/-- `max (max acc (f xs[idx])) (f xs[idx + stride]) …` (`count` terms, left to right, `ROps.max`). -/
@[specialize] unsafe def mapMaxStrided {R : Type} [ROps R] (f : K → R) (xs : Ks)
    (idx stride count : USize) (acc : R) : R :=
  if count == 0 then
    acc
  else
    mapMaxStrided f xs (idx + stride) stride (count - 1)
      (ROps.max acc (f (ArrayType.uget xs idx lcProof)))

end Loops

/-! ### Wrappers with the signatures of the class methods -/

section Wrappers

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [ROps K]

/-- Run-time body of `ArrayType.tensorMap` (`f` on the entries of a layout), attached with
`@[implemented_by]`. The layout is read by `walk1`; offsets, strides and bounds are as in the
module doc. The result is wrapped by `tensorOfData`, which trusts that the size is kept. -/
@[inline] unsafe def tensorMapImpl {nparam : Nat} (f : K → K) (_k : KernelExpr K 1 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₁ _k _params f) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Tensor K (Fin n) :=
  tensorOfData <|
    walk1 (fun idx stride count xData => mapStrided f xData idx stride count)
      r shape xmap.stride xmap.offsetUSize xs.data

/-- Run-time body of `ArrayType.tensorZip` (`f` of the entries of `xs` and `ys` through two
layouts, into `xs`), attached with `@[implemented_by]`. The layouts are read by `walk2`; offsets,
strides and bounds are as in the module doc. The result is wrapped by `tensorOfData`, which trusts
that the size of `xs` is kept. -/
@[inline] unsafe def tensorZipImpl {nparam : Nat} (f : K → K → K) (_k : KernelExpr K 2 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₂ _k _params f) {r : Rank} {m n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  tensorOfData <|
    walk2
      (fun xIdx xStride yIdx yStride count xData =>
        zipStrided f xData xIdx xStride ys.data yIdx yStride count)
      r shape xmap.stride ymap.stride xmap.offsetUSize ymap.offsetUSize xs.data

/-- Run-time body of `ArrayType.tensorMapSum` (sum of `f` of the entries of a layout), attached
with `@[implemented_by]`. The layout is read by `walk1`; offsets, strides and bounds are as in the
module doc. -/
@[inline] unsafe def tensorMapSumImpl {nparam : Nat} (f : K → K) (_k : KernelExpr K 1 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₁ _k _params f) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : K :=
  walk1 (fun off stride count acc => mapSumStrided f xs.data off stride count acc)
    r shape xmap.stride xmap.offsetUSize 0

/-- Run-time body of `ArrayType.tensorMapMax` (maximum of `f` over `m + 1` entries of a rank-1
layout), attached with `@[implemented_by]`. It starts at `f` of the first entry and runs
`mapMaxStrided` over the next `m`; offsets, strides and bounds are as in the module doc. -/
@[inline] unsafe def tensorMapMaxImpl {nparam : Nat} (f : K → K) (_k : KernelExpr K 1 nparam)
    (_params : Fin nparam → K) (_hk : IsKernel₁ _k _params f) {m n : Nat}
    (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) : K :=
  match xmap.stride with
  | .leaf s =>
    let off := xmap.offsetUSize
    let stride := s.toScalar.toUSize
    mapMaxStrided f xs.data (off + stride) stride m.toUSize
      (f (ArrayType.uget xs.data off lcProof))

end Wrappers

/-! ### Wrappers for complex scalars

The same bodies for `ComplexTensorKernelOps`: the tree and its two parameter vectors are ignored,
the map and zip go from `K` to `K`, the reductions from `K` to the real scalar `R`, and the sum
starts from `(0 : R)`. -/

section ComplexWrappers

variable {Ks : Type} {K : Type} {R : Type} [ROps R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks]

/-- Run-time body of `ArrayType.complexTensorMap`, attached with `@[implemented_by]`; as
`tensorMapImpl`. -/
@[inline] unsafe def complexTensorMapImpl {nrparam ncparam : Nat} (f : K → K)
    (_k : ComplexKernelExpr R K 1 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsComplexKernel₁ _k _rparams _cparams f) {r : Rank}
    {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) : Tensor K (Fin n) :=
  tensorOfData <|
    walk1 (fun idx stride count xData => mapStrided f xData idx stride count)
      r shape xmap.stride xmap.offsetUSize xs.data

/-- Run-time body of `ArrayType.complexTensorZip`, attached with `@[implemented_by]`; as
`tensorZipImpl`. -/
@[inline] unsafe def complexTensorZipImpl {nrparam ncparam : Nat} (f : K → K → K)
    (_k : ComplexKernelExpr R K 2 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsComplexKernel₂ _k _rparams _cparams f) {r : Rank}
    {m n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (_hxmap : xmap.Injective) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    Tensor K (Fin n) :=
  tensorOfData <|
    walk2
      (fun xIdx xStride yIdx yStride count xData =>
        zipStrided f xData xIdx xStride ys.data yIdx yStride count)
      r shape xmap.stride ymap.stride xmap.offsetUSize ymap.offsetUSize xs.data

/-- Run-time body of `ArrayType.complexTensorMapSum` (sum in `R` of the real-valued `f` of the
entries of a layout), attached with `@[implemented_by]`; as `tensorMapSumImpl`. -/
@[inline] unsafe def complexTensorMapSumImpl {nrparam ncparam : Nat} (f : K → R)
    (_k : RealKernelExpr R K 1 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsRealKernel₁ _k _rparams _cparams f) {r : Rank}
    {n : Nat} {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : R :=
  walk1 (fun off stride count acc => mapSumStrided f xs.data off stride count acc)
    r shape xmap.stride xmap.offsetUSize (0 : R)

/-- Run-time body of `ArrayType.complexTensorMapMax` (maximum in `R` of the real-valued `f` over
`m + 1` entries of a rank-1 layout), attached with `@[implemented_by]`; as `tensorMapMaxImpl`. -/
@[inline] unsafe def complexTensorMapMaxImpl {nrparam ncparam : Nat} (f : K → R)
    (_k : RealKernelExpr R K 1 nrparam ncparam) (_rparams : Fin nrparam → R)
    (_cparams : Fin ncparam → K) (_hk : IsRealKernel₁ _k _rparams _cparams f) {m n : Nat}
    (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) : R :=
  match xmap.stride with
  | .leaf s =>
    let off := xmap.offsetUSize
    let stride := s.toScalar.toUSize
    mapMaxStrided f xs.data (off + stride) stride m.toUSize
      (f (ArrayType.uget xs.data off lcProof))

end ComplexWrappers

end ArrayType

end NumLean
