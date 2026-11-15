module

public import NumLean.Interface.Host.Internal.StridedTensorType
public import NumLean.Scalar.ROps
public import NumLean.Interface.Host.Internal.LayoutWalk

/-!
# Run-time bodies of the generic `TensorKernelOps` and `ComplexTensorKernelOps` instances

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Interface/Host/Internal/TensorKernel.lean`, one set for real and complex
scalars alike (`mapStrided`/`zipStrided` need only `ArrayType`, and the reductions are over any
result type `R` with `Add`/`ROps`, `R = K` for real scalars). They are written like the loops
of `NumLean/Interface/Host/Internal/StridedTensorAlgebra.lean` (`scalStrided`, `mulStrided`, `sumStrided`),
with the callback `f` in place of the fixed arithmetic:

* The callback `f` is called directly. The run-time bodies take no kernel tree, parameters or
  proof: a host runs `f`. The loops are `@[specialize]`, so at a concrete `f`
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

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]

/-- Run-time body of `ArrayType.tensorMap` (`f` on the entries of a layout), attached with
`@[implemented_by]`. The layout is read by `walk1`; offsets, strides and bounds are as in the
module doc. The result is wrapped by `tensorOfData`, which trusts that the size is kept. -/
@[inline] unsafe def tensorMapImpl (f : K → K) {r : Rank} {n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (_hxmap : xmap.Injective) :
    Tensor K (Fin n) :=
  tensorOfData <|
    walk1 (fun idx stride count xData => mapStrided f xData idx stride count)
      r shape xmap.stride xmap.offsetUSize xs.data

/-- Run-time body of `ArrayType.tensorZip` (`f` of the entries of `xs` and `ys` through two
layouts, into `xs`), attached with `@[implemented_by]`. The layouts are read by `walk2`; offsets,
strides and bounds are as in the module doc. The result is wrapped by `tensorOfData`, which trusts
that the size of `xs` is kept. -/
@[inline] unsafe def tensorZipImpl (f : K → K → K) {r : Rank} {m n : Nat} {shape : Shape r}
    (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) (_hxmap : xmap.Injective)
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) : Tensor K (Fin n) :=
  tensorOfData <|
    walk2
      (fun xIdx xStride yIdx yStride count xData =>
        zipStrided f xData xIdx xStride ys.data yIdx yStride count)
      r shape xmap.stride ymap.stride xmap.offsetUSize ymap.offsetUSize xs.data

/-- Run-time body of `ArrayType.tensorMapSum` (sum in `R`, from `(0 : R)`, of `f` of the entries of
a layout), attached with `@[implemented_by]`. The layout is read by `walk1`; offsets, strides and
bounds are as in the module doc. -/
@[inline] unsafe def tensorMapSumImpl {R : Type} [Add R] [Zero R] (f : K → R) {r : Rank} {n : Nat}
    {shape : Shape r} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) : R :=
  walk1 (fun off stride count acc => mapSumStrided f xs.data off stride count acc)
    r shape xmap.stride xmap.offsetUSize (0 : R)

/-- Run-time body of `ArrayType.tensorMapMax` (maximum in `R` of `f` over `m + 1` entries of a
rank-1 layout), attached with `@[implemented_by]`. It starts at `f` of the first entry and runs
`mapMaxStrided` over the next `m`; offsets, strides and bounds are as in the module doc. -/
@[inline] unsafe def tensorMapMaxImpl {R : Type} [ROps R] (f : K → R) {m n : Nat}
    (xs : Tensor K (Fin n)) (xmap : Layout h(m + 1) h(n)) : R :=
  match xmap.stride with
  | .leaf s =>
    let off := xmap.offsetUSize
    let stride := s.toScalar.toUSize
    mapMaxStrided f xs.data (off + stride) stride m.toUSize
      (f (ArrayType.uget xs.data off lcProof))

end Wrappers

end ArrayType

end NumLean
