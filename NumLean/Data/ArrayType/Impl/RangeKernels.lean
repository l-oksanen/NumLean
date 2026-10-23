module

public import NumLean.Data.ArrayType.Impl.TensorAlgebra

/-!
# Run-time bodies of the range kernels

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Data/Tensor/RangeKernels.lean` (`Tensor.axpyRange`,
`Tensor.xpayRange`, `Tensor.scalRange`). The range `[lo, hi)` of a flat tensor is one stride-1
loop of `hi - lo` elements from `lo`: `axpyStrided` and `scalStrided` of
`NumLean/Data/ArrayType/Impl/TensorAlgebra.lean`, and `xpayStrided` here. Bounds are `lcProof`: the
range is inside the tensor by `hi ≤ n` (every index is `< hi ≤ n`), and arrays have fewer than
`USize.size` elements at run time, so `lo.toUSize + k` does not wrap. An empty range
(`hi ≤ lo`) has `hi - lo = 0` and runs nothing: the output is returned as it is.
-/

@[expose] public section

namespace NumLean

namespace ArrayType

open Tensor Interfaces Algebra

set_option backward.do.legacy false

section Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K] [RingOps K]

/-- `ys[yIdx] := xs[xIdx] + a * ys[yIdx]` for `count` strided pairs. -/
@[specialize] unsafe def xpayStrided (a : K) (xs : Ks) (xIdx xStride : USize)
    (ys : Ks) (yIdx yStride : USize) (count : USize) : Ks :=
  if count == 0 then
    ys
  else
    let y := ArrayType.uget xs xIdx lcProof + a * ArrayType.uget ys yIdx lcProof
    xpayStrided a xs (xIdx + xStride) xStride (ArrayType.uset ys yIdx y lcProof)
      (yIdx + yStride) yStride (count - 1)

end Loops

section Wrappers

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] {n : Nat}

/-- Run-time body of `Tensor.axpyRange` (`y[i] := y[i] + a * x[i]` for `lo ≤ i < hi`), attached
with `@[implemented_by]`: `axpyStrided` with stride 1 from `lo` for `hi - lo` elements, reading
`x` and updating `y` (in place if it is exclusive, copied once otherwise). Sound because every
index touched is `< hi ≤ n` (`lcProof` bounds) and arrays have fewer than `USize.size` elements;
the empty range runs nothing. The result is wrapped by `tensorOfData`, which trusts that the size
of `y` is kept. -/
@[inline] unsafe def axpyRangeImpl (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : Tensor K (Fin n) :=
  tensorOfData (axpyStrided a x.data lo.toUSize 1 y.data lo.toUSize 1 (hi - lo).toUSize)

/-- Run-time body of `Tensor.xpayRange` (`y[i] := x[i] + a * y[i]` for `lo ≤ i < hi`), attached
with `@[implemented_by]`: `xpayStrided` with stride 1 from `lo` for `hi - lo` elements. Sound as for
`axpyRangeImpl`. -/
@[inline] unsafe def xpayRangeImpl (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : Tensor K (Fin n) :=
  tensorOfData (xpayStrided a x.data lo.toUSize 1 y.data lo.toUSize 1 (hi - lo).toUSize)

/-- Run-time body of `Tensor.scalRange` (`x[i] := a * x[i]` for `lo ≤ i < hi`), attached with
`@[implemented_by]`: `scalStrided` with stride 1 from `lo` for `hi - lo` elements. Sound as for
`axpyRangeImpl`. -/
@[inline] unsafe def scalRangeImpl (a : K) (x : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : Tensor K (Fin n) :=
  tensorOfData (scalStrided a x.data lo.toUSize 1 (hi - lo).toUSize)

end Wrappers

end ArrayType

end NumLean
