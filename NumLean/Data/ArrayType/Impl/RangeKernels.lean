module

public import NumLean.Data.ArrayType.Impl.TensorAlgebra

/-!
# Run-time bodies of the range kernels

`unsafe` `USize` loops over `ArrayType.uget`/`uset`, attached with `@[implemented_by]` to the
logical definitions in `NumLean/Data/Tensor/RangeKernels.lean` (`Tensor.axpyRange`,
`Tensor.xpayRange`, `Tensor.scalRange`, the reductions `Tensor.dotRange`, `normSqRange`,
`weightedDotRange`, and the fused `residualUpdateRange`). The range `[lo, hi)` of a flat tensor is
one stride-1 loop over `hi - lo` elements from `lo`. The element-wise loops, `normSqLoop` and
`residualLoop` are controlled by the index alone (`idx == stop`, `stop = rangeStop lo hi`): one
induction variable, the form of a hand-written loop, which matters at a range of 16 elements
(the strided loops of `Impl/TensorAlgebra.lean` count down a separate `count`, and a call on 16
elements was 10 to 18 % slower than a hand-written loop). `dotRange` and `weightedDotRange` use
`dotStrided` of `NumLean/Data/ArrayType/Impl/TensorAlgebra.lean` and `weightedDotStrided` here.
The reductions thread the accumulator through the loop as an argument (an unboxed scalar for
`Float`), starting from `0` and adding the terms left to right, in increasing index order.
`residualLoop` also threads the two sums of the fused residual update; it builds the result
structure `Tensor.ResidualUpdate` once, at its exit.

Bounds are `lcProof`: the range is inside the tensor by `hi ≤ n` (every index is `< hi ≤ n`), and
arrays have fewer than `USize.size` elements at run time, so `lo.toUSize + k` does not wrap. An
empty range (`hi ≤ lo`) has `hi - lo = 0` and runs nothing: the output is returned as it is.
-/

@[expose] public section

namespace NumLean

namespace Tensor

/-- The result of `Tensor.residualUpdateRange`: the updated residual `r`, the weighted sum of
squares `Σ star r[i] * r[i] * w[i]` and the sum of squares `Σ star r[i] * r[i]` of its entries in
the range. (Defined here, with the run-time loop that builds it, and used by the logical
definition in `NumLean/Data/Tensor/RangeKernels.lean`.) -/
structure ResidualUpdate (K : Type) {Ks : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    (n : Nat) where
  /-- The residual after the update. -/
  r : Tensor K (Fin n)
  /-- `Σ (star r[i] * r[i]) * w[i]` over the range, added left to right. -/
  weightedNormSq : K
  /-- `Σ star r[i] * r[i]` over the range, added left to right. -/
  normSq : K

end Tensor

namespace ArrayType

open Tensor Interfaces Algebra

set_option backward.do.legacy false

section Loops

variable {Ks : Type} {K : Type} [ArrayType Ks K] [RingOps K]

/-- `ys[i] := ys[i] + a * xs[i]` for the indices `idx, idx + 1, …` up to `stop`. -/
@[specialize] unsafe def axpyRangeLoop (a : K) (xs : Ks) (idx stop : USize) (ys : Ks) : Ks :=
  if idx == stop then
    ys
  else
    let y := ArrayType.uget ys idx lcProof + a * ArrayType.uget xs idx lcProof
    axpyRangeLoop a xs (idx + 1) stop (ArrayType.uset ys idx y lcProof)

/-- `ys[i] := xs[i] + a * ys[i]` for the indices `idx, idx + 1, …` up to `stop`. -/
@[specialize] unsafe def xpayRangeLoop (a : K) (xs : Ks) (idx stop : USize) (ys : Ks) : Ks :=
  if idx == stop then
    ys
  else
    let y := ArrayType.uget xs idx lcProof + a * ArrayType.uget ys idx lcProof
    xpayRangeLoop a xs (idx + 1) stop (ArrayType.uset ys idx y lcProof)

/-- `xs[i] := a * xs[i]` for the indices `idx, idx + 1, …` up to `stop`. -/
@[specialize] unsafe def scalRangeLoop (a : K) (idx stop : USize) (xs : Ks) : Ks :=
  if idx == stop then
    xs
  else
    scalRangeLoop a (idx + 1) stop (ArrayType.uset xs idx (a * ArrayType.uget xs idx lcProof)
      lcProof)

/-- `acc + star xs[idx] * xs[idx] + …` for the indices `idx, idx + 1, …` up to `stop`, left to
right. Controlled by the index alone (`idx == stop`): one induction variable, where `dotStrided` of
`x` with itself would count two indices and a count. -/
@[specialize] unsafe def normSqLoop [Star K] (xs : Ks) (idx stop : USize) (acc : K) : K :=
  if idx == stop then
    acc
  else
    let v := ArrayType.uget xs idx lcProof
    normSqLoop xs (idx + 1) stop (acc + star v * v)

/-- `acc + (star xs[xIdx] * ys[yIdx]) * ws[wIdx] + …` for `count` strided triples, left to
right. -/
@[specialize] unsafe def weightedDotStrided [Star K] (xs : Ks) (xIdx xStride : USize)
    (ys : Ks) (yIdx yStride : USize) (ws : Ks) (wIdx wStride : USize) (count : USize)
    (acc : K) : K :=
  if count == 0 then
    acc
  else
    weightedDotStrided xs (xIdx + xStride) xStride ys (yIdx + yStride) yStride
      ws (wIdx + wStride) wStride (count - 1)
      (acc + (star (ArrayType.uget xs xIdx lcProof) * ArrayType.uget ys yIdx lcProof)
        * ArrayType.uget ws wIdx lcProof)

end Loops

/-- The end of the range `[lo, hi)` as a `USize`: `hi`, or `lo` if the range is empty
(`hi ≤ lo`), so that a loop from `lo.toUSize` to `rangeStop lo hi` runs `hi - lo` times or not at
all. The two conversions are independent of each other and of the comparison (a `Nat` subtraction
first would put its result, a conversion and an addition between the arguments and the first
iteration of a loop of a few instructions). Exact when `hi < USize.size`, which is the case at run
time (`hi ≤ n` and arrays are smaller than `USize.size`). -/
@[inline] def rangeStop (lo hi : Nat) : USize :=
  if lo < hi then hi.toUSize else lo.toUSize

/-- The number `hi - lo` of elements of the range `[lo, hi)` as a `USize` (`0` if empty). -/
@[inline] def rangeCount (lo hi : Nat) : USize :=
  rangeStop lo hi - lo.toUSize

section Wrappers

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] {n : Nat}

/-- Run-time body of `Tensor.axpyRange` (`y[i] := y[i] + a * x[i]` for `lo ≤ i < hi`), attached
with `@[implemented_by]`: `axpyRangeLoop` from `lo` to `hi`, reading `x` and updating `y` (in place
if it is exclusive, copied once otherwise). Sound because every index touched is `< hi ≤ n`
(`lcProof` bounds) and arrays have fewer than `USize.size` elements; the empty range runs nothing.
The result is wrapped by `tensorOfData`, which trusts that the size of `y` is kept. -/
@[inline] unsafe def axpyRangeImpl (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : Tensor K (Fin n) :=
  tensorOfData (axpyRangeLoop a x.data lo.toUSize (rangeStop lo hi) y.data)

/-- Run-time body of `Tensor.xpayRange` (`y[i] := x[i] + a * y[i]` for `lo ≤ i < hi`), attached
with `@[implemented_by]`: `xpayRangeLoop` from `lo` to `hi`. Sound as for `axpyRangeImpl`. -/
@[inline] unsafe def xpayRangeImpl (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : Tensor K (Fin n) :=
  tensorOfData (xpayRangeLoop a x.data lo.toUSize (rangeStop lo hi) y.data)

/-- The loop of `Tensor.residualUpdateRange`: for the indices `idx, idx + 1, …` up to `stop`,
`r[i] := r[i] - a * Ad[i]`, `s₁ := s₁ + (star r[i] * r[i]) * w[i]` and
`s₂ := s₂ + star r[i] * r[i]` (with the updated `r[i]`), the two sums as loop arguments (unboxed
scalars for `Float`). The loop is controlled by the index alone (`idx == stop`), not by a second
counter: one induction variable less than the strided loops, which matters in a loop of this
size. The result structure is built once, when `stop` is reached. -/
@[specialize] unsafe def residualLoop [Star K] (a : K) (Ad ws : Ks) (idx stop : USize)
    (r : Ks) (s₁ s₂ : K) : Tensor.ResidualUpdate K n :=
  if idx == stop then
    { r := tensorOfData r, weightedNormSq := s₁, normSq := s₂ }
  else
    let v := ArrayType.uget r idx lcProof - a * ArrayType.uget Ad idx lcProof
    let sq := star v * v
    residualLoop a Ad ws (idx + 1) stop (ArrayType.uset r idx v lcProof)
      (s₁ + sq * ArrayType.uget ws idx lcProof) (s₂ + sq)

/-- Run-time body of `Tensor.residualUpdateRange`, attached with `@[implemented_by]`: one
`residualLoop` over `[lo, hi)`, from the sums `0`. The residual `r` is updated in place if it is
exclusive and copied once otherwise (`uset`); the entries outside the range are not touched, and
the empty range runs nothing. Sound because every index is `< hi ≤ n` (`lcProof` bounds). The size
of `r` is kept, which `tensorOfData` trusts. -/
@[inline] unsafe def residualUpdateRangeImpl [Star K] (a : K) (Ad w r : Tensor K (Fin n))
    (lo hi : Nat) (_h : hi ≤ n) : Tensor.ResidualUpdate K n :=
  residualLoop a Ad.data w.data lo.toUSize (rangeStop lo hi) r.data 0 0

/-- Run-time body of `Tensor.scalRange` (`x[i] := a * x[i]` for `lo ≤ i < hi`), attached with
`@[implemented_by]`: `scalRangeLoop` from `lo` to `hi`. Sound as for `axpyRangeImpl`. -/
@[inline] unsafe def scalRangeImpl (a : K) (x : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : Tensor K (Fin n) :=
  tensorOfData (scalRangeLoop a lo.toUSize (rangeStop lo hi) x.data)

/-- Run-time body of `Tensor.dotRange` (`∑ star x[i] * y[i]`, `lo ≤ i < hi`), attached with
`@[implemented_by]`: `dotStrided` with stride 1 from `lo` for `hi - lo` elements, from the
accumulator `0`, so the terms are added left to right in increasing `i`, as the fold of the
specification. Sound because every index read is `< hi ≤ n` (`lcProof` bounds). -/
@[inline] unsafe def dotRangeImpl [Star K] (x y : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : K :=
  dotStrided x.data lo.toUSize 1 y.data lo.toUSize 1 (rangeCount lo hi) 0

/-- Run-time body of `Tensor.normSqRange` (`∑ star x[i] * x[i]`): `normSqLoop` from `lo` to `hi`,
from the accumulator `0`, the same terms in the same order as `dotStrided` of `x` with itself.
Sound as for `dotRangeImpl`. -/
@[inline] unsafe def normSqRangeImpl [Star K] (x : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : K :=
  normSqLoop x.data lo.toUSize (rangeStop lo hi) 0

/-- Run-time body of `Tensor.weightedDotRange` (`∑ (star x[i] * y[i]) * w[i]`): the three-array
loop `weightedDotStrided` with stride 1, from the accumulator `0`. Sound as for `dotRangeImpl`. -/
@[inline] unsafe def weightedDotRangeImpl [Star K] (w x y : Tensor K (Fin n)) (lo hi : Nat)
    (_h : hi ≤ n) : K :=
  weightedDotStrided x.data lo.toUSize 1 y.data lo.toUSize 1 w.data lo.toUSize 1
    (rangeCount lo hi) 0

end Wrappers

end ArrayType

end NumLean
