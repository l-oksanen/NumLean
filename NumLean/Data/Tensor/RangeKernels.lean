module

public import NumLean.Data.ArrayType.Impl.RangeKernels

/-!
# Element-wise BLAS-1 kernels over an index range

`axpyRange`, `xpayRange` and `scalRange` update the entries `lo ≤ i < hi` of a flat tensor
`Tensor K (Fin n)` and leave the others unchanged. The output argument is the last tensor argument
and also the result, as in BLAS: it is updated in place when it is exclusive and copied once
otherwise. The range is `[lo, hi)` with `hi ≤ n`; it is empty when `hi ≤ lo`.

The definitions are the specification through `Tensor.ofFn`; at run time they are the stride-1
`USize` loops of `NumLean/Data/ArrayType/Impl/RangeKernels.lean`, attached with
`@[implemented_by]`. The `getElem_*` lemmas state this definition's values (they are not algebraic
laws), and each entry is computed as in the loop (`y[i] + a * x[i]`, `x[i] + a * y[i]`,
`a * x[i]`), so floating-point results agree with the run-time bodies.
-/

@[expose] public section

namespace NumLean

namespace Tensor

open Interfaces Algebra

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [RingOps K] {n : Nat}

/-- `y[i] := y[i] + a * x[i]` for `lo ≤ i < hi`, the other entries of `y` unchanged. The CG update
`x += a * d` is `axpyRange a d x`. -/
@[implemented_by ArrayType.axpyRangeImpl]
def axpyRange (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat) (_h : hi ≤ n) : Tensor K (Fin n) :=
  ofFn fun i => if lo ≤ i.val ∧ i.val < hi then y[i] + a * x[i] else y[i]

/-- `y[i] := x[i] + a * y[i]` for `lo ≤ i < hi`, the other entries of `y` unchanged. -/
@[implemented_by ArrayType.xpayRangeImpl]
def xpayRange (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat) (_h : hi ≤ n) : Tensor K (Fin n) :=
  ofFn fun i => if lo ≤ i.val ∧ i.val < hi then x[i] + a * y[i] else y[i]

/-- `x[i] := a * x[i]` for `lo ≤ i < hi`, the other entries unchanged. -/
@[implemented_by ArrayType.scalRangeImpl]
def scalRange (a : K) (x : Tensor K (Fin n)) (lo hi : Nat) (_h : hi ≤ n) : Tensor K (Fin n) :=
  ofFn fun i => if lo ≤ i.val ∧ i.val < hi then a * x[i] else x[i]

theorem getElem_axpyRange (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n)
    (i : Fin n) :
    (axpyRange a x y lo hi h)[i] =
      if lo ≤ i.val ∧ i.val < hi then y[i] + a * x[i] else y[i] := by
  simp [axpyRange]

theorem getElem_xpayRange (a : K) (x y : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n)
    (i : Fin n) :
    (xpayRange a x y lo hi h)[i] =
      if lo ≤ i.val ∧ i.val < hi then x[i] + a * y[i] else y[i] := by
  simp [xpayRange]

theorem getElem_scalRange (a : K) (x : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n)
    (i : Fin n) :
    (scalRange a x lo hi h)[i] =
      if lo ≤ i.val ∧ i.val < hi then a * x[i] else x[i] := by
  simp [scalRange]

end Tensor

end NumLean
