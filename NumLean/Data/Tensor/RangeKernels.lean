module

public import NumLean.Data.ArrayType.Impl.RangeKernels
public import NumLean.Interfaces.Algebra.RCLike

/-!
# BLAS-1 kernels over an index range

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

section Kernels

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

/-! ### Reductions

`dotRange`, `normSqRange` and `weightedDotRange` are the sequential left fold from `0` over the
indices of the range in increasing order (`rangeIndices`); the specification lemmas `*_eq_foldl` say
exactly that, with no reordering, so floating-point results are those of the run-time loops. -/

/-- The indices `i : Fin n` with `lo ≤ i < hi`, in increasing order. -/
def rangeIndices (n lo hi : Nat) : List (Fin n) :=
  (List.finRange n).filter fun i => decide (lo ≤ i.val ∧ i.val < hi)

theorem mem_rangeIndices {n lo hi : Nat} {i : Fin n} :
    i ∈ rangeIndices n lo hi ↔ lo ≤ i.val ∧ i.val < hi := by
  simp [rangeIndices]

section Reductions

variable [Star K]

/-- `∑ star x[i] * y[i]` over `lo ≤ i < hi`, added left to right from `0`. -/
@[implemented_by ArrayType.dotRangeImpl]
def dotRange (x y : Tensor K (Fin n)) (lo hi : Nat) (_h : hi ≤ n) : K :=
  (rangeIndices n lo hi).foldl (fun acc i => acc + star x[i] * y[i]) 0

/-- `∑ star x[i] * x[i]` over `lo ≤ i < hi`, added left to right from `0`. -/
@[implemented_by ArrayType.normSqRangeImpl]
def normSqRange (x : Tensor K (Fin n)) (lo hi : Nat) (_h : hi ≤ n) : K :=
  (rangeIndices n lo hi).foldl (fun acc i => acc + star x[i] * x[i]) 0

/-- `∑ (star x[i] * y[i]) * w[i]` over `lo ≤ i < hi`, added left to right from `0`, the product
parenthesized as `(star x[i] * y[i]) * w[i]` (a weighted `r * r * w`). -/
@[implemented_by ArrayType.weightedDotRangeImpl]
def weightedDotRange (w x y : Tensor K (Fin n)) (lo hi : Nat) (_h : hi ≤ n) : K :=
  (rangeIndices n lo hi).foldl (fun acc i => acc + (star x[i] * y[i]) * w[i]) 0

theorem dotRange_eq_foldl (x y : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) :
    dotRange x y lo hi h =
      (rangeIndices n lo hi).foldl (fun acc i => acc + star x[i] * y[i]) 0 := rfl

theorem normSqRange_eq_foldl (x : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) :
    normSqRange x lo hi h =
      (rangeIndices n lo hi).foldl (fun acc i => acc + star x[i] * x[i]) 0 := rfl

theorem weightedDotRange_eq_foldl (w x y : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) :
    weightedDotRange w x y lo hi h =
      (rangeIndices n lo hi).foldl (fun acc i => acc + (star x[i] * y[i]) * w[i]) 0 := rfl

/-! ### Fused residual update -/

/-- The fused residual update of a Krylov solver, in one pass over `lo ≤ i < hi`:
`r'[i] := r[i] - a * Ad[i]`, the entries of `r` outside the range unchanged, together with
`Σ (star r'[i] * r'[i]) * w[i]` and `Σ star r'[i] * r'[i]` over the range. `r` is the output
argument: updated in place when exclusive, copied once otherwise. The specification is the three
separate computations, through the new `r'`: `getElem_residualUpdateRange_r`,
`residualUpdateRange_weightedNormSq` and `residualUpdateRange_normSq` (the sums are the sequential
sums of `weightedDotRange` and `normSqRange`, in increasing `i`). -/
@[implemented_by ArrayType.residualUpdateRangeImpl]
def residualUpdateRange (a : K) (Ad w r : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) :
    ResidualUpdate K n :=
  let r' : Tensor K (Fin n) :=
    ofFn fun i => if lo ≤ i.val ∧ i.val < hi then r[i] - a * Ad[i] else r[i]
  { r := r'
    weightedNormSq := weightedDotRange w r' r' lo hi h
    normSq := normSqRange r' lo hi h }

theorem getElem_residualUpdateRange_r (a : K) (Ad w r : Tensor K (Fin n)) (lo hi : Nat)
    (h : hi ≤ n) (i : Fin n) :
    (residualUpdateRange a Ad w r lo hi h).r[i] =
      if lo ≤ i.val ∧ i.val < hi then r[i] - a * Ad[i] else r[i] := by
  simp [residualUpdateRange]

theorem residualUpdateRange_weightedNormSq (a : K) (Ad w r : Tensor K (Fin n)) (lo hi : Nat)
    (h : hi ≤ n) :
    let u := residualUpdateRange a Ad w r lo hi h
    u.weightedNormSq = weightedDotRange w u.r u.r lo hi h := rfl

theorem residualUpdateRange_normSq (a : K) (Ad w r : Tensor K (Fin n)) (lo hi : Nat)
    (h : hi ≤ n) :
    let u := residualUpdateRange a Ad w r lo hi h
    u.normSq = normSqRange u.r lo hi h := rfl

end Reductions

end Kernels

section Norm

/- `RCOps R K` provides the ring structure (and `Star K`) of `K`: a second `RingOps K` would be a
diamond, so this section does not use the `RingOps K` of the one above. -/

variable {Ks : Type} {K : Type} [ArrayType Ks K] [HasDefaultFlatRepr K Ks] {n : Nat}
  {R : Type} [ROps R] [RCOps R K]

/-- The 2-norm of the range: `sqrt (re (∑ star x[i] * x[i]))`, as `rnorm` of a tensor. -/
def norm2Range (x : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) : R :=
  ROps.sqrt (RCOps.re (normSqRange x lo hi h))

theorem norm2Range_def (x : Tensor K (Fin n)) (lo hi : Nat) (h : hi ≤ n) :
    norm2Range (R := R) x lo hi h = ROps.sqrt (RCOps.re (normSqRange x lo hi h)) := rfl

end Norm

end Tensor

end NumLean
