module

public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Tensor.Internal.Notation.Elab
public import NumLean.Mathlib.Analysis.SpecialFunctions.ExpLog

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
# `logsumexp` and `softmax` as example algorithms

NumLean has no `logsumexp` or `softmax` operations, so these are documented example algorithms on
`R^[n]`. The sum of exponentials is the left-to-right loop `Fin.foldl` from `0`, as in the
reference kernels. The operations are in namespace `NumLean.Tensor` (`x.softmax`, `x.sumExp`).

Plain (unshifted) versions: `logSumExpNaive x = log (Σ exp xᵢ)` and
`softmaxNaive x i = exp xᵢ / Σ exp xⱼ`. Overflow of `exp` makes the result non-finite.

Max-shifted versions, on `R^[n+1]`: `m = x.maxEntry` (exact), `dᵢ = fl(xᵢ - m) ≤ 0`,
`eᵢ = fl(exp dᵢ)`, `s = Σ eᵢ` (`sumExpSub`), then `logSumExp x = fl(m + fl(log s))` and
`softmax x i = fl(eᵢ / s)`. They are the default `logSumExp` and `softmax`; the unshifted ones are
`logSumExpNaive` and `softmaxNaive`.

They are written on the element-wise API of `Tensor.map`: the shifted sum `sumExpSub` is one
`mapSum`, and `softmax` is `sumExpSub` followed by one `map` of `exp (xᵢ - m) / s`: two passes over
`x` after the maximum and no intermediate tensor, with `exp` computed twice per entry (the cheap
choice on a device, where memory traffic costs more than `exp`). The sum is still the
left-to-right loop `Fin.foldl` from `0` over the terms `exp (xᵢ - m)` (`sumExpSub_eq_foldl`), and
`softmax x i = exp (xᵢ - m) / sumExpSub x m` (`getElem_softmax`). The unshifted `sumExp`,
`logSumExpNaive` and `softmaxNaive` keep their loops. The shifted functions need
`[TensorKernelOps Rs R]`.

Exact values: at an exact scalar (`[LawfulROps R]`, `[LawfulTensorKernelOps Rs R]`)
`toReal_sumExpSub : toReal (x.sumExpSub m) = ∑ i, exp (xᵢ - toReal m)`,
`logSumExp_eq : toReal x.logSumExp = Real.logSumExp (toRealVec x)` and
`softmax_eq : toReal x.softmax[i] = Real.softmax (toRealVec x) i`. The shift `m = x.maxEntry`
cancels for every `m` (`Real.logSumExp_sub_const`, `Real.softmax_sub_const`).

The rounding-error bounds of all six functions at float scalars are in
`NumLean/Rounding/Algorithms.lean`.
-/

namespace NumLean.Tensor

open NumLean.Rounding

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

section Def

/-- The sum of the exponentials of the entries: a left-to-right loop from `0`. -/
@[inline] def sumExp {n : ℕ} (x : R^[n]) : R :=
  Fin.foldl n (fun s i => s + ROps.exp x[i]) 0

/-- `logsumexp`, unshifted: `log (Σ exp xᵢ)`. Overflows for large entries; see `logSumExp` for the
max-shifted version. -/
def logSumExpNaive {n : ℕ} (x : R^[n]) : R := ROps.log (sumExp x)

/-- `softmax`, unshifted: `exp xᵢ / Σ exp xⱼ`. -/
def softmaxNaive {n : ℕ} (x : R^[n]) : R^[n] :=
  let s := sumExp x
  Tensor.ofFn fun i => ROps.exp x[i] / s

variable [TensorKernelOps Rs R]

/-- The sum of the shifted exponentials `exp (xᵢ - m)`: one `mapSum`, a left-to-right loop from `0`
(`sumExpSub_eq_foldl`). -/
@[inline] def sumExpSub {n : ℕ} (x : R^[n + 1]) (m : R) : R :=
  x.mapSum fun v => ROps.exp (v - m)

/-- Max-shifted `logsumexp`: `m + log (Σ exp (xᵢ - m))` with `m = max xᵢ`. -/
def logSumExp {n : ℕ} (x : R^[n + 1]) : R :=
  let m := x.maxEntry
  m + ROps.log (sumExpSub x m)

/-- Max-shifted `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. Two passes after the
maximum: `s` is `sumExpSub x m` (one `mapSum`, nothing stored), and the result is one `map`
`exp (xᵢ - m) / s` (in place into `x` when `x` is not shared). So `exp` is computed twice per entry,
but `x` is read twice and written once, with no intermediate tensor: on a device, where `exp` is
much cheaper than memory traffic, this is the fast form. The two `exp (xᵢ - m)` are the same
rounded value, so the result is the one of storing the exponentials first, bit for bit. The
captured scalars are bound by `have`, so that they are kernel parameters. The value is that of
`getElem_softmax`. -/
def softmax {n : ℕ} (x : R^[n + 1]) : R^[n + 1] :=
  have m := x.maxEntry
  have s := x.sumExpSub m
  x.map fun v => ROps.exp (v - m) / s

end Def

section Kernel

variable [TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R]

section Spec

variable {n : ℕ} (x : R^[n + 1])

/-- `sumExpSub` is the left-to-right loop from `0` over the shifted exponentials. -/
theorem Lemmas.sumExpSub_eq_foldl (m : R) :
    x.sumExpSub m = Fin.foldl (n + 1) (fun s i => s + ROps.exp (x[i] - m)) 0 :=
  mapSum_eq_foldl_fin _ x _

open NumLean.Tensor.Lemmas

/-- The entries of `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. -/
theorem Lemmas.getElem_softmax (i : Fin (n + 1)) :
    x.softmax[i] = ROps.exp (x[i] - x.maxEntry) / x.sumExpSub x.maxEntry := by
  simp only [softmax, getElem_map]

end Spec

section Exact

variable [ToReal R] [LawfulROps R] {n : ℕ} (x : R^[n + 1])

/-- `toReal` of a left-to-right sum is the sum of the `toReal`s: `toReal` is additive. -/
private theorem Lemmas.toReal_foldl_add {k : ℕ} (f : Fin k → R) (a : R) :
    toReal (Fin.foldl k (fun s i => s + f i) a) = toReal a + ∑ i, toReal (f i) := by
  induction k generalizing a with
  | zero => simp
  | succ k ih =>
    rw [Fin.foldl_succ, ih, LawfulRCOps.toReal_add (K := R), Fin.sum_univ_succ]
    ring

/-- The exact value of the shifted sum: `sumExpSub x m` is `∑ i, exp (xᵢ - m)` for any shift `m`. -/
theorem Lemmas.toReal_sumExpSub (m : R) :
    toReal (x.sumExpSub m) = ∑ i, Real.exp (toRealVec x i - toReal m) := by
  rw [sumExpSub_eq_foldl, toReal_foldl_add, LawfulRCOps.toReal_zero (K := R), zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [LawfulROps.exp_eq_ofReal, LawfulROps.toReal_ofReal, LawfulROps.toReal_sub, toRealVec_apply]

/-- `logSumExp` is exact at an exact `R`: `toReal x.logSumExp = log (Σ exp xᵢ)`. The shift
`m = x.maxEntry` cancels for every `m`, so nothing is known about `maxEntry`. -/
theorem Lemmas.logSumExp_eq : toReal x.logSumExp = Real.logSumExp (toRealVec x) := by
  rw [logSumExp, LawfulRCOps.toReal_add (K := R), LawfulROps.log_eq_ofReal,
    LawfulROps.toReal_ofReal, toReal_sumExpSub]
  have h := Real.logSumExp_sub_const (toRealVec x) (toReal x.maxEntry)
  simp only [Real.logSumExp] at h ⊢
  linarith

/-- `softmax` is exact at an exact `R`: `toReal x.softmax[i] = exp xᵢ / Σ exp xⱼ`. -/
theorem Lemmas.softmax_eq (i : Fin (n + 1)) :
    toReal (x.softmax[i]) = Real.softmax (toRealVec x) i := by
  rw [getElem_softmax, LawfulROps.toReal_div, LawfulROps.exp_eq_ofReal,
    LawfulROps.toReal_ofReal, LawfulROps.toReal_sub, toReal_sumExpSub,
    ← Real.softmax_sub_const (toRealVec x) (toReal x.maxEntry) i]
  simp [Real.softmax]

end Exact

end Kernel

end NumLean.Tensor
