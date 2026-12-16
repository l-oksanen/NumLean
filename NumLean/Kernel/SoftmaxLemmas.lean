/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Softmax
public import NumLean.Kernel.MapLemmas
public import NumLean.Scalar.ROpsLemmas
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Mathlib.Analysis.SpecialFunctions.ExpLog

/-!
# The laws of the maximum, the minimum, `logsumexp` and `softmax`

The theorems about `Kernel/Softmax.lean`: `maxEntry_eq_foldl`, `minEntry_eq_foldl`, `minEntry_eq_neg_foldl`,
`mapMax_eq_maxEntry_map`; `sumExpSub_eq_foldl`, `getElem_softmax`; and at exact arithmetic `toReal_sumExpSub`,
`logSumExp_eq` (`Real.logSumExp` of the real image) and `softmax_eq`. The shift by the maximum cancels for every shift
(`Real.logSumExp_sub_const`, `Real.softmax_sub_const`).
-/

@[expose] public section

namespace NumLean.Tensor.Lemmas

open NumLean.KernelLang

section MaxEntry

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {n : ℕ} (x : R^[n + 1])

/-- `maxEntry` is the left fold of `ROps.max` over the entries, starting at the first entry. -/
theorem maxEntry_eq_foldl :
    x.maxEntry = Fin.foldl n (fun m i => ROps.max m x[i.succ]) x[(0 : Fin (n + 1))] :=
  mapMax_eq_foldl _ x _

/-- `minEntry` is the negated left fold of `ROps.max` over the negated entries, starting at the
negated first entry. -/
theorem minEntry_eq_neg_foldl :
    x.minEntry = -Fin.foldl n (fun m i => ROps.max m (-x[i.succ])) (-x[(0 : Fin (n + 1))]) := by
  unfold minEntry
  rw [mapMax_eq_foldl _ x _]

/-- `mapMax f` is `maxEntry` of the mapped tensor, so the bounds of `maxEntry` apply to it. -/
theorem mapMax_eq_maxEntry_map (f : R → R)
    (c : ∀ x : Tensor R (Fin (n + 1)),
      ReduceKernel R (Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[(0 : Fin (n + 1))])))
    (c' : ∀ x : Tensor R (Fin (n + 1)), MapKernel R (fun i : Fin (n + 1) => f x[i]) x) : x.mapMax f c = (x.map f c').maxEntry := by
  rw [maxEntry_eq_foldl, mapMax_eq_foldl]
  simp only [getElem_map]

section Exact

variable [ToReal R] [LawfulROps R]

open scoped Bridge in
/-- The fold of `ROps.min` is the negated fold of `ROps.max` on negated entries and start. -/
private theorem foldl_min_eq_neg_foldl_max {m : ℕ} (y : Fin m → R) (m₀ : R) :
    Fin.foldl m (fun s i => ROps.min s (y i)) m₀ =
      -Fin.foldl m (fun s i => ROps.max s (-y i)) (-m₀) := by
  induction m generalizing m₀ with
  | zero => simp [Fin.foldl_zero, neg_neg]
  | succ m ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ih, LawfulROps.min_eq_neg_max_neg, neg_neg]

/-- `minEntry` is the left fold of `ROps.min` over the entries, starting at the first entry
(the same shape as `maxEntry_eq_foldl`). -/
theorem minEntry_eq_foldl :
    x.minEntry = Fin.foldl n (fun m i => ROps.min m x[i.succ]) x[(0 : Fin (n + 1))] := by
  rw [minEntry_eq_neg_foldl, foldl_min_eq_neg_foldl_max]

end Exact

end MaxEntry

end NumLean.Tensor.Lemmas

namespace NumLean.Tensor

open NumLean.KernelLang NumLean.Tensor.Lemmas NumLean.Rounding

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

section Entries

variable {n : ℕ} (x : R^[n + 1])

/-- `sumExpSub` is the left-to-right loop from `0` over the shifted exponentials. -/
theorem Lemmas.sumExpSub_eq_foldl (m : R) :
    x.sumExpSub m = Fin.foldl (n + 1) (fun s i => s + ROps.exp (x[i] - m)) 0 :=
  mapSum_eq_foldl_fin _ x _

/-- The entries of `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. -/
theorem Lemmas.getElem_softmax (i : Fin (n + 1)) :
    x.softmax[i] = ROps.exp (x[i] - x.maxEntry) / x.sumExpSub x.maxEntry := by
  simp only [softmax, getElem_map]

end Entries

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

end NumLean.Tensor
