module

public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.Map
public import NumLean.Tensor.MapLemmas
public import NumLean.Scalar.ROps
public import NumLean.Scalar.ROpsLemmas

/-!
# The max and min reductions of a nonempty vector tensor

`Tensor.maxEntry x` is the maximum of the entries of `x : Tensor K (Fin (n + 1))` under `ROps.max`:
`x.mapMax fun v => v` (`Tensor.mapMax`, `NumLean.Tensor.Map`), one kernel on a device storage
and a loop without allocation on a host storage. Like `ROps.max` it propagates `NaN`, and it folds
from the first entry in the order of `maxEntry_eq_foldl`. For finite entries
(`LawfulRoundingROps`, whose `max` is exact) the result is finite, an upper bound of all entries
and attained (`isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq`, in
`NumLean/Rounding/TensorLemmas.lean`). It is the `vmax` of the max-shifted `logsumexp`/`softmax`
of `NumLean/Algorithms/LogSumExp.lean`. `mapMax_eq_maxEntry_map` turns `x.mapMax f` into
`(x.map f).maxEntry`, so these bounds apply to `mapMax` too.

`Tensor.minEntry x` is the minimum, with the laws of `maxEntry`. `TensorKernelOps` has no min
reduction, so it is the max kernel on negated entries, `-(x.mapMax fun v => -v)`: still one kernel
on a device storage and a loop without allocation on a host storage. At floats
`-ROps.max (-a) (-b)` is bit for bit `ROps.min a b` (signed zeros and `NaN` included), so
`minEntry_eq_foldl` is the fold of `ROps.min` over the entries from the first one; the exact-model
law needs `LawfulROps`. The finite-entry laws are `isFinite_minEntry`, `toReal_minEntry_le_toReal`
and `exists_toReal_minEntry_eq`, also in `NumLean/Rounding/TensorLemmas.lean`.
-/

@[expose] public section

namespace NumLean.Tensor

open Tensor

section Def

variable {K Ks : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorKernelOps Ks K]

/-- The maximum of the entries of a nonempty vector tensor: `x.mapMax fun v => v`, one kernel on a
device storage and a loop without allocation on a host storage, `NaN`-propagating like `ROps.max`,
folding from the first entry in the order of `maxEntry_eq_foldl`. -/
@[inline] def maxEntry {n : ℕ} (x : Tensor K (Fin (n + 1))) : K :=
  x.mapMax fun v => v

/-- The minimum of the entries of a nonempty vector tensor: the negated maximum of the negated
entries, `-(x.mapMax fun v => -v)`. `TensorKernelOps` has no min reduction, so this reuses the
max kernel: one kernel on a device storage and a loop without allocation on a host storage. At
floats it is bit for bit the fold of `ROps.min` (see `minEntry_eq_foldl` for the exact model and
`minEntry_eq_neg_foldl` for the fold of the definition). -/
@[inline] def minEntry {n : ℕ} (x : Tensor K (Fin (n + 1))) : K :=
  -(x.mapMax fun v => -v)

end Def

section Spec

variable {K Ks : Type} [ROps K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
  [TensorKernelOps Ks K] [LawfulTensorKernelOps Ks K] {n : ℕ} (x : Tensor K (Fin (n + 1)))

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
theorem mapMax_eq_maxEntry_map (f : K → K) {nparam : ℕ} {k : KernelExpr K 1 nparam}
    {params : Fin nparam → K} (hk : IsKernel₁ k params f) :
    x.mapMax f hk = (x.map f hk).maxEntry := by
  rw [maxEntry_eq_foldl, mapMax_eq_foldl]
  simp only [getElem_map]

section Exact

variable [ToReal K] [LawfulROps K]

open scoped Bridge in
/-- The fold of `ROps.min` is the negated fold of `ROps.max` on negated entries and start. -/
private theorem foldl_min_eq_neg_foldl_max {m : ℕ} (y : Fin m → K) (m₀ : K) :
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

end Spec

end NumLean.Tensor
