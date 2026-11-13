module

public import NumLean.Data.Tensor.Basic
public import NumLean.Data.Tensor.Map
public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# The max and min reductions of a nonempty vector tensor

`Tensor.maxEntry x` is the maximum of the entries of `x : Tensor R (Fin (n + 1))` under `ROps.max`:
`x.mapMax fun v => v` (`Tensor.mapMax`, `NumLean.Data.Tensor.Map`), one kernel on a device storage
and a loop without allocation on a host storage. Like `ROps.max` it propagates `NaN`, and it folds
from the first entry in the order of `maxEntry_eq_foldl`. For finite entries
(`LawfulRoundingROps`, whose `max` is exact) the result is finite, an upper bound of all entries
and attained (`isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq`).
It is the `vmax` of the max-shifted `logsumexp`/`softmax` of `NumLean/Algorithms/LogSumExp.lean`.

`Tensor.minEntry x` is the minimum, with the laws of `maxEntry`. `TensorKernelOps` has no min
reduction, so it is the max kernel on negated entries, `-(x.mapMax fun v => -v)`: still one kernel
on a device storage and a loop without allocation on a host storage. At floats
`-ROps.max (-a) (-b)` is bit for bit `ROps.min a b` (signed zeros and `NaN` included), so
`minEntry_eq_foldl` is the fold of `ROps.min` over the entries from the first one; the exact-model
law needs `LawfulROps`. The finite-entry laws are `isFinite_minEntry`, `toReal_minEntry_le_toReal`
and `exists_toReal_minEntry_eq`.
-/

namespace NumLean.Tensor

open Tensor

section Def

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  [TensorKernelOps Rs R]

/-- The maximum of the entries of a nonempty vector tensor: `x.mapMax fun v => v`, one kernel on a
device storage and a loop without allocation on a host storage, `NaN`-propagating like `ROps.max`,
folding from the first entry in the order of `maxEntry_eq_foldl`. -/
@[inline] def maxEntry {n : ℕ} (x : Tensor R (Fin (n + 1))) : R :=
  x.mapMax fun v => v

/-- The minimum of the entries of a nonempty vector tensor: the negated maximum of the negated
entries, `-(x.mapMax fun v => -v)`. `TensorKernelOps` has no min reduction, so this reuses the
max kernel: one kernel on a device storage and a loop without allocation on a host storage. At
floats it is bit for bit the fold of `ROps.min` (see `minEntry_eq_foldl` for the exact model and
`minEntry_eq_neg_foldl` for the fold of the definition). -/
@[inline] def minEntry {n : ℕ} (x : Tensor R (Fin (n + 1))) : R :=
  -(x.mapMax fun v => -v)

end Def

section Spec

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  [TensorKernelOps Rs R] [LawfulTensorKernelOps Rs R] {n : ℕ} (x : Tensor R (Fin (n + 1)))

/-- `maxEntry` is the left fold of `ROps.max` over the entries, starting at the first entry. -/
theorem maxEntry_eq_foldl :
    x.maxEntry = Fin.foldl n (fun m i => ROps.max m x[i.succ]) x[0] :=
  mapMax_eq_foldl _ x _

/-- `minEntry` is the negated left fold of `ROps.max` over the negated entries, starting at the
negated first entry. -/
theorem minEntry_eq_neg_foldl :
    x.minEntry = -Fin.foldl n (fun m i => ROps.max m (-x[i.succ])) (-x[0]) := by
  unfold minEntry
  rw [mapMax_eq_foldl _ x _]

section Exact

variable [ToReal R] [LawfulROps R]

private theorem neg_neg_exact (a : R) : - -a = a := by
  apply LawfulROps.toReal_bijective.1
  rw [LawfulRCOps.toReal_neg (K := R), LawfulRCOps.toReal_neg (K := R), neg_neg]

/-- In the exact model, `ROps.min a b = -ROps.max (-a) (-b)`. -/
private theorem min_eq_neg_max_neg (a b : R) : ROps.min a b = -ROps.max (-a) (-b) := by
  apply LawfulROps.toReal_bijective.1
  rw [LawfulRCOps.toReal_neg (K := R), LawfulROps.toReal_max, LawfulRCOps.toReal_neg (K := R),
    LawfulRCOps.toReal_neg (K := R), LawfulROps.toReal_min, max_neg_neg, neg_neg]

/-- The fold of `ROps.min` is the negated fold of `ROps.max` on negated entries and start. -/
private theorem foldl_min_eq_neg_foldl_max {m : ℕ} (y : Fin m → R) (m₀ : R) :
    Fin.foldl m (fun s i => ROps.min s (y i)) m₀ =
      -Fin.foldl m (fun s i => ROps.max s (-y i)) (-m₀) := by
  induction m generalizing m₀ with
  | zero => simp [Fin.foldl_zero, neg_neg_exact]
  | succ m ih =>
    rw [Fin.foldl_succ, Fin.foldl_succ, ih, min_eq_neg_max_neg, neg_neg_exact]

/-- `minEntry` is the left fold of `ROps.min` over the entries, starting at the first entry
(the same shape as `maxEntry_eq_foldl`). -/
theorem minEntry_eq_foldl :
    x.minEntry = Fin.foldl n (fun m i => ROps.min m x[i.succ]) x[0] := by
  rw [minEntry_eq_neg_foldl, foldl_min_eq_neg_foldl_max]

end Exact

variable [ToReal R] [LawfulRoundingROps R]

/-- `Rounding.foldl_max_spec` at `ROps.max` and the entries of a nonempty vector: the fold of
`maxEntry` is finite, bounds every entry and is attained. -/
private theorem maxEntry_spec (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.maxEntry ∧ toReal x[0] ≤ toReal x.maxEntry ∧
      (∀ i : Fin n, toReal x[i.succ] ≤ toReal x.maxEntry) ∧
      (toReal x.maxEntry = toReal x[0] ∨ ∃ i : Fin n, toReal x.maxEntry = toReal x[i.succ]) :=
  maxEntry_eq_foldl x ▸ Rounding.foldl_max_spec (toReal := toReal) (IsFinite := (ROps.IsFinite ·))
    LawfulRoundingROps.isFinite_max LawfulRoundingROps.toReal_max (fun i => x[i.succ])
    (fun i => hx _) _ (hx 0)

theorem isFinite_maxEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.maxEntry :=
  (maxEntry_spec x hx).1

theorem toReal_le_toReal_maxEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) (i : Fin (n + 1)) :
    toReal x[i] ≤ toReal x.maxEntry := by
  obtain ⟨-, h0, hall, -⟩ := maxEntry_spec x hx
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h0
  · exact hall i

theorem exists_toReal_maxEntry_eq (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ∃ i : Fin (n + 1), toReal x.maxEntry = toReal x[i] := by
  obtain ⟨-, -, -, h⟩ := maxEntry_spec x hx
  rcases h with h | ⟨i, hi⟩
  · exact ⟨0, h⟩
  · exact ⟨i.succ, hi⟩


/-- `Rounding.foldl_max_spec` on the negated entries: `minEntry` is finite, below every entry
and attained. -/
private theorem minEntry_spec (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.minEntry ∧ toReal x.minEntry ≤ toReal x[0] ∧
      (∀ i : Fin n, toReal x.minEntry ≤ toReal x[i.succ]) ∧
      (toReal x.minEntry = toReal x[0] ∨ ∃ i : Fin n, toReal x.minEntry = toReal x[i.succ]) := by
  have hneg : ∀ i : Fin (n + 1), ROps.IsFinite (-x[i]) := fun i =>
    LawfulRoundingROps.isFinite_neg.2 (hx i)
  have H : ∀ F : R, F = Fin.foldl n (fun m i => ROps.max m (-x[i.succ])) (-x[0]) →
      ROps.IsFinite F ∧ toReal (-x[0]) ≤ toReal F ∧
        (∀ i : Fin n, toReal (-x[i.succ]) ≤ toReal F) ∧
        (toReal F = toReal (-x[0]) ∨ ∃ i : Fin n, toReal F = toReal (-x[i.succ])) := by
    intro F hF
    subst hF
    exact Rounding.foldl_max_spec (toReal := toReal)
      (IsFinite := (ROps.IsFinite ·)) LawfulRoundingROps.isFinite_max
      LawfulRoundingROps.toReal_max (fun i : Fin n => -x[i.succ]) (fun i => hneg _) _ (hneg 0)
  have hH := H _ rfl
  rw [minEntry_eq_neg_foldl]
  generalize Fin.foldl n (fun m i => ROps.max m (-x[i.succ])) (-x[0]) = F at hH
  obtain ⟨hf, h0, hall, hor⟩ := hH
  have hn : ∀ i : Fin (n + 1), toReal (-x[i]) = -toReal x[i] := fun i =>
    LawfulRoundingROps.toReal_neg (hx i)
  have hF : toReal (-F) = -toReal F := LawfulRoundingROps.toReal_neg hf
  have hn0 : toReal (-x[0]) = -toReal x[0] := LawfulRoundingROps.toReal_neg (hx 0)
  rw [hn0] at h0 hor
  refine ⟨LawfulRoundingROps.isFinite_neg.2 hf, ?_, fun i => ?_, ?_⟩
  · rw [hF]; linarith
  · have := hall i
    rw [hn] at this
    rw [hF]; linarith
  · rcases hor with h | ⟨i, hi⟩
    · left
      rw [hF, h]
      ring
    · right
      refine ⟨i, ?_⟩
      rw [hF, hi, hn]
      ring

theorem isFinite_minEntry (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.minEntry :=
  (minEntry_spec x hx).1

theorem toReal_minEntry_le_toReal (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) (i : Fin (n + 1)) :
    toReal x.minEntry ≤ toReal x[i] := by
  obtain ⟨-, h0, hall, -⟩ := minEntry_spec x hx
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h0
  · exact hall i

theorem exists_toReal_minEntry_eq (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ∃ i : Fin (n + 1), toReal x.minEntry = toReal x[i] := by
  obtain ⟨-, -, -, h⟩ := minEntry_spec x hx
  rcases h with h | ⟨i, hi⟩
  · exact ⟨0, h⟩
  · exact ⟨i.succ, hi⟩

end Spec

end NumLean.Tensor
