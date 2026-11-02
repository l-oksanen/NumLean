module

public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.Rounding.ROps
public import NumLean.Mathlib.Rounding.Loop

@[expose] public section

/-!
# The max reduction of a nonempty vector tensor

`Tensor.maxEntry x` is the maximum of the entries of `x : Tensor R (Fin (n + 1))` under `ROps.max`:
a computable loop without allocation. Like `ROps.max` it propagates `NaN`. For finite entries
(`LawfulRoundingROps`, whose `max` is exact) the result is finite, an upper bound of all entries
and attained (`isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq`).
It is the `vmax` of the max-shifted `logsumexp`/`softmax` of `NumLean/Algorithms/LogSumExp.lean`.
-/

namespace NumLean.Tensor

open Tensor

section Def

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

/-- The maximum of the entries of a nonempty vector tensor: a computable loop without allocation,
`NaN`-propagating like `ROps.max`. -/
@[inline] def maxEntry {n : ℕ} (x : Tensor R (Fin (n + 1))) : R :=
  Fin.foldl n (fun m i => ROps.max m x[i.succ]) x[0]

end Def

section Spec

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  [LawfulRoundingROps R] {n : ℕ} (x : Tensor R (Fin (n + 1)))

/-- `Rounding.foldl_max_spec` at `ROps.max` and the entries of a nonempty vector: the fold of
`maxEntry` is finite, bounds every entry and is attained. -/
private theorem maxEntry_spec (hx : ∀ i : Fin (n + 1), ROps.IsFinite x[i]) :
    ROps.IsFinite x.maxEntry ∧ toReal x[0] ≤ toReal x.maxEntry ∧
      (∀ i : Fin n, toReal x[i.succ] ≤ toReal x.maxEntry) ∧
      (toReal x.maxEntry = toReal x[0] ∨ ∃ i : Fin n, toReal x.maxEntry = toReal x[i.succ]) :=
  Rounding.foldl_max_spec (toReal := toReal) (IsFinite := (ROps.IsFinite ·))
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

end Spec

end NumLean.Tensor
