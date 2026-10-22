module

public import NumLean.Data.Tensor.Basic
public import NumLean.Interfaces.Rounding.ROps

@[expose] public section

/-!
# The max reduction of a nonempty vector tensor

`Tensor.maxEntry x` is the maximum of the entries of `x : Tensor R (Fin (n + 1))` under `ROps.max`:
a computable loop without allocation. Like `ROps.max` it propagates `NaN`. For finite entries
(`LawfulRoundingROps`, whose `max` is exact) the result is finite, an upper bound of all entries
and attained (`isFinite_maxEntry`, `toReal_le_toReal_maxEntry`, `exists_toReal_maxEntry_eq`).
It is the `vmax` of the max-shifted `logsumexp`/`softmax` of `NumLean/Rounding/LogSumExp.lean`.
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
  [LawfulRoundingROps R]

/-- The loop invariant of `maxEntry`: starting from a finite `m₀`, the fold of `max` over finite
`y` is finite, bounds `m₀` and every `yᵢ`, and equals `m₀` or some `yᵢ`. -/
theorem foldl_max_spec {n : ℕ} (y : Fin n → R) (hy : ∀ i, ROps.isFinite (y i) = true) (m₀ : R)
    (h₀ : ROps.isFinite m₀ = true) :
    ROps.isFinite (Fin.foldl n (fun m i => ROps.max m (y i)) m₀) = true ∧
      toReal m₀ ≤ toReal (Fin.foldl n (fun m i => ROps.max m (y i)) m₀) ∧
      (∀ i, toReal (y i) ≤ toReal (Fin.foldl n (fun m i => ROps.max m (y i)) m₀)) ∧
      (toReal (Fin.foldl n (fun m i => ROps.max m (y i)) m₀) = toReal m₀ ∨
        ∃ i, toReal (Fin.foldl n (fun m i => ROps.max m (y i)) m₀) = toReal (y i)) := by
  induction n generalizing m₀ with
  | zero => simp [Fin.foldl_zero, h₀]
  | succ n ih =>
    rw [Fin.foldl_succ]
    have hm := LawfulRoundingROps.isFinite_max h₀ (hy 0)
    have hmx := LawfulRoundingROps.max_exact h₀ (hy 0)
    obtain ⟨hf, hle, hall, hor⟩ := ih (fun i => y i.succ) (fun i => hy i.succ) _ hm
    refine ⟨hf, ?_, ?_, ?_⟩
    · exact (le_max_left _ _).trans (hmx ▸ hle)
    · intro i
      refine Fin.cases ?_ (fun i => ?_) i
      · exact (le_max_right _ _).trans (hmx ▸ hle)
      · exact hall i
    · rcases hor with h | ⟨i, hi⟩
      · rw [h, hmx]
        rcases le_total (toReal m₀) (toReal (y 0)) with hl | hl
        · exact Or.inr ⟨0, max_eq_right hl⟩
        · exact Or.inl (max_eq_left hl)
      · exact Or.inr ⟨i.succ, hi⟩

variable {n : ℕ} (x : Tensor R (Fin (n + 1)))

theorem isFinite_maxEntry (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true) :
    ROps.isFinite x.maxEntry = true :=
  (foldl_max_spec (fun i => x[i.succ]) (fun i => hx _) _ (hx 0)).1

theorem toReal_le_toReal_maxEntry (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true) (i : Fin (n + 1)) :
    toReal x[i] ≤ toReal x.maxEntry := by
  obtain ⟨-, h0, hall, -⟩ := foldl_max_spec (fun i => x[i.succ]) (fun i => hx _) _ (hx 0)
  refine Fin.cases ?_ (fun i => ?_) i
  · exact h0
  · exact hall i

theorem exists_toReal_maxEntry_eq (hx : ∀ i : Fin (n + 1), ROps.isFinite x[i] = true) :
    ∃ i : Fin (n + 1), toReal x.maxEntry = toReal x[i] := by
  obtain ⟨-, -, -, h⟩ := foldl_max_spec (fun i => x[i.succ]) (fun i => hx _) _ (hx 0)
  rcases h with h | ⟨i, hi⟩
  · exact ⟨0, h⟩
  · exact ⟨i.succ, hi⟩

end Spec

end NumLean.Tensor
