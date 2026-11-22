module

public import NumLean.Rounding.Scalar
public import NumLean.Mathlib.Rounding.Gamma
public import NumLean.Mathlib.Rounding.Loop

/-!
# The error of a padded reduction: the hypothesis and the invariants

The reductions of the kernels (`NumLean/Kernel/Lib/Reduce.lean`) add `2 ^ 8` lane sums per work-group by a halving
tree, whatever the number of entries: with few entries most lanes are empty, and the tree adds zeros. A computed
value goes through more additions than there are entries, so the bound `γ (N - 1)` of
`LawfulRoundingTensorRingOps.tensorSum_error_le` needs that **adding a zero is exact**. That holds for IEEE
floats, and it is not a law of `LawfulRoundingROps`, which has it for the literal `0` on the left only
(`toReal_zero_add`).

* `AddZeroExact R`: a finite sum with an operand of value `0` has the value of the other operand. The hypothesis of
  the rounding laws of `sumRef`, `dotRef`, `gemvRef`, `gemvNewRef` (`Ring/TensorRingOpsLemmas.lean`); it holds for every
  `IEEEBinary` scalar (`Float32`, `Float64`) and for the exact models (`Lemmas.addZeroExact_of_ieeeBinary`,
  `Lemmas.addZeroExact_of_exact`).
* `Reduce.SumBound u m s S T`: the invariant of a sum of `m` entries, computed `s`, exact `S`, with `T` the sum
  of the absolute values: `|s - S| ≤ γ (m - 1) T`, and all of them `0` when there is no entry.
* `Reduce.DotBound u η m s S T`: the invariant of a fused sum of `m` products:
  `|s - S| ≤ γ m T + loopUnderflow u η m`.

* `Reduce.AddClosed u P`: a family of invariants kept by an addition that errs by `u |s₁ + s₂|` and is exact when
  an operand is `0`.

Both invariants are such families (`Reduce.Internal.SumBound.add`, `DotBound.add`,
`Ring/Internal/ReduceBound.lean`): the count of entries of a
subtree bounds the number of its additions that are not additions of a zero.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Rounding

/-- **Adding a zero is exact**: a finite sum `a + b` with an operand of value `0` has the value of the other
operand. It holds for IEEE floats (`x + ±0 = x`, and `±0 + ±0` is a zero); `LawfulRoundingROps` has it for the
literal `0` on the left only. -/
def AddZeroExact (R : Type) [ROps R] [ToReal R] : Prop :=
  ∀ a b : R, ROps.IsFinite (a + b) →
    (toReal a = 0 → toReal (a + b) = toReal b) ∧ (toReal b = 0 → toReal (a + b) = toReal a)

namespace Reduce

/-- The invariant of a computed sum `s` of `m` entries with the exact sum `S` and the sum `T` of the absolute
values: `|s - S| ≤ γ (m - 1) T` (whenever `(m - 1) u < 1`), `|S| ≤ T`, and with no entry all three are `0`. -/
def SumBound (u : ℝ) (m : ℕ) (s S T : ℝ) : Prop :=
  (m = 0 → s = 0 ∧ S = 0 ∧ T = 0) ∧ |S| ≤ T ∧ (GammaValid u (m - 1) → |s - S| ≤ gamma u (m - 1) * T)

/-- The invariant of a computed fused sum `s` of `m` products with the exact sum `S` and the sum `T` of the
absolute values: `|s - S| ≤ γ m T + (1 + γ (m - 1)) m η` (whenever `m u < 1`), `|S| ≤ T`, and with no product all
three are `0`. -/
def DotBound (u η : ℝ) (m : ℕ) (s S T : ℝ) : Prop :=
  (m = 0 → s = 0 ∧ S = 0 ∧ T = 0) ∧ |S| ≤ T ∧ (GammaValid u m → |s - S| ≤ gamma u m * T + loopUnderflow u η m)

/-- A family of invariants `P m s S T` (a count, a computed value, its exact value, the sum of the absolute values)
that holds for nothing and is kept by an addition `s` of `s₁` and `s₂` that errs by `u |s₁ + s₂|` and is exact
when an operand is `0`: the counts, the exact values and the sums add. `SumBound u` and `DotBound u η` are such
families (`Reduce.Internal.SumBound.addClosed`, `DotBound.addClosed`). -/
structure AddClosed (u : ℝ) (P : ℕ → ℝ → ℝ → ℝ → Prop) : Prop where
  /-- Nothing added. -/
  zero : P 0 0 0 0
  /-- An addition: the counts add. -/
  add : ∀ {m₁ m₂ : ℕ} {s₁ s₂ s S₁ S₂ T₁ T₂ : ℝ}, P m₁ s₁ S₁ T₁ → P m₂ s₂ S₂ T₂ →
    |s - (s₁ + s₂)| ≤ u * |s₁ + s₂| → (s₁ = 0 → s = s₂) → (s₂ = 0 → s = s₁) →
    P (m₁ + m₂) s (S₁ + S₂) (T₁ + T₂)

end Reduce

end NumLean.KernelLang
