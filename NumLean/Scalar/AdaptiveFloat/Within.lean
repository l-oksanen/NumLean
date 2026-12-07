/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.Internal.AdaptiveFloat.Grow
/-!
# The validity predicate `Within` and its side conditions

Tier 2: statements about the type `AdaptiveFloat F` of `NumLean/Scalar/AdaptiveFloat.lean`.

The exact arithmetic of `AdaptiveFloat F` holds for values that are bounded in
magnitude and live on a grid. This file defines that predicate and the three named side conditions
the graded theorems use, so that no statement carries raw exponent arithmetic.

* `Within U g e`: `e` is nonoverlapping, every component is a multiple of `2 ^ g`, and the magnitude
  sum is at most `2 ^ U`. Finite components are implied (`Nonoverlapping.isFinite`).
  `Within.mono`, `within_empty`, `within_ofFloat`.
* `ProductExact F g`: a nonzero product on the grid `2 ^ g` is at least `exactProductBound F`, so
  `twoProd` of it is exact (`ProductExact.exactProductBound_le`, `ProductExact.mono`).
* `FitsMargin F V`: `2 ^ (V + 2)` is at most `maxFinite F`, the room `GrowMargin` asks for when the
  magnitude sum is at most `2 ^ V` (`FitsMargin.two_zpow_le_maxFinite`, `FitsMargin.mono`).
* `GrowBudget F k`: at most `2 ^ (p - 4)` `grow` calls, so that `growFactor F ^ k ≤ 2`
  (`GrowBudget.growFactor_pow_le`, `GrowBudget.mono`).
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace AdaptiveFloat


open NumLean.AdaptiveFloat.Lemmas
section SideConditions

variable (F : Type) [ROps F] [IEEEBinary F]

/-- A product of two numbers on the grids `2 ^ g₁` and `2 ^ g₂` with `ProductExact F (g₁ + g₂)`
is zero or at least `exactProductBound F`: the underflow side condition of `twoProd_spec`. -/
def ProductExact (g : ℤ) : Prop := emin F + 2 * (precision F : ℤ) - 1 ≤ g

/-- Room for the magnitude: `FitsMargin F V` gives `2 ^ (V + 2) ≤ maxFinite F`, which is the
overflow margin of `grow` (`GrowMargin`) for values of magnitude sum at most `2 ^ V`. -/
def FitsMargin (V : ℤ) : Prop := V + 2 < (format F).maxExponent + precision F

/-- The number of `grow` calls one operation makes is at most `2 ^ (p - 4)`: it bounds the growth
`growFactor F ^ k ≤ 2` of the magnitude sum along the calls. -/
def GrowBudget (k : ℕ) : Prop := 16 * k ≤ 2 ^ precision F

variable {F}

instance (g : ℤ) : Decidable (ProductExact F g) := Int.decLe _ _

instance (V : ℤ) : Decidable (FitsMargin F V) := Int.decLt _ _

instance (k : ℕ) : Decidable (GrowBudget F k) := Nat.decLe _ _

theorem ProductExact.exactProductBound_le {g : ℤ} (h : ProductExact F g) :
    exactProductBound F ≤ (2 : ℝ) ^ g :=
  zpow_le_zpow_right₀ (by norm_num) h

theorem ProductExact.mono {g g' : ℤ} (hg : g ≤ g') (h : ProductExact F g) : ProductExact F g' :=
  le_trans h hg

theorem FitsMargin.two_zpow_le_maxFinite {V : ℤ} (h : FitsMargin F V) :
    (2 : ℝ) ^ (V + 2) ≤ maxFinite F := by
  have hp := two_le_precision F
  obtain ⟨k, hk⟩ : ∃ k : ℕ, precision F = k + 1 := ⟨precision F - 1, by omega⟩
  have hP : (precision F : ℤ) = k + 1 := by rw [hk]; push_cast; ring
  unfold FitsMargin at h
  show _ ≤ (2 ^ (format F).mantissaBits - 1) * 2 ^ (format F).maxExponent
  have hm : (format F).mantissaBits = k + 1 := hk
  rw [hm]
  have h1 : (2 : ℝ) ^ k ≤ 2 ^ (k + 1) - 1 := by
    have : (1 : ℝ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
    rw [pow_succ]; linarith
  calc (2 : ℝ) ^ (V + 2) ≤ 2 ^ ((k : ℤ) + (format F).maxExponent) :=
        zpow_le_zpow_right₀ (by norm_num) (by omega)
    _ = 2 ^ k * 2 ^ (format F).maxExponent := by
        rw [zpow_add₀ two_ne_zero, zpow_natCast]
    _ ≤ _ := mul_le_mul_of_nonneg_right h1 (by positivity)

theorem FitsMargin.mono {V V' : ℤ} (hV : V' ≤ V) (h : FitsMargin F V) : FitsMargin F V' :=
  lt_of_le_of_lt (by omega) h

theorem GrowBudget.mono {k k' : ℕ} (hk : k ≤ k') (h : GrowBudget F k') : GrowBudget F k :=
  le_trans (by omega) h

theorem GrowBudget.growFactor_pow_le {k : ℕ} (h : GrowBudget F k) : growFactor F ^ k ≤ 2 := by
  set x : ℝ := 2 ^ (3 - (precision F : ℤ)) with hx
  have hx0 : 0 ≤ x := by positivity
  have hkx : (k : ℝ) * x ≤ 1 / 2 := by
    have h' : (16 : ℝ) * k ≤ 2 ^ precision F := by exact_mod_cast h
    have h2 : x = 8 / 2 ^ precision F := by
      rw [hx, sub_eq_add_neg, zpow_add₀ two_ne_zero, zpow_neg, zpow_natCast]; norm_num; rfl
    rw [h2]
    have hp : (0 : ℝ) < 2 ^ precision F := by positivity
    rw [mul_div_assoc', div_le_iff₀ hp]
    linarith
  -- `(1 + x) ^ j (1 - j x) ≤ 1`, because `(1 + x) (1 - (j + 1) x) ≤ 1 - j x`
  have key : ∀ j : ℕ, (j : ℝ) * x ≤ 1 → (1 + x) ^ j * (1 - j * x) ≤ 1 := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      intro hj
      push_cast at hj ⊢
      have hj' : (j : ℝ) * x ≤ 1 := by nlinarith
      have := ih hj'
      have hp : 0 ≤ (1 + x) ^ j := by positivity
      have h3 : (1 + x) * (1 - (j + 1) * x) ≤ 1 - j * x := by
        nlinarith [mul_nonneg hx0 hx0, Nat.cast_nonneg (α := ℝ) j]
      calc (1 + x) ^ (j + 1) * (1 - (j + 1) * x)
          = (1 + x) ^ j * ((1 + x) * (1 - (j + 1) * x)) := by ring
        _ ≤ (1 + x) ^ j * (1 - j * x) := mul_le_mul_of_nonneg_left h3 hp
        _ ≤ 1 := this
  have := key k (by linarith)
  have hp : 0 ≤ (1 + x) ^ k := by positivity
  show (1 + x) ^ k ≤ 2
  nlinarith

/-- The magnitude bound of a `sum`: `2 (2 ^ U₁ + 2 ^ U₂) ≤ 2 ^ (max U₁ U₂ + 2)`. -/
theorem Lemmas.two_mul_zpow_add_zpow_le {U₁ U₂ : ℤ} :
    2 * ((2 : ℝ) ^ U₁ + 2 ^ U₂) ≤ 2 ^ (max U₁ U₂ + 2) := by
  have h1 : (2 : ℝ) ^ U₁ ≤ 2 ^ max U₁ U₂ := zpow_le_zpow_right₀ (by norm_num) (le_max_left _ _)
  have h2 : (2 : ℝ) ^ U₂ ≤ 2 ^ max U₁ U₂ := zpow_le_zpow_right₀ (by norm_num) (le_max_right _ _)
  rw [zpow_add₀ two_ne_zero]
  norm_num
  linarith


end SideConditions

section Within

variable {F : Type} {n : ℕ} [ByteRepr F n] [NeZero n] [ROps F] [IEEEBinary F]

/-- **The validity predicate** of the exact arithmetic: `e` is nonoverlapping, every component is a
multiple of `2 ^ g`, and the magnitude sum is at most `2 ^ U`. The grid is what makes `twoProd`
exact (see `ProductExact`), the magnitude bound what keeps `grow` from overflowing (see
`FitsMargin`). The components are finite, which follows from `Nonoverlapping` (they are nonzero
reals, `Nonoverlapping.isFinite`), so there is no field for it. -/
structure Within (U g : ℤ) (e : AdaptiveFloat F) : Prop where
  /-- the components are nonoverlapping -/
  nonoverlapping : e.Nonoverlapping
  /-- every component is a multiple of `2 ^ g` -/
  onGrid : ∀ x ∈ e.values, Rounding.OnGrid g x
  /-- the magnitude sum is at most `2 ^ U` -/
  magSum_le : e.magSum ≤ (2 : ℝ) ^ U

/-- What an exact operation guarantees about its result `s`: `s` is nonoverlapping, its components
are multiples of `2 ^ g`, its value is exactly `value`, its magnitude sum is at most `bound` and it
has at most `maxSize` components. It is the common conclusion of `growAll_spec`, `sum_bound`,
`scale_spec` and `mul_bound`, which differ only in `g`, `value`, `bound` and `maxSize`. -/
structure ExactResult (g : ℤ) (value bound : ℝ) (maxSize : ℕ) (s : AdaptiveFloat F) : Prop where
  /-- the components of the result are nonoverlapping -/
  nonoverlapping : s.Nonoverlapping
  /-- every component of the result is a multiple of `2 ^ g` -/
  onGrid : ∀ x ∈ s.values, Rounding.OnGrid g x
  /-- the value of the result is exactly `value` -/
  eval_eq : s.eval = value
  /-- the magnitude sum of the result is at most `bound` -/
  magSum_le : s.magSum ≤ bound
  /-- the result has at most `maxSize` components -/
  size_le : s.size ≤ maxSize

theorem Within.mono {U U' g g' : ℤ} {e : AdaptiveFloat F} (hU : U ≤ U') (hg : g' ≤ g)
    (h : Within U g e) : Within U' g' e where
  nonoverlapping := h.nonoverlapping
  onGrid x hx := (h.onGrid x hx).mono hg
  magSum_le := h.magSum_le.trans (zpow_le_zpow_right₀ (by norm_num) hU)

/-- A value `Within U g` has at most `U - g + 1` components. -/
theorem Within.size_le {U g : ℤ} {e : AdaptiveFloat F} (h : Within U g e) :
    e.size ≤ (U - g + 1).toNat := by
  have := Rounding.Nonoverlapping.length_le h.nonoverlapping
    (fun x hx => h.onGrid x (List.mem_of_mem_head? hx)) h.magSum_le
  simpa [values, size, ← length_toList] using this

theorem Lemmas.within_empty {U g : ℤ} : Within U g (empty : AdaptiveFloat F) where
  nonoverlapping := nonoverlapping_empty
  onGrid x hx := by simp [values] at hx
  magSum_le := by rw [magSum_empty]; positivity

theorem Lemmas.within_ofFloat {U g : ℤ} {a : F} (ha : ROps.IsFinite a) (hU : |toReal a| ≤ (2 : ℝ) ^ U)
    (hg : Rounding.OnGrid g (toReal a)) : Within U g (ofFloat a) where
  nonoverlapping := nonoverlapping_ofFloat ha
  onGrid x hx := by
    simp only [values, toList_ofFloat] at hx
    split_ifs at hx
    · obtain rfl : x = toReal a := by simpa using hx
      exact hg
    · simp at hx
  magSum_le := by
    simp only [magSum, values, toList_ofFloat]
    split_ifs
    · simpa [Rounding.magSum_cons] using hU
    · simp [Rounding.magSum_nil]; positivity

end Within

end AdaptiveFloat

end NumLean
