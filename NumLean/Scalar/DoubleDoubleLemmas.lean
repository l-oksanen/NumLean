/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Scalar.DoubleDouble

/-!
# Lemmas on double-double numbers

Tier 2. The lemmas of `NumLean/Scalar/DoubleDouble.lean` that the proofs of the specifications use,
and that clients use too: `eval_ofFloat` and `isNormalized_ofFloat` for `ofFloat`;
`IsNormalized.abs_lo_le` and `IsNormalized.abs_lo_le_two_zpow` for the size of the low part;
`normalize_spec_of_exponent_le`, the exactness of `normalize` under the exponent condition of
Fast2Sum; and the facts on `productBound` (`underflowBound_eq_productBound`,
`exactProductBound_le_productBound`, `productBound_pos`).
-/

@[expose] public section

namespace NumLean

open IEEEBinary

namespace DoubleDouble

variable {F : Type} [ROps F] [IEEEBinary F]

theorem Lemmas.eval_ofFloat (a : F) : (ofFloat a).eval = toReal a := by
  simp [ofFloat, DoubleDouble.eval, toReal_zero]

open NumLean.DoubleDouble.Lemmas

theorem Lemmas.isNormalized_ofFloat {a : F} (ha : ROps.IsFinite a) : (ofFloat a).IsNormalized := by
  refine ⟨ha, isFinite_zero, ?_⟩
  rw [eval_ofFloat]
  exact Rounding.isNearestFloat_self (isBinaryFloat_toReal a)

theorem IsNormalized.abs_lo_le {x : DoubleDouble F} (h : x.IsNormalized) :
    |toReal x.lo| ≤ unitRoundoff F * |toReal x.hi| := by
  have hn : Rounding.IsNearestFloat (precision F) (emin F)
      (toReal x.hi + toReal x.lo) (toReal x.hi) := h.2.2
  have := hn.abs_sub_add_le (one_le_precision F) (isBinaryFloat_toReal x.hi)
    (isBinaryFloat_toReal x.lo)
  rw [unitRoundoff_eq_zpow]
  simpa using this

/-- The low part of a normalized pair is at most half the spacing at `hi`: `|hi| < 2^(E+1)` gives
`|lo| ≤ 2^(E - p)` (`|lo| ≤ u |hi|` is the coarser `abs_lo_le`). -/
theorem IsNormalized.abs_lo_le_two_zpow {x : DoubleDouble F} (h : x.IsNormalized) {E : ℤ}
    (hE : |toReal x.hi| < 2 ^ (E + 1)) :
    |toReal x.lo| ≤ 2 ^ (E - (precision F : ℤ)) :=
  Rounding.IsNearestFloat.abs_le_two_zpow_of_abs_lt (one_le_precision F)
    (isBinaryFloat_toReal x.lo) h.2.2 hE

/-- `normalize` is exact under the exponent condition of Fast2Sum: `hi = 0`, or `2^E ≤ |hi|` and
`|lo| < 2^(E+1)` for some `E` (`fastTwoSum_spec_of_exponent_le`). -/
theorem Lemmas.normalize_spec_of_exponent_le {x : DoubleDouble F} (hhi : ROps.IsFinite x.hi)
    (hlo : ROps.IsFinite x.lo)
    (hexp : toReal x.hi = 0 ∨
      ∃ E : ℤ, (2 : ℝ) ^ E ≤ |toReal x.hi| ∧ |toReal x.lo| < 2 ^ (E + 1))
    (hover : |x.eval| ≤ maxFinite F) :
    (normalize x).IsNormalized ∧ (normalize x).eval = x.eval := by
  obtain ⟨hs, ht, hv, -⟩ := fastTwoSum_spec_of_exponent_le hhi hlo hexp hover
  refine ⟨⟨hs, ht, ?_⟩, hv⟩
  have hn := isNearestFloat_add hs
  have hv' : (normalize x).eval = x.eval := hv
  show Rounding.IsNearestFloat _ _ (normalize x).eval (toReal (x.hi + x.lo))
  rw [hv']
  exact hn

theorem Lemmas.underflowBound_eq_productBound :
    underflowBound F = unitRoundoff F ^ 3 * productBound F := by
  rw [underflowBound_eq, unitRoundoff_eq_zpow, ← zpow_natCast, ← zpow_mul, ← zpow_add₀ (by norm_num)]
  show (2 : ℝ) ^ (emin F) / 2 = _
  have : -(precision F : ℤ) * (3 : ℕ) + (emin F + 3 * (precision F : ℤ) - 1) = emin F - 1 := by
    push_cast; ring
  rw [this, zpow_sub_one₀ (by norm_num), div_eq_mul_inv]

theorem Lemmas.exactProductBound_le_productBound : exactProductBound F ≤ productBound F := by
  have := one_le_precision F
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

theorem Lemmas.productBound_pos : 0 < productBound F := by positivity

end DoubleDouble

end NumLean
