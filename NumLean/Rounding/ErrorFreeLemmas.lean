/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.ErrorFree
@[expose] public section

/-!
# Lemmas on the error-free transformations

Facts of `NumLean/Rounding/ErrorFree.lean` beyond its exactness statements: Fast2Sum under the
classical exponent condition, the grid facts of TwoSum and TwoProd, and `roundToIntMagic` off the
ties.
-/

namespace NumLean.IEEEBinary

variable {F : Type} [ROps F] [IEEEBinary F]

/-- **Fast2Sum under the exponent condition.** `fastTwoSum_spec` for finite `a`, `b` such that
`a = 0` or `a` has the exponent of `b` or a larger one: `2^E ≤ |a|` and `|b| < 2^(E+1)` for some `E`
(the classical condition `e_a ≥ e_b`; `|b| > |a|` is allowed, `a` and `b` in one binade). There is
no overflow if `|a + b| ≤ maxFinite F`. The pair `(s, t) = fastTwoSum a b` is finite,
`s + t = a + b` exactly and `|t| ≤ u |s|`. -/
theorem fastTwoSum_spec_of_exponent_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hexp : toReal a = 0 ∨ ∃ E : ℤ, (2 : ℝ) ^ E ≤ |toReal a| ∧ |toReal b| < 2 ^ (E + 1))
    (hover : |toReal a + toReal b| ≤ maxFinite F) :
    let s := (fastTwoSum a b).1
    let t := (fastTwoSum a b).2
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| :=
  Internal.IEEEBinary.fastTwoSum_spec_of_exponent_le ha hb hexp hover

/-- The first component of `twoSum` is a nearest float of the exact sum (no tie rule), and the
second one is a float with `s + t = a + b`: the facts of `twoSum_spec` in the form that the grid
lemmas take. -/
theorem twoSum_isNearestFloat {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a + toReal b)
        (toReal (twoSum a b).1) ∧
      Rounding.IsBinaryFloat (precision F) (emin F) (toReal (twoSum a b).2) ∧
      toReal (twoSum a b).1 + toReal (twoSum a b).2 = toReal a + toReal b := by
  obtain ⟨hs, ht, hst, -⟩ := twoSum_spec ha hb hA hB
  exact ⟨isNearestFloat_add hs, isBinaryFloat_toReal _, hst⟩

/-- The error of `twoSum` is at most `|b|`. -/
theorem abs_snd_twoSum_le_right {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    |toReal (twoSum a b).2| ≤ |toReal b| := by
  obtain ⟨hn, -, hst⟩ := twoSum_isNearestFloat ha hb hA hB
  have := (hn.abs_sub_add_le_min (isBinaryFloat_toReal a) (isBinaryFloat_toReal b)).trans
    (min_le_right _ _)
  rwa [show toReal (twoSum a b).1 - (toReal a + toReal b) = -toReal (twoSum a b).2 by
    linarith, abs_neg] at this

/-- The sum of `twoSum` is at most `|a| + 2 |b|` (the carry bound). -/
theorem abs_fst_twoSum_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    |toReal (twoSum a b).1| ≤ |toReal a| + 2 * |toReal b| := by
  obtain ⟨-, -, hst⟩ := twoSum_isNearestFloat ha hb hA hB
  have h1 := abs_snd_twoSum_le_right ha hb hA hB
  have h2 : toReal (twoSum a b).1 = toReal a + toReal b - toReal (twoSum a b).2 := by linarith
  rw [h2]
  refine (abs_sub _ _).trans ?_
  linarith [abs_add_le (toReal a) (toReal b)]

/-- `twoSum` keeps a common grid `2^k ℤ` of the operands. -/
theorem onGrid_twoSum {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) {k : ℤ}
    (hak : Rounding.OnGrid k (toReal a)) (hbk : Rounding.OnGrid k (toReal b)) :
    Rounding.OnGrid k (toReal (twoSum a b).1) ∧ Rounding.OnGrid k (toReal (twoSum a b).2) := by
  obtain ⟨hn, -, hst⟩ := twoSum_isNearestFloat ha hb hA hB
  have h1 := hn.onGrid (one_le_precision F) (hak.add hbk)
  refine ⟨h1, ?_⟩
  rw [show toReal (twoSum a b).2 = (toReal a + toReal b) - toReal (twoSum a b).1 by linarith]
  exact (hak.add hbk).sub h1

/-- The error of `twoSum` lies below the last bit of its sum. -/
theorem belowGrid_twoSum {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    Rounding.BelowGrid (toReal (twoSum a b).2) (toReal (twoSum a b).1) := by
  obtain ⟨hn, ht, hst⟩ := twoSum_isNearestFloat ha hb hA hB
  rw [← hst] at hn
  exact hn.belowGrid_of_add (one_le_precision F) ht

/-- **TwoProd stays on the product grid.** Under the hypotheses of `twoProd_spec`, if `a` is a
multiple of `2 ^ k` and `b` of `2 ^ k'`, both parts of `twoProd a b` are multiples of
`2 ^ (k + k')`: the product is rounded to a nearest float (`IsNearestFloat.onGrid`), and the error
is `a b - p`. -/
theorem onGrid_twoProd {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hover : |toReal a * toReal b| ≤ maxFinite F)
    (hunder : toReal a * toReal b = 0 ∨ exactProductBound F ≤ |toReal a * toReal b|)
    {k k' : ℤ} (hak : Rounding.OnGrid k (toReal a)) (hbk : Rounding.OnGrid k' (toReal b)) :
    Rounding.OnGrid (k + k') (toReal (twoProd a b).1) ∧
      Rounding.OnGrid (k + k') (toReal (twoProd a b).2) := by
  obtain ⟨-, -, hsum, -⟩ := twoProd_spec ha hb hover hunder
  have hpf : ROps.IsFinite (a * b) := isFinite_mul_of_abs_le ha hb hover
  have hp : Rounding.OnGrid (k + k') (toReal (a * b)) :=
    (isNearestFloat_mul hpf).onGrid (one_le_precision F) (hak.mul hbk)
  refine ⟨hp, ?_⟩
  have h2 : toReal (twoProd a b).2 = toReal a * toReal b - toReal (a * b) := by
    have : toReal (a * b) + toReal (twoProd a b).2 = toReal a * toReal b := hsum
    linarith
  rw [h2]
  exact (hak.mul hbk).sub hp

/-- Off the ties, `roundToIntMagic` is Mathlib's `round`, the same integer as the library's rounding
`ROps.round` (ties away from zero) and as C `round`/`rint`. -/
theorem toReal_roundToIntMagic_of_not_tie {x : F} (hx : ROps.IsFinite x)
    (h2p : TwoPowInRange F (precision F)) (hrange : |toReal x| ≤ 2 ^ ((precision F : ℤ) - 2))
    (hnt : ∀ m : ℤ, toReal x ≠ m + 1 / 2) :
    toReal (roundToIntMagic x) = round (toReal x) := by
  obtain ⟨-, n, hn, -, hnear⟩ := roundToIntMagic_spec hx h2p hrange
  rw [hn, round_eq]
  set m0 : ℤ := ⌊toReal x + 1 / 2⌋ with hm0
  have h1 : (m0 : ℝ) ≤ toReal x + 1 / 2 := Int.floor_le _
  have h2 : toReal x + 1 / 2 < m0 + 1 := Int.lt_floor_add_one _
  have h3 : (m0 : ℝ) ≠ toReal x + 1 / 2 := fun h => hnt (m0 - 1) (by push_cast; linarith)
  have h4 : (m0 : ℝ) < toReal x + 1 / 2 := lt_of_le_of_ne h1 h3
  have h5 := hnear m0
  have hlt : |(m0 : ℝ) - toReal x| < 1 / 2 := by
    rw [abs_lt]; constructor <;> linarith
  have hn2 : |(n : ℝ) - toReal x| < 1 / 2 := lt_of_le_of_lt h5 hlt
  have : n = m0 := by
    by_contra hne
    have : (1 : ℝ) ≤ |(n : ℝ) - m0| := by
      have : (1 : ℤ) ≤ |n - m0| := Int.one_le_abs (sub_ne_zero.2 hne)
      exact_mod_cast this
    have : |(n : ℝ) - m0| ≤ |(n : ℝ) - toReal x| + |(m0 : ℝ) - toReal x| := by
      calc |(n : ℝ) - m0| = |((n : ℝ) - toReal x) - ((m0 : ℝ) - toReal x)| := by congr 1; ring
        _ ≤ _ := abs_sub _ _
    linarith
  rw [this]

end NumLean.IEEEBinary
