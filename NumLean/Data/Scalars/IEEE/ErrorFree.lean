module

public import NumLean.Data.Scalars.IEEE.Exact
public import NumLean.Mathlib.Rounding.ErrorFreeGrid
@[expose] public section

/-!
# Error-free transformations: Fast2Sum, TwoSum, TwoProduct

Generic in `[ROps F] [IEEEBinary F]`, so they hold for `Float` and `Float32` alike. Each returns a
pair `(s, t)` of floats whose real values satisfy `toReal s + toReal t = toReal a + toReal b`
(resp. `toReal a * toReal b`) **exactly**, with `s` the rounded result and `t` its rounding error,
and `|toReal t| ≤ u |toReal s|` for the unit roundoff `u = unitRoundoff F`. The algorithms are
the textbook ones and are computable (one pass of `+`, `-`, `*` and `IEEEBinary.fma`).

* `fastTwoSum a b` (Dekker, 3 operations): `s = a + b`, `z = s - a`, `t = b - z`. Needs
  `|b| ≤ |a|`.
* `twoSum a b` (Knuth, 6 operations, branch free): `s = a + b`, `a' = s - b`, `b' = s - a'`,
  `t = (a - a') + (b - b')`. No hypothesis on the order of `a`, `b`. Of its six operations only the
  first two (`s` and `a'`) round; the other four are exact.
* `twoProd a b` (FMA based): `p = a * b`, `e = fma a b (-p)`.

The hypotheses are on `toReal` values (plan rule 3): operands finite; no overflow; for `twoProd`
no underflow of the product, `exactProductBound F ≤ |a b|` (or `a b = 0`). Fast2Sum and TwoSum are
exact **also with subnormals**: additions in the underflow range are exact, so no hypothesis on
the size of the result is needed. The proofs are in the pure-ℝ grid vocabulary
(`NumLean/Mathlib/Rounding/ErrorFreeGrid.lean`), transported by the bridge of `Binary.lean`.
-/

namespace NumLean.IEEEBinary

variable {F : Type} [ROps F] [IEEEBinary F]

theorem one_le_precision (F : Type) [ROps F] [IEEEBinary F] : 1 ≤ precision F := by
  have := Float.Model.Format.two_le_mantissaBits (format F)
  show 1 ≤ (format F).mantissaBits
  omega

theorem unitRoundoff_eq_zpow : unitRoundoff F = 2 ^ (-(precision F : ℤ)) := by
  rw [unitRoundoff_eq]; rfl

/-- **Fast2Sum** (Dekker): `s = a + b`, `t = b - ((a + b) - a)`. -/
def fastTwoSum (a b : F) : F × F :=
  let s := a + b
  let z := s - a
  (s, b - z)

/-- **TwoSum** (Knuth), no ordering of the operands. -/
def twoSum (a b : F) : F × F :=
  let s := a + b
  let a' := s - b
  let b' := s - a'
  (s, (a - a') + (b - b'))

/-- **TwoProd** with one fused multiply-add: `p = a * b`, `e = fma a b (-p)`. -/
def twoProd (a b : F) : F × F :=
  let p := a * b
  (p, fma a b (-p))

/-- **Fast2Sum is exact.** For finite `a`, `b` with `|b| ≤ |a|` and no overflow of `a + b`
(`|a + b| ≤ maxFinite F`), the pair `(s, t) = fastTwoSum a b` is finite, `s + t = a + b` exactly,
and `|t| ≤ u |s|`. -/
theorem fastTwoSum_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hord : |toReal b| ≤ |toReal a|) (hover : |toReal a + toReal b| ≤ maxFinite F) :
    let s := (fastTwoSum a b).1
    let t := (fastTwoSum a b).2
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| := by
  intro s t u
  have hp := one_le_precision F
  have hga := isBinaryFloat_toReal a
  have hgb := isBinaryFloat_toReal b
  have hs : ROps.IsFinite (a + b) := isFinite_add_of_abs_le ha hb hover
  have hn := isNearestFloat_add hs
  -- `z = s - a` is exact
  obtain ⟨hz, hzv⟩ : ROps.IsFinite (a + b - a) ∧
      toReal (a + b - a) = toReal (a + b) - toReal a := by
    obtain ⟨hy, hle⟩ := hn.isBinaryFloat_sub_of_abs_le hga hgb hord
    exact toReal_sub_of_isBinaryFloat hs ha hy (hle.trans (abs_toReal_le_maxFinite a))
  -- `t = b - z` is exact, it is the error of `s`
  have he := hn.isBinaryFloat_add_sub hp hga hgb
  have hmin := hn.abs_sub_add_le_min hga hgb
  have hbt : toReal b - (toReal (a + b) - toReal a) = toReal a + toReal b - toReal (a + b) := by
    ring
  obtain ⟨ht, htv⟩ : ROps.IsFinite (b - (a + b - a)) ∧
      toReal (b - (a + b - a)) = toReal b - toReal (a + b - a) := by
    refine toReal_sub_of_isBinaryFloat hb hz ?_ ?_
    · rw [hzv, hbt]; exact he
    · rw [hzv, hbt, abs_sub_comm]
      exact (hmin.trans (min_le_right _ _)).trans (abs_toReal_le_maxFinite b)
  refine ⟨hs, ht, ?_, ?_⟩
  · show toReal (a + b) + toReal (b - (a + b - a)) = _
    rw [htv, hzv]; ring
  · show |toReal (b - (a + b - a))| ≤ unitRoundoff F * |toReal (a + b)|
    rw [htv, hzv, hbt, unitRoundoff_eq_zpow, ← abs_neg, neg_sub]
    exact hn.abs_sub_add_le hp hga hgb

/-- **TwoSum is exact** (Knuth), for any order of the operands and also with subnormals.
For finite `a`, `b` that are small enough for the intermediate values not to overflow
(`2 |a| ≤ maxFinite F` and `2 |b| ≤ maxFinite F`), the pair `(s, t) = twoSum a b` is finite,
`s + t = a + b` exactly and `|t| ≤ u |s|`. Only `s = a + b` and `a' = s - b` round; `b' = s - a'`,
`a - a'`, `b - b'` and the final sum are exact. -/
theorem twoSum_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    let s := (twoSum a b).1
    let t := (twoSum a b).2
    let u := unitRoundoff F
    ROps.IsFinite s ∧ ROps.IsFinite t ∧ toReal s + toReal t = toReal a + toReal b ∧
      |toReal t| ≤ u * |toReal s| := by
  intro s t u
  have hp := one_le_precision F
  have hga := isBinaryFloat_toReal a
  have hgb := isBinaryFloat_toReal b
  have hAB : |toReal a + toReal b| ≤ maxFinite F := by
    refine (abs_add_le _ _).trans ?_; linarith
  -- `s = a + b`, the error `e = a + b - s`
  have hs : ROps.IsFinite (a + b) := isFinite_add_of_abs_le ha hb hAB
  have hn := isNearestFloat_add hs
  have he := hn.isBinaryFloat_add_sub hp hga hgb
  have hmin := hn.abs_sub_add_le_min hga hgb
  have hmA : |toReal (a + b) - (toReal a + toReal b)| ≤ |toReal a| :=
    hmin.trans (min_le_left _ _)
  have hmB : |toReal (a + b) - (toReal a + toReal b)| ≤ |toReal b| :=
    hmin.trans (min_le_right _ _)
  -- `a' = s - b`, the second rounding
  have ha'f : ROps.IsFinite (a + b - b) := by
    refine isFinite_sub_of_abs_le hs hb ?_
    have : toReal (a + b) - toReal b = toReal a - (toReal a + toReal b - toReal (a + b)) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm] at hmA
    linarith
  have hn' := isNearestFloat_sub ha'f
  have hn'' : Rounding.IsNearestFloat (precision F) (emin F) (toReal (a + b) + -toReal b)
      (toReal (a + b - b)) := by rwa [← sub_eq_add_neg]
  have hε := hn''.abs_sub_add_le_min (isBinaryFloat_toReal (a + b)) hgb.neg
  rw [abs_neg] at hε
  have hεB : |toReal (a + b - b) - (toReal (a + b) - toReal b)| ≤ |toReal b| := by
    have := hε.trans (min_le_right _ _)
    rwa [← sub_eq_add_neg] at this
  have hεf := hn''.isBinaryFloat_add_sub hp (isBinaryFloat_toReal (a + b)) hgb.neg
  -- `b' = s - a'` is exact
  have hb'grid := hn.isBinaryFloat_sub_sub hga hgb hn'
  obtain ⟨hb'f, hb'v⟩ : ROps.IsFinite (a + b - (a + b - b)) ∧
      toReal (a + b - (a + b - b)) = toReal (a + b) - toReal (a + b - b) := by
    refine toReal_sub_of_isBinaryFloat hs ha'f hb'grid ?_
    have : toReal (a + b) - toReal (a + b - b) =
        toReal b - (toReal (a + b - b) - (toReal (a + b) - toReal b)) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    linarith
  -- `a - a'` is exact
  have hdagrid := hn.isBinaryFloat_sub_sub_sub hp hga hgb hn'
  obtain ⟨hdaf, hdav⟩ : ROps.IsFinite (a - (a + b - b)) ∧
      toReal (a - (a + b - b)) = toReal a - toReal (a + b - b) := by
    refine toReal_sub_of_isBinaryFloat ha ha'f hdagrid ?_
    have : toReal a - toReal (a + b - b) =
        (toReal a + toReal b - toReal (a + b)) -
          (toReal (a + b - b) - (toReal (a + b) - toReal b)) := by ring
    rw [this]
    refine (abs_sub _ _).trans ?_
    rw [abs_sub_comm] at hmA hmB
    rw [abs_sub_comm] at hmB
    linarith
  -- `b - b'` is exact, it is the second rounding error
  obtain ⟨hdbf, hdbv⟩ : ROps.IsFinite (b - (a + b - (a + b - b))) ∧
      toReal (b - (a + b - (a + b - b))) = toReal b - toReal (a + b - (a + b - b)) := by
    refine toReal_sub_of_isBinaryFloat hb hb'f ?_ ?_
    · rw [hb'v]
      have : toReal b - (toReal (a + b) - toReal (a + b - b)) =
          -(toReal (a + b) + -toReal b - toReal (a + b - b)) := by ring
      rw [this]
      exact hεf.neg
    · rw [hb'v]
      have : toReal b - (toReal (a + b) - toReal (a + b - b)) =
          toReal (a + b - b) - (toReal (a + b) - toReal b) := by ring
      rw [this]
      exact hεB.trans (abs_toReal_le_maxFinite b)
  -- the final sum is the error `e`
  have hsum : toReal (a - (a + b - b)) + toReal (b - (a + b - (a + b - b))) =
      toReal a + toReal b - toReal (a + b) := by
    rw [hdav, hdbv, hb'v]; ring
  obtain ⟨htf, htv⟩ : ROps.IsFinite ((a - (a + b - b)) + (b - (a + b - (a + b - b)))) ∧
      toReal ((a - (a + b - b)) + (b - (a + b - (a + b - b)))) =
        toReal (a - (a + b - b)) + toReal (b - (a + b - (a + b - b))) := by
    refine toReal_add_of_isBinaryFloat hdaf hdbf ?_ ?_
    · rw [hsum]; exact he
    · rw [hsum, abs_sub_comm]
      exact hmA.trans (abs_toReal_le_maxFinite a)
  refine ⟨hs, htf, ?_, ?_⟩
  · show toReal (a + b) + toReal ((a - (a + b - b)) + (b - (a + b - (a + b - b)))) = _
    rw [htv, hsum]; ring
  · show |toReal ((a - (a + b - b)) + (b - (a + b - (a + b - b))))| ≤
      unitRoundoff F * |toReal (a + b)|
    rw [htv, hsum, unitRoundoff_eq_zpow, ← abs_neg, neg_sub]
    exact hn.abs_sub_add_le hp hga hgb

/-- The smallest product whose rounding error `twoProd` computes exactly, `2^(emin + 2 p - 1)`
(`2⁻⁹⁶⁹` for `Float`). Below it the error of a product can fall between the subnormals, so it is
not a float; `underflowBound F` (`2^(emin - 1)`) is far too small a threshold: the factors'
exponents have to add up to at least `emin`, and that is guaranteed by the size of the product,
not by its being above half the least subnormal. -/
noncomputable abbrev exactProductBound (F : Type) [ROps F] [IEEEBinary F] : ℝ :=
  2 ^ (emin F + 2 * (precision F : ℤ) - 1)

/-- **TwoProd is exact** (one FMA). For finite `a`, `b` with no overflow of the product
(`|a b| ≤ maxFinite F`) and no underflow of it (`a b = 0` or `exactProductBound F ≤ |a b|`), the pair
`(p, e) = twoProd a b` is finite, `p + e = a b` exactly and `|e| ≤ u |p|`. -/
theorem twoProd_spec {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hover : |toReal a * toReal b| ≤ maxFinite F)
    (hunder : toReal a * toReal b = 0 ∨ exactProductBound F ≤ |toReal a * toReal b|) :
    let p := (twoProd a b).1
    let e := (twoProd a b).2
    let u := unitRoundoff F
    ROps.IsFinite p ∧ ROps.IsFinite e ∧ toReal p + toReal e = toReal a * toReal b ∧
      |toReal e| ≤ u * |toReal p| := by
  intro p e u
  have hp := one_le_precision F
  have hga := isBinaryFloat_toReal a
  have hgb := isBinaryFloat_toReal b
  have hpf : ROps.IsFinite (a * b) := isFinite_mul_of_abs_le ha hb hover
  have hn := isNearestFloat_mul hpf
  -- the error `a b - p` is a float, and `|p - a b| ≤ u |p|`
  obtain ⟨hgrid, hrel⟩ : Rounding.IsBinaryFloat (precision F) (emin F)
        (toReal a * toReal b - toReal (a * b)) ∧
      |toReal (a * b) - toReal a * toReal b| ≤ 2 ^ (-(precision F : ℤ)) * |toReal (a * b)| := by
    rcases hunder with h0 | h1
    · have h0' : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a * toReal b) := by
        rw [h0]; exact Rounding.isBinaryFloat_zero
      rw [hn.eq_of_isBinaryFloat h0', sub_self, abs_zero]
      exact ⟨Rounding.isBinaryFloat_zero, by positivity⟩
    · exact hn.isBinaryFloat_mul_sub hp hga hgb h1
  have hnegf : ROps.IsFinite (-(a * b)) := isFinite_neg.2 hpf
  have hnegv : toReal (-(a * b)) = -toReal (a * b) := neg_exact hpf
  have habs : |toReal a * toReal b - toReal (a * b)| ≤ |toReal a * toReal b| := by
    have := hn.2 0 Rounding.isBinaryFloat_zero
    rw [abs_sub_comm] at this
    simpa [abs_sub_comm] using this
  obtain ⟨hef, hev⟩ := toReal_fma_of_isBinaryFloat ha hb hnegf
    (by rw [hnegv, ← sub_eq_add_neg]; exact hgrid)
    (by rw [hnegv, ← sub_eq_add_neg]; exact habs.trans hover)
  refine ⟨hpf, hef, ?_, ?_⟩
  · show toReal (a * b) + toReal (fma a b (-(a * b))) = _
    rw [hev, hnegv]; ring
  · show |toReal (fma a b (-(a * b)))| ≤ unitRoundoff F * |toReal (a * b)|
    rw [hev, hnegv, unitRoundoff_eq_zpow, ← sub_eq_add_neg, abs_sub_comm]
    exact hrel

end NumLean.IEEEBinary
