module

public import NumLean.Data.Scalars.IEEE.Exact
public import NumLean.Mathlib.Rounding.ErrorFreeGrid
public import NumLean.Mathlib.Rounding.Nonoverlapping
@[expose] public section

/-!
# Error-free transformations: Fast2Sum, TwoSum, TwoProduct

Generic in `[ROps F] [IEEEBinary F]`, so they hold for `Float64` and `Float32` alike. Each returns a
pair `(s, t)` of floats whose real values satisfy `toReal s + toReal t = toReal a + toReal b`
(resp. `toReal a * toReal b`) **exactly**, with `s` the rounded result and `t` its rounding error,
and `|toReal t| ≤ u |toReal s|` for the unit roundoff `u = unitRoundoff F`. The algorithms are
the textbook ones and are computable (one pass of `+`, `-`, `*` and `IEEEBinary.fma`). They are
`@[inline]`, so that at `Float64`/`Float32` the pair is not allocated and the floats are not boxed
(`Benchmarks/FmaBenchmark.lean`: a call of the generic function is about 7 times slower).

* `fastTwoSum a b` (Dekker, 3 operations): `s = a + b`, `z = s - a`, `t = b - z`. Needs
  `|b| ≤ |a|` (`fastTwoSum_spec`), or the weaker classical exponent condition, `a = 0` or
  `2^E ≤ |a|` and `|b| < 2^(E+1)` (`fastTwoSum_spec_of_exponent_le`), which allows `|b| > |a|` in
  the same binade.
* `twoSum a b` (Knuth, 6 operations, branch free): `s = a + b`, `a' = s - b`, `b' = s - a'`,
  `t = (a - a') + (b - b')`. No hypothesis on the order of `a`, `b`. Of its six operations only the
  first two (`s` and `a'`) round; the other four are exact.
  On the grid (no tie rule): `|t| ≤ min |a| |b|`, `|s| ≤ |a| + 2 |b|`, a common grid `2^k ℤ` of
  `a`, `b` is kept (`onGrid_twoSum`), and `t` lies below the last bit of `s` (`belowGrid_twoSum`).
* `twoProd a b` (FMA based): `p = a * b`, `e = fma a b (-p)`.

The hypotheses are on `toReal` values (plan rule 3): operands finite; no overflow; for `twoProd`
no underflow of the product, `exactProductBound F ≤ |a b|` (or `a b = 0`). Fast2Sum and TwoSum are
exact **also with subnormals**: additions in the underflow range are exact, so no hypothesis on
the size of the result is needed. The proofs are in the pure-ℝ grid vocabulary
(`NumLean/Mathlib/Rounding/ErrorFreeGrid.lean`), transported by the bridge of `Binary.lean`.
-/

namespace NumLean.IEEEBinary

variable {F : Type} [ROps F] [IEEEBinary F]

/-- **Fast2Sum** (Dekker): `s = a + b`, `t = b - ((a + b) - a)`. -/
@[inline] def fastTwoSum (a b : F) : F × F :=
  let s := a + b
  let z := s - a
  (s, b - z)

/-- **TwoSum** (Knuth), no ordering of the operands. -/
@[inline] def twoSum (a b : F) : F × F :=
  let s := a + b
  let a' := s - b
  let b' := s - a'
  (s, (a - a') + (b - b'))

/-- **TwoProd** with one fused multiply-add: `p = a * b`, `e = fma a b (-p)`. -/
@[inline] def twoProd (a b : F) : F × F :=
  let p := a * b
  (p, fma a b (-p))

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
      |toReal t| ≤ u * |toReal s| := by
  intro s t u
  have hp := one_le_precision F
  have hga := isBinaryFloat_toReal a
  have hgb := isBinaryFloat_toReal b
  have hs : ROps.IsFinite (a + b) := isFinite_add_of_abs_le ha hb hover
  have hn := isNearestFloat_add hs
  -- `z = s - a` is exact
  have hz' : Rounding.IsBinaryFloat (precision F) (emin F) (toReal (a + b) - toReal a) ∧
      |toReal (a + b) - toReal a| ≤ maxFinite F := by
    rcases hexp with h0 | ⟨E, hE, hbE⟩
    · have hr := hn.eq_of_isBinaryFloat (by rw [h0, zero_add]; exact hgb)
      rw [hr, h0, zero_add, sub_zero]
      exact ⟨hgb, abs_toReal_le_maxFinite b⟩
    · obtain ⟨h1, h2⟩ := hn.isBinaryFloat_sub_of_exponent_le hp hga hgb hE hbE
      exact ⟨h1, h2.trans (max_le (max_le (abs_toReal_le_maxFinite a) (abs_toReal_le_maxFinite b))
        (abs_toReal_le_maxFinite (a + b)))⟩
  obtain ⟨hz, hzv⟩ : ROps.IsFinite (a + b - a) ∧
      toReal (a + b - a) = toReal (a + b) - toReal a :=
    toReal_sub_of_isBinaryFloat hs ha hz'.1 hz'.2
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
  refine fastTwoSum_spec_of_exponent_le ha hb ?_ hover
  by_cases h0 : toReal a = 0
  · exact Or.inl h0
  · obtain ⟨E, hE1, hE2⟩ := exists_mem_Ico_zpow (abs_pos.2 h0) (by norm_num : (1 : ℝ) < 2)
    exact Or.inr ⟨E, hE1, hord.trans_lt hE2⟩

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

/-- The error of `twoSum` is at most `|a|`. -/
theorem abs_snd_twoSum_le_left {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hA : 2 * |toReal a| ≤ maxFinite F) (hB : 2 * |toReal b| ≤ maxFinite F) :
    |toReal (twoSum a b).2| ≤ |toReal a| := by
  obtain ⟨hn, -, hst⟩ := twoSum_isNearestFloat ha hb hA hB
  have := (hn.abs_sub_add_le_min (isBinaryFloat_toReal a) (isBinaryFloat_toReal b)).trans
    (min_le_left _ _)
  rwa [show toReal (twoSum a b).1 - (toReal a + toReal b) = -toReal (twoSum a b).2 by
    linarith, abs_neg] at this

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

/-- The smallest product whose rounding error `twoProd` computes exactly, `2^(emin + 2 p - 1)`
(`2⁻⁹⁶⁹` for `Float64`). Below it the error of a product can fall between the subnormals, so it is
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
  have hnegv : toReal (-(a * b)) = -toReal (a * b) := toReal_neg hpf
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

/-! ## Rounding to an integer with the magic number

`roundToIntMagic x = (x + c) - c` with `c = 1.5 · 2^(p-1) = 2^(p-1) + 2^(p-2)`. For
`|x| ≤ 2^(p-2)` the sum `x + c` lies in `[2^(p-1), 2^p]`, where the floats are exactly the
integers: the addition rounds `x` to an integer, and the subtraction of `c` is exact (Sterbenz). -/

/-- The magic constant `c = 1.5 · 2^(p-1)` (`6755399441055744` for `Float64`, `12582912` for
`Float32`): `2^(p-1) + 2^(p-2)`, a sum of two exact powers of two. Compute it once outside a loop. -/
def magicConstant (F : Type) [ROps F] [IEEEBinary F] : F :=
  twoPow F ((precision F : ℤ) - 1) + twoPow F ((precision F : ℤ) - 2)

/-- **Round to the nearest integer with the magic number**: `(x + c) - c`. -/
def roundToIntMagic (x : F) : F := (x + magicConstant F) - magicConstant F

/-- **`roundToIntMagic` rounds to the nearest integer, exactly.** For a finite `x` with
`|x| ≤ 2^(p-2)` (the range is sharp, see `IsNearestFloat.magic_round`), and `2^p` a finite float
(`TwoPowInRange F p`, true for every IEEE format), the result is finite, it is an integer `n` with
`|n| ≤ 2^(p-2)`, and **`n` is a nearest integer to `x`**: `|n - x| ≤ |m - x|` for every integer `m`.

*Ties.* If `x = m + 1/2` the two integers `m`, `m + 1` are equally near and the theorem allows
either; in IEEE arithmetic (round to nearest even) the sum is rounded to an even float, and since
`c` is even (`p ≥ 3`) the result is the **even** one of the two (`0.5 ↦ 0`, `1.5 ↦ 2`, `2.5 ↦ 2`,
`-0.5 ↦ 0`; checked in `Tests/IEEEErrorFree.lean`). This is the C `rint` / `roundeven`, not the
library's `ROps.round`, which rounds ties away from zero: they agree exactly off the ties
(`toReal_roundToIntMagic_of_not_tie`). -/
theorem roundToIntMagic_spec {x : F} (hx : ROps.IsFinite x) (h2p : TwoPowInRange F (precision F))
    (hrange : |toReal x| ≤ 2 ^ ((precision F : ℤ) - 2)) :
    ROps.IsFinite (roundToIntMagic x) ∧ ∃ n : ℤ, toReal (roundToIntMagic x) = n ∧
      |(n : ℝ)| ≤ 2 ^ ((precision F : ℤ) - 2) ∧
      ∀ m : ℤ, |(n : ℝ) - toReal x| ≤ |(m : ℝ) - toReal x| := by
  have hpk := two_le_precision F
  obtain ⟨k, hk⟩ : ∃ k : ℕ, precision F = k + 2 := ⟨precision F - 2, by omega⟩
  have hP : (precision F : ℤ) = k + 2 := by rw [hk]; push_cast; ring
  have hem : emin F < 0 := Float.Model.Format.minExponent_neg (format F)
  obtain ⟨h2p1, h2p2⟩ := h2p
  have hr2k : (2 : ℝ) ^ ((precision F : ℤ) - 2) = 2 ^ k := by
    rw [hP, show (k : ℤ) + 2 - 2 = ((k : ℕ) : ℤ) by ring, zpow_natCast]
  rw [hr2k] at hrange
  -- the two powers of two and their sum `c`
  have hin1 : TwoPowInRange F ((precision F : ℤ) - 1) := ⟨by omega, by omega⟩
  have hin2 : TwoPowInRange F ((precision F : ℤ) - 2) := ⟨by omega, by omega⟩
  have hv1 : toReal (twoPow F ((precision F : ℤ) - 1)) = 2 * 2 ^ k := by
    rw [toReal_twoPow hin1, show (precision F : ℤ) - 1 = ((k + 1 : ℕ) : ℤ) by rw [hP]; push_cast; ring,
      zpow_natCast]; ring
  have hv2 : toReal (twoPow F ((precision F : ℤ) - 2)) = 2 ^ k := by
    rw [toReal_twoPow hin2, show (precision F : ℤ) - 2 = ((k : ℕ) : ℤ) by rw [hP]; ring,
      zpow_natCast]
  have hq : (0 : ℝ) < 2 ^ k := by positivity
  -- `2^(p)` does not overflow
  have hmf : (2 : ℝ) ^ (k + 2) ≤ maxFinite F := by
    have hme : (2 : ℝ) ≤ 2 ^ (format F).maxExponent := by
      calc (2 : ℝ) = 2 ^ (1 : ℤ) := by norm_num
        _ ≤ 2 ^ (format F).maxExponent := zpow_le_zpow_right₀ (by norm_num) (by omega)
    have hk4 : (4 : ℝ) ≤ 2 ^ (k + 2) := by
      calc (4 : ℝ) = 2 ^ 2 := by norm_num
        _ ≤ 2 ^ (k + 2) := pow_le_pow_right₀ (by norm_num) (by omega)
    show _ ≤ (2 ^ (format F).mantissaBits - 1) * 2 ^ (format F).maxExponent
    have : (format F).mantissaBits = k + 2 := hk
    rw [this]
    nlinarith
  have hcfin : ROps.IsFinite (magicConstant F) ∧
      toReal (magicConstant F) = 3 * 2 ^ k := by
    have hy : Rounding.IsBinaryFloat (precision F) (emin F)
        (toReal (twoPow F ((precision F : ℤ) - 1)) + toReal (twoPow F ((precision F : ℤ) - 2))) := by
      rw [hv1, hv2, show 2 * (2 : ℝ) ^ k + 2 ^ k = ((3 : ℤ) : ℝ) * 2 ^ (k : ℤ) by
        push_cast; rw [zpow_natCast]; ring]
      refine Rounding.isBinaryFloat_int_mul_two_zpow ?_ (by omega)
      rw [hk]
      have : (3 : ℤ) < 2 ^ (k + 2) := by
        have : (2 : ℤ) ^ (k + 2) = 4 * 2 ^ k := by ring
        have : (1 : ℤ) ≤ 2 ^ k := one_le_pow₀ (by norm_num)
        omega
      simpa using this
    have := toReal_add_of_isBinaryFloat (isFinite_twoPow hin1) (isFinite_twoPow hin2) hy (by
      rw [hv1, hv2]
      have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
      rw [abs_of_nonneg (by positivity)]
      linarith)
    rw [hv1, hv2] at this
    have hc : magicConstant F = twoPow F ((precision F : ℤ) - 1) + twoPow F ((precision F : ℤ) - 2) :=
      rfl
    exact ⟨hc ▸ this.1, by rw [hc, this.2]; ring⟩
  obtain ⟨hcf, hcv⟩ := hcfin
  -- `s = x + c` rounds to an integer
  have hxb := abs_le.1 hrange
  have hsf : ROps.IsFinite (x + magicConstant F) := by
    refine isFinite_add_of_abs_le hx hcf ?_
    rw [hcv, abs_of_nonneg (by linarith)]
    have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
    linarith
  have hn := isNearestFloat_add hsf
  rw [hcv] at hn
  rw [hk] at hn
  obtain ⟨n, hn1, hn2, hn3, hn4, hn5⟩ := hn.magic_round (le_of_lt hem) hrange
  -- `s - c` is exact (Sterbenz)
  have hst := sterbenz hsf hcf (by rw [hcv]; linarith [pow_succ (2 : ℝ) k]) (by
    rw [hcv]; have : (2 : ℝ) ^ (k + 2) = 4 * 2 ^ k := by ring
    linarith)
  refine ⟨hst.1, n, ?_, ?_, hn5⟩
  · show toReal (x + magicConstant F - magicConstant F) = n
    rw [hst.2, hcv, hn1]
  · rw [hP, show (k : ℤ) + 2 - 2 = ((k : ℕ) : ℤ) by ring, zpow_natCast]; exact hn2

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
