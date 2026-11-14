module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.StandardModel

@[expose] public section

/-!
# The binary grid

The values of `F` are the floats of the pure-ℝ grid `NumLean.Rounding.IsBinaryFloat`
(`Mathlib/Rounding/BinaryFormat.lean`) with `p = precision F` significand bits and smallest exponent
`emin F`, and `+`, `-`, `*` return a nearest float of the exact result, ties in any way
(`isNearestFloat_add`, …). Every exactness proof (Sterbenz, Fast2Sum, TwoSum, TwoProduct,
magic-number rounding) is a statement about `IsNearestFloat` and is transported to `F` by these
theorems. Overflow is the finiteness hypothesis: the grid has no upper exponent bound, the largest
finite value of `F` is `maxFinite F`.

The converse, `toReal_add_of_isBinaryFloat` (and `sub`, `mul`): if the exact result is a float of
the grid that does not exceed `maxFinite F` in magnitude, the operation returns it exactly and
finitely.

## Hypotheses of the exactness lemmas

The exactness lemmas (`Exact.lean`, `ErrorFree.lean`, `DoubleDouble/`) state their hypotheses in one
style.
* Hypotheses are on exact values `toReal x` and on finiteness (`ROps.IsFinite x`), never on unpacked
  records. The constants are named abbrevs: `precision F`, `emin F`, `maxFinite F`, `minNormal F`,
  `unitRoundoff F`, `exactProductBound F`, `DoubleDouble.productBound F`.
* No overflow is `|exact| ≤ maxFinite F` (`toReal_add_of_isBinaryFloat`, `isFinite_add_of_abs_le`),
  or a stated margin: `2 |a|, 2 |b| ≤ maxFinite F` for `twoSum_spec`,
  `2 (|x.hi| + |y.hi|) ≤ maxFinite F` for `DoubleDouble.add_spec`.
* An underflow hypothesis appears only where the classical proof needs one: `minNormal F ≤ |…|` or a
  zero value (or `0 ≤ k`) for `toReal_scaleB`; `exactProductBound F ≤ |a b|` or `a b = 0` for
  `twoProd_spec`; `DoubleDouble.productBound F ≤ |…|` or zero for `DoubleDouble.mulF_spec` and
  `DoubleDouble.mul_spec`.
* Underflow-tolerant results carry no underflow hypothesis: `sterbenz`, `fastTwoSum_spec`,
  `twoSum_spec`, `DoubleDouble.add_spec`.
* Format conditions are explicit hypotheses: `3 ≤ precision F` (`DoubleDouble.add_spec`,
  `DoubleDouble.mul_spec`), `TwoPowInRange F k` (`toReal_scaleB`).
* Statements name their results with `let` (`let s := (twoSum a b).1`, `let u := unitRoundoff F`).
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The number `p` of significand bits of `F` (`53` for `Float64`, `24` for `Float32`). -/
abbrev precision (F : Type) [ROps F] [IEEEBinary F] : ℕ := (format F).mantissaBits

/-- The smallest exponent `emin` of `F`: its floats are `M · 2^e` with `e ≥ emin`
(`-1074` for `Float64`, `-149` for `Float32`). -/
abbrev emin (F : Type) [ROps F] [IEEEBinary F] : ℤ := (format F).minExponent

/-- The largest finite value of `F`, `(2^p - 1) · 2^maxExponent`. -/
noncomputable abbrev maxFinite (F : Type) [ROps F] [IEEEBinary F] : ℝ := (format F).maxFinite

/-- The precision is at least `1`. -/
theorem one_le_precision (F : Type) [ROps F] [IEEEBinary F] : 1 ≤ precision F := by
  have := Float.Model.Format.two_le_mantissaBits (format F)
  show 1 ≤ (format F).mantissaBits
  omega

/-- The precision is at least `2`. -/
theorem two_le_precision (F : Type) [ROps F] [IEEEBinary F] : 2 ≤ precision F :=
  Float.Model.Format.two_le_mantissaBits (format F)

/-- `u = 2^(-p)`. -/
theorem unitRoundoff_eq_zpow : unitRoundoff F = 2 ^ (-(precision F : ℤ)) := by
  rw [unitRoundoff_eq]; rfl

/-- `u ≤ 2^(-k)` for `k ≤ p`. -/
theorem unitRoundoff_le_two_zpow_neg {k : ℕ} (h : k ≤ precision F) :
    unitRoundoff F ≤ 2 ^ (-(k : ℤ)) := by
  rw [unitRoundoff_eq_zpow]
  exact zpow_le_zpow_right₀ (by norm_num) (by omega)

/-- `u ≤ 1/4`. -/
theorem unitRoundoff_le_one_div_four : unitRoundoff F ≤ 1 / 4 := by
  have := unitRoundoff_le_two_zpow_neg (F := F) (k := 2) (two_le_precision F)
  norm_num at this ⊢
  simpa using this

/-- `u ≤ 1/8` once the precision is at least `3`. -/
theorem unitRoundoff_le_one_div_eight (h : 3 ≤ precision F) : unitRoundoff F ≤ 1 / 8 := by
  have := unitRoundoff_le_two_zpow_neg (F := F) (k := 3) h
  norm_num at this ⊢
  simpa using this

/-- `maxFinite F` is nonnegative. -/
theorem maxFinite_nonneg : 0 ≤ maxFinite F := by
  have : (1 : ℝ) ≤ 2 ^ (format F).mantissaBits := one_le_pow₀ (by norm_num)
  exact mul_nonneg (by linarith) (zpow_pos (by norm_num) _).le

/-- Every float of `F` is at most `maxFinite F` in magnitude (`NaN` and `±∞` read as `0`). -/
theorem abs_toReal_le_maxFinite (x : F) : |toReal x| ≤ maxFinite F := by
  have hmax := maxFinite_nonneg (F := F)
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  rw [toReal_def]
  cases hu : unpack x with
  | notANumber => simpa [UnpackedFloat.toReal] using hmax
  | infinity s => simpa [UnpackedFloat.toReal] using hmax
  | zero s => simpa [UnpackedFloat.toReal] using hmax
  | finite s m e hm =>
    have hc := unpack_isCanonical x
    rw [hu] at hc
    have hfit := fitsExponentRange_of_unpack_eq_finite (format F) b (hb ▸ hu)
    rw [fitsExponentRange_iff] at hfit
    have hm' : (m : ℝ) ≤ 2 ^ (format F).mantissaBits - 1 := by
      have : m + 1 ≤ 2 ^ (format F).mantissaBits := hc.2.1
      have : ((m + 1 : ℕ) : ℝ) ≤ ((2 ^ (format F).mantissaBits : ℕ) : ℝ) := by exact_mod_cast this
      push_cast at this
      linarith
    have he : (2 : ℝ) ^ e ≤ 2 ^ (format F).maxExponent := zpow_le_zpow_right₀ (by norm_num) hfit
    simp only [UnpackedFloat.toReal, abs_mul, Sign.abs_toReal, one_mul, Nat.abs_cast,
      abs_of_pos (zpow_pos (by norm_num : (0 : ℝ) < 2) e)]
    exact mul_le_mul hm' he (zpow_pos (by norm_num) _).le (by linarith)

/-- The exact value of every `x : F` is a float of the binary grid of `F`. -/
theorem isBinaryFloat_toReal (x : F) :
    Rounding.IsBinaryFloat (precision F) (emin F) (toReal x) := by
  rw [toReal_def]
  exact UnpackedFloat.isBinaryFloat_toReal (unpack_isCanonical x)

/-- A finite result `x` of an operation with model result `r`: if the result is not larger than
`maxFinite`, packing does not overflow, so `x` is finite and has the value of `r`. -/
theorem toReal_of_unpack_pack_of_abs_le {x : F} {r : UnpackedFloat}
    (hr : IsCanonical (format F) r) (hrf : r.IsFinite)
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r))
    (h : |r.toReal| ≤ maxFinite F) : ROps.IsFinite x ∧ toReal x = r.toReal := by
  have e := unpack_pack_of_abs_toReal_le hr hrf h
  rw [e] at hx
  exact ⟨(isFinite_iff x).2 (hx ▸ hrf), by rw [toReal_def, hx]⟩

/-- A finite exact result `r` whose rounding is the nearest float to `y`, where `y` is a float of
the grid not above `maxFinite`, is computed exactly: `x` is finite with the value `y`. -/
theorem toReal_of_unpack_pack_of_isBinaryFloat {x : F} {r : UnpackedFloat} {y : ℝ}
    (hr : IsCanonical (format F) r) (hrf : r.IsFinite)
    (hx : unpack x = UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) r))
    (hn : Rounding.IsNearestFloat (precision F) (emin F) y r.toReal)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) y) (hbd : |y| ≤ maxFinite F) :
    ROps.IsFinite x ∧ toReal x = y := by
  have hr' := hn.eq_of_isBinaryFloat hy
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack_of_abs_le hr hrf hx (by rw [hr']; exact hbd)
  exact ⟨hf, he.trans hr'⟩

theorem isNearestFloat_add {a b : F} (h : ROps.IsFinite (a + b)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a + toReal b) (toReal (a + b)) := by
  have hc := add_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_add a b) h
  rw [he, toReal_def a, toReal_def b]
  exact isNearestFloat_toReal_add _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isNearestFloat_sub {a b : F} (h : ROps.IsFinite (a - b)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a - toReal b) (toReal (a - b)) := by
  have hc := sub_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_sub a b) h
  rw [he, toReal_def a, toReal_def b]
  exact isNearestFloat_toReal_sub _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

theorem isNearestFloat_mul {a b : F} (h : ROps.IsFinite (a * b)) :
    Rounding.IsNearestFloat (precision F) (emin F) (toReal a * toReal b) (toReal (a * b)) := by
  have hc := mul_isCanonical (spec := format F) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  obtain ⟨hf, he⟩ := toReal_of_unpack_pack hc (unpack_mul a b) h
  rw [he, toReal_def a, toReal_def b]
  exact isNearestFloat_toReal_mul _ _ (unpack_isCanonical a) (unpack_isCanonical b) hf

/-- The sum of two finite floats whose exact sum is a float of the grid, not above `maxFinite`
in magnitude, is computed exactly. -/
theorem toReal_add_of_isBinaryFloat {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a + toReal b))
    (hbd : |toReal a + toReal b| ≤ maxFinite F) :
    ROps.IsFinite (a + b) ∧ toReal (a + b) = toReal a + toReal b := by
  have ca := unpack_isCanonical a
  have cb := unpack_isCanonical b
  have hrf := isFinite_add_of_isFinite (spec := format F) _ _ ((isFinite_iff a).1 ha) ((isFinite_iff b).1 hb)
  exact toReal_of_unpack_pack_of_isBinaryFloat (add_isCanonical (spec := format F) _ _ ca cb) hrf
    (unpack_add a b) (isNearestFloat_toReal_add _ _ ca cb hrf) hy hbd

/-- The difference of two finite floats whose exact difference is a float of the grid, not above
`maxFinite` in magnitude, is computed exactly. -/
theorem toReal_sub_of_isBinaryFloat {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a - toReal b))
    (hbd : |toReal a - toReal b| ≤ maxFinite F) :
    ROps.IsFinite (a - b) ∧ toReal (a - b) = toReal a - toReal b := by
  have ca := unpack_isCanonical a
  have cb := unpack_isCanonical b
  have hrf := isFinite_sub_of_isFinite (spec := format F) _ _ ((isFinite_iff a).1 ha) ((isFinite_iff b).1 hb)
  exact toReal_of_unpack_pack_of_isBinaryFloat (sub_isCanonical (spec := format F) _ _ ca cb) hrf
    (unpack_sub a b) (isNearestFloat_toReal_sub _ _ ca cb hrf) hy hbd

/-- The product of two finite floats whose exact product is a float of the grid, not above
`maxFinite` in magnitude, is computed exactly. -/
theorem toReal_mul_of_isBinaryFloat {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (hy : Rounding.IsBinaryFloat (precision F) (emin F) (toReal a * toReal b))
    (hbd : |toReal a * toReal b| ≤ maxFinite F) :
    ROps.IsFinite (a * b) ∧ toReal (a * b) = toReal a * toReal b := by
  have ca := unpack_isCanonical a
  have cb := unpack_isCanonical b
  have hrf := isFinite_mul_of_isFinite (spec := format F) _ _ ((isFinite_iff a).1 ha) ((isFinite_iff b).1 hb)
  exact toReal_of_unpack_pack_of_isBinaryFloat (mul_isCanonical (spec := format F) _ _ ca cb) hrf
    (unpack_mul a b) (isNearestFloat_toReal_mul _ _ ca cb hrf) hy hbd

end IEEEBinary

end NumLean
