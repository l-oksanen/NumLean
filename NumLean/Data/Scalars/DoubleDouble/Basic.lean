module

public import NumLean.Data.Scalars.IEEE.ErrorFree
@[expose] public section

/-!
# Double-double numbers

A double-double `x = ⟨hi, lo⟩` is an unevaluated sum of two floats, with exact value
`toReal hi + toReal lo`; it carries about twice the precision of `F`. The invariant
(`DoubleDouble.IsNormalized`) is the *double-word number* of Joldes–Muller–Popescu 2017: both
parts are finite and `hi` is a nearest float of `hi + lo` (ties any way). It implies
`|lo| ≤ u |hi|` for the unit roundoff `u` of `F`.

Generic in `[ROps F] [IEEEBinary F]`, so it holds for `Float64` and `Float32` alike. By plan rule 6
`DoubleDouble F` gets no `ROps`, law-class or notation instances; the operations are plain
functions. They are `@[inline]` (the Phase 1 generic-inline rule), so that at `Float64`/`Float32`
the pair is not allocated.

* `ofF a = ⟨a, 0⟩`.
* `normalize x`: Fast2Sum of the two parts (`normalize_spec`, and `normalize_spec_of_exponent_le`
  under the exponent condition).
-/

namespace NumLean

open IEEEBinary

/-- A double-double: the unevaluated sum `hi + lo`. -/
structure DoubleDouble (F : Type) where
  hi : F
  lo : F

namespace DoubleDouble

variable {F : Type} [ROps F] [IEEEBinary F]

/-- A float as a double-double. -/
@[inline] def ofF (a : F) : DoubleDouble F := ⟨a, 0⟩

/-- The exact value `hi + lo`. Protected, so that `toReal` in this namespace is `NumLean.toReal`. -/
protected noncomputable def toReal (x : DoubleDouble F) : ℝ := NumLean.toReal x.hi + NumLean.toReal x.lo

/-- Double-word number: finite parts, and `hi` is a nearest float of `hi + lo`. -/
def IsNormalized (x : DoubleDouble F) : Prop :=
  ROps.IsFinite x.hi ∧ ROps.IsFinite x.lo ∧
    Rounding.IsNearestFloat (precision F) (emin F) x.toReal (NumLean.toReal x.hi)

/-- Renormalization with Fast2Sum. Needs `|lo| ≤ |hi|` (`normalize_spec`). -/
@[inline] def normalize (x : DoubleDouble F) : DoubleDouble F :=
  let st := fastTwoSum x.hi x.lo
  ⟨st.1, st.2⟩

theorem toReal_ofF (a : F) : (ofF a).toReal = NumLean.toReal a := by
  simp [ofF, DoubleDouble.toReal, toReal_zero]

theorem isNormalized_ofF {a : F} (ha : ROps.IsFinite a) : (ofF a).IsNormalized := by
  refine ⟨ha, isFinite_zero, ?_⟩
  rw [toReal_ofF]
  exact Rounding.isNearestFloat_self (isBinaryFloat_toReal a)

theorem IsNormalized.abs_lo_le {x : DoubleDouble F} (h : x.IsNormalized) :
    |NumLean.toReal x.lo| ≤ unitRoundoff F * |NumLean.toReal x.hi| := by
  have hn : Rounding.IsNearestFloat (precision F) (emin F)
      (NumLean.toReal x.hi + NumLean.toReal x.lo) (NumLean.toReal x.hi) := h.2.2
  have := hn.abs_sub_add_le (one_le_precision F) (isBinaryFloat_toReal x.hi)
    (isBinaryFloat_toReal x.lo)
  rw [unitRoundoff_eq_zpow]
  simpa using this

/-- The low part of a normalized pair is at most half the spacing at `hi`: `|hi| < 2^(E+1)` gives
`|lo| ≤ 2^(E - p)` (`|lo| ≤ u |hi|` is the coarser `abs_lo_le`). -/
theorem IsNormalized.abs_lo_le_two_zpow {x : DoubleDouble F} (h : x.IsNormalized) {E : ℤ}
    (hE : |NumLean.toReal x.hi| < 2 ^ (E + 1)) :
    |NumLean.toReal x.lo| ≤ 2 ^ (E - (precision F : ℤ)) :=
  Rounding.IsNearestFloat.abs_le_two_zpow_of_abs_lt (one_le_precision F)
    (isBinaryFloat_toReal x.lo) h.2.2 hE

theorem normalize_spec {x : DoubleDouble F} (hhi : ROps.IsFinite x.hi) (hlo : ROps.IsFinite x.lo)
    (hord : |NumLean.toReal x.lo| ≤ |NumLean.toReal x.hi|) (hover : |x.toReal| ≤ maxFinite F) :
    (normalize x).IsNormalized ∧ (normalize x).toReal = x.toReal := by
  obtain ⟨hs, ht, hv, -⟩ := fastTwoSum_spec hhi hlo hord hover
  refine ⟨⟨hs, ht, ?_⟩, hv⟩
  have hn := isNearestFloat_add hs
  have hv' : (normalize x).toReal = x.toReal := hv
  show Rounding.IsNearestFloat _ _ (normalize x).toReal (toReal (x.hi + x.lo))
  rw [hv']
  exact hn

/-- `normalize_spec` under the exponent condition of Fast2Sum instead of `|lo| ≤ |hi|`: `hi = 0`, or
`2^E ≤ |hi|` and `|lo| < 2^(E+1)` for some `E` (`fastTwoSum_spec_of_exponent_le`). -/
theorem normalize_spec_of_exponent_le {x : DoubleDouble F} (hhi : ROps.IsFinite x.hi)
    (hlo : ROps.IsFinite x.lo)
    (hexp : NumLean.toReal x.hi = 0 ∨
      ∃ E : ℤ, (2 : ℝ) ^ E ≤ |NumLean.toReal x.hi| ∧ |NumLean.toReal x.lo| < 2 ^ (E + 1))
    (hover : |x.toReal| ≤ maxFinite F) :
    (normalize x).IsNormalized ∧ (normalize x).toReal = x.toReal := by
  obtain ⟨hs, ht, hv, -⟩ := fastTwoSum_spec_of_exponent_le hhi hlo hexp hover
  refine ⟨⟨hs, ht, ?_⟩, hv⟩
  have hn := isNearestFloat_add hs
  have hv' : (normalize x).toReal = x.toReal := hv
  show Rounding.IsNearestFloat _ _ (normalize x).toReal (toReal (x.hi + x.lo))
  rw [hv']
  exact hn

end DoubleDouble

end NumLean
