/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Grid

@[expose] public section

/-!
# Powers of two

`twoPow F k` is the float `2^k`, for every `k` that `TwoPowInRange F k` allows: from the smallest
subnormal `2^emin` to the largest power of two `2^(maxExponent + p - 1)`. It is built from its bit
pattern (`ofBits` of the packed unpacked float), so the same constant serves every format; it
generalizes the constants `two63` and `minSubnormal`.
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

section Range

variable (F)

/-- The exponents `k` for which `2^k` is a finite float of `F`: `emin F ≤ k` and
`k < maxExponent + p`. -/
def TwoPowInRange (k : ℤ) : Prop :=
  emin F ≤ k ∧ k < (format F).maxExponent + precision F

/-- The unpacked float `2^k`: the mantissa `2^(k - e)` at the exponent
`e = max (k - (p - 1)) emin`, which is canonical for `emin ≤ k`: a normal float
`2^(p-1) · 2^(k-(p-1))`, or a subnormal `2^(k-emin) · 2^emin`. -/
def twoPowUnpacked (spec : Format) (k : ℤ) : UnpackedFloat :=
  .finite .positive (2 ^ (k - max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent).toNat)
    (max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent) (Nat.two_pow_pos _)

/-- The float `2^k` (`k` in range, see `TwoPowInRange`). -/
def twoPow (k : ℤ) : F :=
  ofBits (UnpackedFloat.pack (format F) (twoPowUnpacked (format F) k))

end Range

theorem twoPowUnpacked_isCanonical {spec : Format} {k : ℤ} :
    IsCanonical spec (twoPowUnpacked spec k) := by
  have hp := Format.two_le_mantissaBits spec
  unfold twoPowUnpacked IsCanonical
  set e := max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent with he
  have h1 : k - (spec.mantissaBits - 1 : ℕ) ≤ e := le_max_left _ _
  have h2 : spec.minExponent ≤ e := le_max_right _ _
  refine ⟨h2, ?_, ?_⟩
  · refine Nat.pow_lt_pow_right (by norm_num) ?_
    omega
  · rcases max_choice (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent with h | h
    · left
      have : (k - e).toNat = spec.mantissaBits - 1 := by rw [he, h]; omega
      rw [this]
    · right; exact h

theorem fitsExponentRange_twoPowUnpacked {spec : Format} {k : ℤ}
    (hk' : k < spec.maxExponent + spec.mantissaBits) :
    FitsExponentRange spec
      (max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent) := by
  rw [fitsExponentRange_iff]
  have hp := Format.two_le_mantissaBits spec
  have := Format.minExponent_le_maxExponent spec
  refine max_le (by omega) this

theorem toReal_twoPowUnpacked {spec : Format} {k : ℤ} (hk : spec.minExponent ≤ k) :
    (twoPowUnpacked spec k).toReal = 2 ^ k := by
  have hp := Format.two_le_mantissaBits spec
  unfold twoPowUnpacked
  rw [toReal_finite_two_pow]
  congr 1
  have : spec.minExponent ≤ max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent := le_max_right _ _
  have h2 : k - (spec.mantissaBits - 1 : ℕ) ≤ max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent :=
    le_max_left _ _
  have := Int.toNat_of_nonneg (show 0 ≤ k - max (k - (spec.mantissaBits - 1 : ℕ)) spec.minExponent by
    omega)
  omega

theorem unpack_twoPow {k : ℤ} (hk : TwoPowInRange F k) :
    unpack (twoPow F k) = twoPowUnpacked (format F) k := by
  rw [twoPow, unpack_ofBits]
  exact unpack_pack_finite_of_fitsExponentRange twoPowUnpacked_isCanonical
    (fitsExponentRange_twoPowUnpacked hk.2)

/-- `2^k` is a finite float. -/
theorem isFinite_twoPow {k : ℤ} (hk : TwoPowInRange F k) : ROps.IsFinite (twoPow F k) := by
  rw [isFinite_iff, unpack_twoPow hk]
  trivial

/-- The exact value of `twoPow F k` is `2^k`. -/
theorem toReal_twoPow {k : ℤ} (hk : TwoPowInRange F k) : toReal (twoPow F k) = 2 ^ k := by
  rw [toReal_def, unpack_twoPow hk]
  exact toReal_twoPowUnpacked hk.1

end IEEEBinary

end NumLean
