module

public import NumLean.Data.Scalars.IEEE.Binary
@[expose] public section

/-!
# Exactness lemmas on the IEEE binary layer

Statements of the form "this operation is exact under these hypotheses", generic in
`[ROps F] [IEEEBinary F]`, proved from the grid vocabulary of `Mathlib/Rounding/BinaryFormat.lean`
and the transport of `Binary.lean` (`toReal_mul_of_isBinaryFloat`, …). The hypotheses are on
`toReal` values and on finiteness (plan rule 3): no overflow is `|exact| ≤ maxFinite F`, no loss to
the subnormals is `minNormal F ≤ |exact|` (or a result that is zero).

## Scaling by a power of two

`scaleB x k` is `x * 2^k`, with `2^k` the constant `twoPow F k` (`Binary.lean`). `toReal_scaleB`: it
is exact when `2^k` is a finite float (`TwoPowInRange F k`), the exact result does not exceed
`maxFinite F`, and either `k ≥ 0` (scaling up cannot lose bits), or `x` is zero, or the result is a
normal number (`minNormal F ≤ |toReal x * 2^k|`, so that no significant bit is shifted below
`2^emin`).
-/

namespace NumLean.IEEEBinary

variable {F : Type} [ROps F] [IEEEBinary F]

/-- The smallest positive normal number of `F`, `2^(emin + p - 1)` (`2⁻¹⁰²² ` for `Float`). Below
it the floats are subnormal and the grid stops being relative. -/
noncomputable abbrev minNormal (F : Type) [ROps F] [IEEEBinary F] : ℝ := 2 ^ (emin F + precision F - 1)

/-- `x * 2^k`, with the constant `twoPow F k`. Exact under the hypotheses of `toReal_scaleB`. -/
def scaleB (x : F) (k : ℤ) : F := x * twoPow F k

/-- **Exact scaling by `2^k`.** For a finite `x` and an exponent with `2^k` a finite float, the
product `x * 2^k` is finite and has the value `toReal x * 2^k` provided there is no overflow
(`|toReal x * 2^k| ≤ maxFinite F`) and no loss to the subnormals: `k ≥ 0`, or `x = 0`, or the result
is normal. -/
theorem toReal_scaleB {x : F} {k : ℤ} (hx : ROps.IsFinite x) (hk : TwoPowInRange F k)
    (hover : |toReal x * 2 ^ k| ≤ maxFinite F)
    (hunder : 0 ≤ k ∨ toReal x = 0 ∨ minNormal F ≤ |toReal x * 2 ^ k|) :
    ROps.IsFinite (scaleB x k) ∧ toReal (scaleB x k) = toReal x * 2 ^ k := by
  have hgrid : Rounding.IsBinaryFloat (precision F) (emin F) (toReal x * 2 ^ k) := by
    rcases hunder with h | h | h
    · exact (isBinaryFloat_toReal x).mul_two_zpow h
    · rw [h, zero_mul]; exact Rounding.isBinaryFloat_zero
    · exact (isBinaryFloat_toReal x).mul_two_zpow_of_le_abs h
  have := toReal_mul_of_isBinaryFloat hx (isFinite_twoPow hk) (by rwa [toReal_twoPow hk])
    (by rwa [toReal_twoPow hk])
  rwa [toReal_twoPow hk] at this

end NumLean.IEEEBinary
