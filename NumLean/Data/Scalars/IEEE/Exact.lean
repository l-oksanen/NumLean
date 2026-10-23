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

open Float.Model Float.Model.UnpackedFloat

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

/-! ## Sterbenz -/

/-- Every float of `F` is at most `maxFinite F` in magnitude (`NaN` and `±∞` read as `0`). -/
theorem abs_toReal_le_maxFinite (x : F) : |toReal x| ≤ maxFinite F := by
  have hp := Format.two_le_mantissaBits (format F)
  have hmax : 0 ≤ maxFinite F := by
    have : (1 : ℝ) ≤ 2 ^ (format F).mantissaBits := one_le_pow₀ (by norm_num)
    exact mul_nonneg (by linarith) (zpow_pos (by norm_num) _).le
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

/-- **Sterbenz lemma.** If `a` and `b` are finite and `b / 2 ≤ a ≤ 2 b`, then `a - b` is computed
exactly: `toReal (a - b) = toReal a - toReal b`. No hypothesis on the exponent range: it holds
with subnormals too, because the difference is again a float of the grid
(`IsBinaryFloat.sub_of_sterbenz`) and it is smaller than `b`, so it cannot overflow. -/
theorem sterbenz {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (h1 : toReal b / 2 ≤ toReal a) (h2 : toReal a ≤ 2 * toReal b) :
    ROps.IsFinite (a - b) ∧ toReal (a - b) = toReal a - toReal b := by
  have hb0 : 0 ≤ toReal b := by linarith
  have hbd : |toReal a - toReal b| ≤ maxFinite F := by
    refine le_trans ?_ (le_trans (le_abs_self (toReal b)) (abs_toReal_le_maxFinite b))
    rw [abs_le]; constructor <;> linarith
  exact toReal_sub_of_isBinaryFloat ha hb
    ((isBinaryFloat_toReal a).sub_of_sterbenz (isBinaryFloat_toReal b) h1 h2) hbd

end NumLean.IEEEBinary
