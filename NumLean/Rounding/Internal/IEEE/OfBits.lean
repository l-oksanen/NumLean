/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Model.Pack
public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.Float64
public import NumLean.Rounding.Internal.Float32
@[expose] public section

/-!
# The exact value of a bit pattern

`bitsValue spec b` is the rational read off the fields of a bit pattern `b` of the format `spec`:
the sign bit `s`, the exponent field `E` (`eb` bits) and the mantissa field `m` (`p - 1` bits);
`(-1)^s · m · 2^(1 - bias - (p-1))` when `E = 0` (zero and subnormals),
`(-1)^s · (2^(p-1) + m) · 2^(E - bias - (p-1))` when `0 < E < 2^eb - 1`, and `0` when
`E = 2^eb - 1` (`∞`, `NaN`: the `toReal` of a non-finite value is `0`).

* `toReal_unpack`: the exact value of core's `UnpackedFloat.unpack spec b` is `bitsValue spec b`.
* `IEEEBinary.toReal_ofBits`: generic in the format, `toReal (ofBits b) = bitsValue (format F) b`
  for every `IEEEBinary` type, in particular `toReal (Float.ofBits b)` and `Float32.ofBits`.
* `IEEEBinary.toRat`: the exact rational value of any `IEEEBinary` float (`0` at `NaN`, `±∞`), the
  bit-pattern reader applied to the packed unpacked float; `IEEEBinary.cast_toRat`:
  `(toRat x : ℝ) = toReal x` with no finiteness hypothesis. Slow (rational arithmetic): tests and
  cold paths only.
* `bitsValue64 : UInt64 → ℚ`, `bitsValue32 : UInt32 → ℚ`: the same value for `.binary64`/`.binary32`
  from the integer `b.toNat` (sign `b / 2^63`, exponent `b / 2^52 % 2^11`, mantissa `b % 2^52`),
  as one would write it for a coefficient given by its bits (`bitsValue_eq_toNat` reads `bitsValue`
  of any format off `b.toNat`; `bitsValue_binary64`/`_binary32` instantiate it); `Float64.Lemmas.toReal_ofBits`
  and `Float32.Lemmas.toReal_ofBits` close the trust gap: `toReal (Float.ofBits b) = bitsValue64 b`.

It serves the `IEEEBinary` layer, `Internal/IEEE/Binary.lean`.
-/

namespace Float.Model.UnpackedFloat

open Float.Model

variable {spec : Format}

/-- The rational value of the bit pattern `b` of the format `spec`, read off its sign, exponent
and mantissa fields (`0` for `∞` and `NaN`). -/
def bitsValue (spec : Format) (b : BitVec spec.numBits) : ℚ :=
  let s := (unpackSign b).toNat
  let E := (unpackExponent b).toNat
  let m := (unpackMantissa b).toNat
  let mag : ℚ :=
    if E = 2 ^ spec.exponentBits - 1 then 0
    else if E = 0 then
      m * 2 ^ (1 - (spec.exponentBias : ℤ) - spec.mantissaBitsWithoutImplicit)
    else
      (2 ^ spec.mantissaBitsWithoutImplicit + m) *
        2 ^ ((E : ℤ) - spec.exponentBias - spec.mantissaBitsWithoutImplicit)
  (-1) ^ s * mag

theorem bitsValue_of_exponent_eq_max (b : BitVec spec.numBits)
    (h : (unpackExponent b).toNat = 2 ^ spec.exponentBits - 1) : bitsValue spec b = 0 := by
  unfold bitsValue
  simp only [h, ite_true, mul_zero]

theorem bitsValue_of_exponent_eq_zero (b : BitVec spec.numBits)
    (h1 : ¬ (unpackExponent b).toNat = 2 ^ spec.exponentBits - 1)
    (h0 : (unpackExponent b).toNat = 0) :
    bitsValue spec b = (-1) ^ (unpackSign b).toNat * ((unpackMantissa b).toNat *
      2 ^ (1 - (spec.exponentBias : ℤ) - spec.mantissaBitsWithoutImplicit)) := by
  unfold bitsValue
  simp only []
  split_ifs
  rfl

theorem bitsValue_of_exponent_normal (b : BitVec spec.numBits)
    (h1 : ¬ (unpackExponent b).toNat = 2 ^ spec.exponentBits - 1)
    (h0 : ¬ (unpackExponent b).toNat = 0) :
    bitsValue spec b = (-1) ^ (unpackSign b).toNat * ((2 ^ spec.mantissaBitsWithoutImplicit +
      (unpackMantissa b).toNat) *
      2 ^ (((unpackExponent b).toNat : ℤ) - spec.exponentBias - spec.mantissaBitsWithoutImplicit)) := by
  unfold bitsValue
  simp only []
  split_ifs
  rfl

/-- `bitsValue` read off the integer `b.toNat`: the sign is `b / 2^(mb + eb)`, the exponent field
`b / 2^mb % 2^eb`, the mantissa field `b % 2^mb` (`mb` mantissa bits without the implicit one, `eb`
exponent bits). -/
theorem bitsValue_eq_toNat (spec : Format) (b : BitVec spec.numBits) :
    let mb := spec.mantissaBitsWithoutImplicit
    let eb := spec.exponentBits
    let s := b.toNat / 2 ^ (mb + eb)
    let E := b.toNat / 2 ^ mb % 2 ^ eb
    let m := b.toNat % 2 ^ mb
    bitsValue spec b = (-1) ^ s * (if E = 2 ^ eb - 1 then 0
      else if E = 0 then (m : ℚ) * 2 ^ (1 - (spec.exponentBias : ℤ) - mb)
      else (2 ^ mb + m) * 2 ^ ((E : ℤ) - spec.exponentBias - mb)) := by
  dsimp only
  have hs : b.toNat / 2 ^ (spec.mantissaBitsWithoutImplicit + spec.exponentBits) % 2 ^ 1 =
      b.toNat / 2 ^ (spec.mantissaBitsWithoutImplicit + spec.exponentBits) :=
    Nat.mod_eq_of_lt (Nat.div_lt_of_lt_mul (by
      rw [← pow_add]; convert b.isLt using 2; unfold Format.numBits; omega))
  unfold bitsValue
  simp only [unpackSign, unpackExponent, unpackMantissa, BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow, Nat.pow_zero, Nat.div_one, hs]

theorem sign_toReal_ofBitVec (v : BitVec 1) :
    (Sign.ofBitVec v).toReal = (-1 : ℝ) ^ v.toNat := by
  have h : v.toNat = 0 ∨ v.toNat = 1 := by have := v.isLt; omega
  rcases h with h | h
  · have : v = 0#1 := BitVec.eq_of_toNat_eq (by simpa using h)
    subst this
    simp [Sign.ofBitVec, Sign.toReal]
  · have : v ≠ 0#1 := by
      intro hv; subst hv; simp at h
    simp [Sign.ofBitVec, this, h, Sign.toReal]

/-- **The exact value of `unpack`** is the rational read off the fields. -/
theorem toReal_unpack (spec : Format) (b : BitVec spec.numBits) :
    (UnpackedFloat.unpack spec b).toReal = (bitsValue spec b : ℝ) := by
  have hneg : unpackExponent b = -1#spec.exponentBits ↔
      (unpackExponent b).toNat = 2 ^ spec.exponentBits - 1 := by
    rw [BitVec.neg_one_eq_allOnes]
    constructor
    · intro h; rw [h, BitVec.toNat_allOnes]
    · intro h; apply BitVec.eq_of_toNat_eq; rw [h, BitVec.toNat_allOnes]
  have hzero : unpackExponent b = 0#spec.exponentBits ↔ (unpackExponent b).toNat = 0 := by
    constructor
    · intro h; rw [h]; simp
    · intro h; apply BitVec.eq_of_toNat_eq; simpa using h
  have hsign := sign_toReal_ofBitVec (unpackSign b)
  unfold UnpackedFloat.unpack
  simp only []
  split_ifs with ha hb hc hd
  · -- infinity
    have h1' := hneg.1 ha
    simp [UnpackedFloat.toReal, bitsValue_of_exponent_eq_max b h1']
  · -- NaN
    have h1' := hneg.1 ha
    simp [UnpackedFloat.toReal, bitsValue_of_exponent_eq_max b h1']
  · -- zero
    have h0' := hzero.1 hc
    have hm : (unpackMantissa b).toNat = 0 := by rw [hd]; simp
    have h1' : ¬ (unpackExponent b).toNat = 2 ^ spec.exponentBits - 1 := fun h => ha (hneg.2 h)
    rw [bitsValue_of_exponent_eq_zero b h1' h0', hm]
    simp [UnpackedFloat.toReal]
  · -- subnormal
    have h0' := hzero.1 hc
    have h1' : ¬ (unpackExponent b).toNat = 2 ^ spec.exponentBits - 1 := fun h => ha (hneg.2 h)
    rw [bitsValue_of_exponent_eq_zero b h1' h0']
    simp only [UnpackedFloat.toReal]
    push_cast
    rw [hsign, h0']
    have : ((0 : ℕ) : ℤ) - ((spec.exponentBias : ℤ) + spec.mantissaBitsWithoutImplicit) + 1 =
        1 - spec.exponentBias - spec.mantissaBitsWithoutImplicit := by push_cast; ring
    rw [this]
    ring
  · -- normal
    have h1' : ¬ (unpackExponent b).toNat = 2 ^ spec.exponentBits - 1 := fun h => ha (hneg.2 h)
    have h0' : ¬ (unpackExponent b).toNat = 0 := fun h => hc (hzero.2 h)
    rw [bitsValue_of_exponent_normal b h1' h0']
    simp only [UnpackedFloat.toReal]
    push_cast
    rw [hsign, toNat_one_append]
    push_cast
    ring_nf

end Float.Model.UnpackedFloat

namespace NumLean

open Float.Model Float.Model.UnpackedFloat

section Ofbits

variable {F : Type} [ROps F] [IEEEBinary F]

/-- **The exact value of `ofBits`**, generic in the format: for every `IEEEBinary` type, the value of
the float with the bit pattern `b` is the rational read off the sign, exponent and mantissa fields
(`0` for `∞` and `NaN`). -/
theorem IEEEBinary.toReal_ofBits
    (b : BitVec (IEEEBinary.format F).numBits) :
    toReal (IEEEBinary.ofBits b : F) = (bitsValue (IEEEBinary.format F) b : ℝ) := by
  rw [IEEEBinary.toReal_def, IEEEBinary.unpack_ofBits, toReal_unpack]

/-- The exact rational value of `x`; `0` for NaN and `±∞`, like `toReal`. It is the value of the bit
pattern read back from the unpacked float, so no new decoder: about 13 µs per conversion, interpreted
(one rational addition). It is for tests and cold paths only. -/
def IEEEBinary.toRat (x : F) : ℚ :=
  UnpackedFloat.bitsValue (IEEEBinary.format F)
    (UnpackedFloat.pack (IEEEBinary.format F) (IEEEBinary.unpack x))

/-- `toRat` is `toReal` through the cast `ℚ → ℝ`, for every `x`, finite or not. -/
theorem IEEEBinary.cast_toRat (x : F) :
    ((IEEEBinary.toRat x : ℚ) : ℝ) = toReal x := by
  rw [toRat, ← UnpackedFloat.toReal_unpack, IEEEBinary.unpack_pack_unpack, IEEEBinary.toReal_def]

end Ofbits

/-- The value of a `binary64` bit pattern from its integer: sign `b / 2^63`, exponent field
`b / 2^52 % 2^11`, mantissa field `b % 2^52`. Zero and subnormals (`E = 0`) are `m · 2^(-1074)`,
normal numbers (`0 < E < 2047`) are `(2^52 + m) · 2^(E - 1075)`, and `∞`, `NaN` (`E = 2047`) read
as `0`. -/
def bitsValue64 (b : UInt64) : ℚ :=
  let s : ℕ := b.toNat / 2 ^ 63
  let E : ℕ := b.toNat / 2 ^ 52 % 2 ^ 11
  let m : ℕ := b.toNat % 2 ^ 52
  (-1 : ℚ) ^ s * (if E = 2047 then 0
    else if E = 0 then (m : ℚ) * (2 : ℚ) ^ (-1074 : ℤ)
    else ((2 : ℚ) ^ 52 + m) * (2 : ℚ) ^ ((E : ℤ) - 1075))

/-- As `bitsValue64` for `binary32`: sign `b / 2^31`, exponent `b / 2^23 % 2^8`, mantissa `b % 2^23`. -/
def bitsValue32 (b : UInt32) : ℚ :=
  let s : ℕ := b.toNat / 2 ^ 31
  let E : ℕ := b.toNat / 2 ^ 23 % 2 ^ 8
  let m : ℕ := b.toNat % 2 ^ 23
  (-1 : ℚ) ^ s * (if E = 255 then 0
    else if E = 0 then (m : ℚ) * (2 : ℚ) ^ (-149 : ℤ)
    else ((2 : ℚ) ^ 23 + m) * (2 : ℚ) ^ ((E : ℤ) - 150))

theorem bitsValue_binary64 (b : UInt64) : bitsValue Format.binary64 b.toBitVec = bitsValue64 b := by
  rw [bitsValue_eq_toNat]
  have h4 : (2 : ℕ) ^ Format.binary64.exponentBits - 1 = 2047 := by decide
  have h3 : Format.binary64.exponentBias = 1023 := rfl
  simp only [UInt64.toNat_toBitVec, h3, h4, bitsValue64]
  split_ifs
  · rfl
  · congr 2
  · congr 2
    push_cast
    ring_nf

theorem bitsValue_binary32 (b : UInt32) : bitsValue Format.binary32 b.toBitVec = bitsValue32 b := by
  rw [bitsValue_eq_toNat]
  have h4 : (2 : ℕ) ^ Format.binary32.exponentBits - 1 = 255 := by decide
  have h3 : Format.binary32.exponentBias = 127 := rfl
  simp only [UInt32.toNat_toBitVec, h3, h4, bitsValue32]
  split_ifs
  · rfl
  · congr 2
  · congr 2
    push_cast
    ring_nf

/-- **`toReal (Float.ofBits b)` is `bitsValue64 b`**: the float with the bit pattern `b` has exactly
the rational value read off its sign, exponent and mantissa fields. -/
theorem Float64.Lemmas.toReal_ofBits (b : UInt64) : toReal (Float.ofBits b) = (bitsValue64 b : ℝ) := by
  have h := IEEEBinary.toReal_ofBits (F := Float64) b.toBitVec
  rw [show bitsValue (IEEEBinary.format Float64) b.toBitVec = bitsValue64 b from bitsValue_binary64 b] at h
  exact h

open NumLean.Float64.Lemmas

/-- As `Float64.Lemmas.toReal_ofBits` for `Float32`. -/
theorem Float32.Lemmas.toReal_ofBits (b : UInt32) : toReal (Float32.ofBits b) = (bitsValue32 b : ℝ) := by
  have h := IEEEBinary.toReal_ofBits (F := Float32) b.toBitVec
  rw [show bitsValue (IEEEBinary.format Float32) b.toBitVec = bitsValue32 b from bitsValue_binary32 b] at h
  exact h

open NumLean.Float32.Lemmas

end NumLean
