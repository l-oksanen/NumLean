/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Model.Floor
public import NumLean.Rounding.Internal.IEEE.Model.Fma
public import NumLean.Rounding.Internal.IEEE.Model.Pack
public import NumLean.Rounding.Internal.IEEE.Model.Compare
public import NumLean.Rounding.Internal.IEEE.Model.Sqrt
public import NumLean.Rounding.Scalar

@[expose] public section

/-!
# IEEE binary floats through core's model

`IEEEBinary F` says that the values of a scalar type `F` with `ROps F` are IEEE 754 binary floats of
a fixed `format`, read through Lean core's format-generic model `Float.Model.UnpackedFloat`: every
value unpacks to the unpacking of a bit pattern of the format, and every operation of `ROps` used by
the rounding laws, and the fused multiply-add `fma`, is `unpack ∘ pack ∘ UnpackedFloat.op` of the unpacked arguments. The fields are the
definitional facts that hold by `rfl` at `Float64` and `Float32`; every law about the rounding of the
operations (the standard model, the exact operations, the constants, the rounding family) is proved
once from them, in the namespace `NumLean.IEEEBinary`.

The exact value `toReal` of such a type is the generic instance `IEEEBinary.instToReal`.

It serves `Rounding/Instances.lean`: the instances of `Float64` and `Float32` are built from it.
-/

namespace NumLean

open Float.Model

/-- The values of `F` are IEEE 754 binary floats of the format `format`, read through Lean core's
model `Float.Model.UnpackedFloat` (round to nearest even). The fields are the definitional facts
(`rfl` at `Float64` and `Float32`) that the rounding laws are proved from once, in the namespace
`NumLean.IEEEBinary`. The fields are generic in `format`; no field is an algebraic identity. -/
class IEEEBinary (F : Type) [ROps F] where
  /-- The binary format of `F` (`.binary64` for `Float64`, `.binary32` for `Float32`). -/
  format : Format
  /-- The unpacked float of a value. -/
  unpack : F → UnpackedFloat
  /-- Every value is the unpacking of a bit pattern of the format, so it is canonical and survives
  `pack` and `unpack`, also with another sign. -/
  exists_unpack_eq (x : F) : ∃ b : BitVec format.numBits, unpack x = UnpackedFloat.unpack format b
  /-- `+` is the model's correctly rounded addition. -/
  unpack_add (a b : F) : unpack (a + b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.add format (unpack a) (unpack b)))
  /-- `-` is the model's correctly rounded subtraction. -/
  unpack_sub (a b : F) : unpack (a - b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.sub format (unpack a) (unpack b)))
  /-- `*` is the model's correctly rounded multiplication. -/
  unpack_mul (a b : F) : unpack (a * b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.mul format (unpack a) (unpack b)))
  /-- `ROps.fma` is the model's fused multiply-add: `a * b + c` rounded once. -/
  unpack_fma (a b c : F) : unpack (ROps.fma a b c) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format
        (UnpackedFloat.fma format (unpack a) (unpack b) (unpack c)))
  /-- `/` is the model's correctly rounded division. -/
  unpack_div (a b : F) : unpack (a / b) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.div format (unpack a) (unpack b)))
  /-- `ROps.sqrt` is the model's correctly rounded square root. -/
  unpack_sqrt (a : F) : unpack (ROps.sqrt a) =
    UnpackedFloat.unpack format (UnpackedFloat.pack format (UnpackedFloat.sqrt format (unpack a)))
  /-- Negation flips the sign of the unpacked float. -/
  unpack_neg (a : F) : unpack (-a) =
    UnpackedFloat.unpack format (UnpackedFloat.pack format (unpack a).neg)
  /-- `ROps.abs` clears the sign of the unpacked float. -/
  unpack_abs (a : F) : unpack (ROps.abs a) =
    UnpackedFloat.unpack format (UnpackedFloat.pack format (unpack a).abs)
  /-- `ROps.floor` is the model's `roundToIntegral` towards `-∞`. -/
  unpack_floor (x : F) : unpack (ROps.floor x) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.floorToIntegral format (unpack x)))
  /-- `ROps.ceil` is the model's `roundToIntegral` towards `+∞`. -/
  unpack_ceil (x : F) : unpack (ROps.ceil x) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.ceilToIntegral format (unpack x)))
  /-- `ROps.round` is the model's `roundToIntegral` to nearest, ties away from zero. -/
  unpack_round (x : F) : unpack (ROps.round x) =
    UnpackedFloat.unpack format
      (UnpackedFloat.pack format (UnpackedFloat.roundToIntegral format (unpack x)))
  /-- `ROps.floorInt` is the integer floor of the unpacked float. -/
  floorInt_eq (x : F) : ROps.floorInt x = (unpack x).floorInt
  /-- `ROps.isFinite` is the model's finiteness test. -/
  isFinite_eq (x : F) : ROps.isFinite x = (unpack x).isFinite
  /-- `ROps.isNaN` is the model's NaN test. -/
  isNaN_eq (x : F) : ROps.isNaN x = (unpack x).isNaN
  /-- `≤` is the model's IEEE comparison (false as soon as one side is NaN). -/
  le_iff (a b : F) : a ≤ b ↔ (unpack a).le (unpack b) = true
  /-- `<` is the model's IEEE comparison (false as soon as one side is NaN). -/
  lt_iff (a b : F) : a < b ↔ (unpack a).lt (unpack b) = true
  /-- `ROps.max` propagates a NaN second operand and otherwise picks the larger one by `<`. -/
  max_def (a b : F) : ROps.max a b = if ROps.isNaN b then b else if a < b then b else a
  /-- `ROps.min` propagates a NaN second operand and otherwise picks the smaller one by `<`. -/
  min_def (a b : F) : ROps.min a b = if ROps.isNaN b then b else if b < a then b else a
  /-- `0` is the positive zero. -/
  unpack_zero : unpack 0 = .zero .positive
  /-- `1` is `2 ^ (p - 1) * 2 ^ (1 - p)`, with `p = format.mantissaBits`. -/
  unpack_one : unpack 1 =
    .finite .positive (2 ^ (format.mantissaBits - 1)) (1 - format.mantissaBits)
      (Nat.two_pow_pos _)
  /-- `machinePrec` is the machine epsilon `2 ^ (1 - p) = 2 ^ (p - 1) * 2 ^ (2 - 2 p)`. -/
  unpack_machinePrec : unpack (ROps.machinePrec : F) =
    .finite .positive (2 ^ (format.mantissaBits - 1)) (2 - 2 * format.mantissaBits)
      (Nat.two_pow_pos _)
  /-- `minSubnormal` is the smallest positive subnormal `2 ^ format.minExponent`. -/
  unpack_minSubnormal : unpack (ROps.minSubnormal : F) =
    .finite .positive 1 format.minExponent Nat.one_pos
  /-- The exponent `0` fits the exponent range of the format (`fitsExponentRange_zero_iff`: true
  for `binary16/32/64/128`, not for every format), so integral values of the rounding family
  survive `pack`. -/
  fitsExponentRange_zero : UnpackedFloat.FitsExponentRange format 0
  /-- The float with the given bit pattern (`Float.ofBits`, `Float32.ofBits`). -/
  ofBits : BitVec format.numBits → F
  /-- `ofBits b` unpacks like the bit pattern `b`. -/
  unpack_ofBits (b : BitVec format.numBits) : unpack (ofBits b) = UnpackedFloat.unpack format b
  /-- The constant `2 ^ 63` that `ROps.cellIndex` compares with. -/
  two63 : F
  /-- `two63` is `2 ^ 63 = 2 ^ (p - 1) * 2 ^ (64 - p)`. -/
  unpack_two63 : unpack two63 =
    .finite .positive (2 ^ (format.mantissaBits - 1)) (64 - format.mantissaBits)
      (Nat.two_pow_pos _)
  /-- `ROps.cellIndex x n` is `0` below `1` (and for NaN), the truncation to `UInt64` on
  `[1, 2 ^ 63)`, the exact floor above, and `n` at `+∞`, clamped to `n`. -/
  cellIndex_def (x : F) (n : ℕ) : ROps.cellIndex x n =
    IEEEBinary.cellIndex (fun x => (unpack x).toUInt64) ROps.isFinite ROps.floorInt two63 x n

/-- The exact real value of an IEEE binary float: the value of its unpacked float, `0` for NaN and
`±∞`.

A low-priority instance rather than a per-type one, so that the lemmas of the layer are stated
against the very instance that instance search finds at `Float64` and `Float32`, and `rw` with them
matches. It is diamond-free, because `Float64` and `Float32` have no other `ToReal` instance, and
cheap: the direct `ℝ` instance is tried first. -/
noncomputable instance (priority := low) IEEEBinary.instToReal {F : Type} [ROps F] [IEEEBinary F] :
    ToReal F :=
  ToReal.invFunOfZero fun x => (IEEEBinary.unpack x).toReal

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

theorem toReal_def (x : F) : toReal x = (unpack x).toReal := rfl

theorem isFinite_iff (x : F) : ROps.IsFinite x ↔ (unpack x).IsFinite := by
  rw [ROps.IsFinite, isFinite_eq]
  rfl

/-- A float of nonzero real value is finite: `toReal` is `0` off the finite values. -/
theorem isFinite_of_toReal_ne_zero {x : F} (h : toReal x ≠ 0) : ROps.IsFinite x := by
  rw [isFinite_iff]
  rw [toReal_def] at h
  cases hx : unpack x with
  | finite s m e hm => trivial
  | _ => rw [hx] at h; exact absurd rfl h

theorem unpack_isCanonical (x : F) : IsCanonical (format F) (unpack x) := by
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  rw [hb]
  exact UnpackedFloat.unpack_isCanonical _ _

theorem unpack_pack_unpack (x : F) :
    UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) (unpack x)) = unpack x := by
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  rw [hb]
  exact UnpackedFloat.unpack_pack_unpack _ _

theorem unpack_pack_resign {x : F} {s : Sign} {m : ℕ} {e : ℤ} {hm : 0 < m}
    (h : unpack x = .finite s m e hm) (s' : Sign) :
    UnpackedFloat.unpack (format F) (UnpackedFloat.pack (format F) (.finite s' m e hm)) =
      .finite s' m e hm := by
  obtain ⟨b, hb⟩ := exists_unpack_eq x
  exact UnpackedFloat.unpack_pack_resign _ b (hb.symm.trans h) s'

end IEEEBinary

end NumLean
