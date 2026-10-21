module

public import NumLean.Data.Scalars.IEEE
public import NumLean.Data.Scalars.Float32.Algebra
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# `Float32` and the standard model

The exact value `toReal` of a `Float32` and the facts about it that the rounding laws of
`LawfulRoundingROps Float32` are proved from. Everything is about Lean core's logical model
`Float32.Model` (IEEE 754 binary32, round to nearest even): `x.toModel.unpack` is the unpacked float
of `x`, and the operations are `unpack ∘ pack ∘ UnpackedFloat.op` (`rfl` unfoldings below).
-/

namespace NumLean

/-- The exact real value of a `Float32`: `0` for NaN and `±∞`. -/
noncomputable instance : ToReal Float32 := ⟨fun x => x.toModel.unpack.toReal⟩

end NumLean

namespace NumLean.Float32

open Float.Model Float.Model.UnpackedFloat

theorem toReal_def (x : Float32) : toReal x = x.toModel.unpack.toReal := rfl

theorem isFinite_eq (x : Float32) : ROps.isFinite x = x.toModel.unpack.isFinite := rfl

theorem unpack_isCanonical (x : Float32) : IsCanonical .binary32 x.toModel.unpack :=
  UnpackedFloat.unpack_isCanonical _ _

/-! ## The operations through the model -/

theorem unpack_add (a b : Float32) : (a + b).toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.add .binary32 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_sub (a b : Float32) : (a - b).toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.sub .binary32 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_mul (a b : Float32) : (a * b).toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.mul .binary32 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_div (a b : Float32) : (a / b).toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.div .binary32 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_sqrt (a : Float32) : a.sqrt.toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.sqrt .binary32 a.toModel.unpack)) :=
  rfl

theorem unpack_neg (a : Float32) : (-a).toModel.unpack =
    UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32 a.toModel.unpack.neg) :=
  rfl

theorem unpack_abs (a : Float32) : a.abs.toModel.unpack =
    UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32 a.toModel.unpack.abs) :=
  rfl

theorem unpack_exactFloor (a : Float32) : (exactFloor a).toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.floorToIntegral .binary32 a.toModel.unpack)) :=
  rfl

theorem unpack_exactCeil (a : Float32) : (exactCeil a).toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.ceilToIntegral .binary32 a.toModel.unpack)) :=
  rfl

theorem unpack_exactRound (a : Float32) : (exactRound a).toModel.unpack =
    UnpackedFloat.unpack .binary32
      (UnpackedFloat.pack .binary32 (UnpackedFloat.roundToIntegral .binary32 a.toModel.unpack)) :=
  rfl

/-! ## The constants -/

/-- `machinePrec = 2⁻²³ = 8388608 * 2⁻⁴⁶`; the kernel evaluates core's slow decimal
literal `1.1920929e-7`. -/
theorem unpack_machinePrec :
    (RCOps.machinePrec (R := Float32) (K := Float32)).toModel.unpack =
      .finite .positive 8388608 (-46) (by norm_num) :=
  rfl

/-- `minSubnormal = 2⁻¹⁴⁹`. -/
theorem unpack_minSubnormal :
    (ROps.minSubnormal (R := Float32)).toModel.unpack = .finite .positive 1 (-149) (by norm_num) :=
  rfl

theorem toReal_machinePrec :
    toReal (RCOps.machinePrec (R := Float32) (K := Float32)) = 2 ^ (-23 : ℤ) := by
  rw [toReal_def, unpack_machinePrec]
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [show ((8388608 : ℕ) : ℝ) = 2 ^ (23 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  norm_num

theorem toReal_minSubnormal : toReal (ROps.minSubnormal (R := Float32)) = 2 ^ (-149 : ℤ) := by
  rw [toReal_def, unpack_minSubnormal]
  simp [UnpackedFloat.toReal, Sign.toReal]

theorem unitRoundoff_eq :
    unitRoundoff Float32 = 2 ^ (-(Format.binary32.mantissaBits : ℤ)) := by
  rw [unitRoundoff, toReal_machinePrec, show Format.binary32.mantissaBits = 24 from rfl,
    div_eq_iff (by norm_num), ← zpow_add_one₀ (by norm_num)]
  norm_num

theorem unitRoundoff_eq_two_zpow : unitRoundoff Float32 = 2 ^ (-24 : ℤ) := by
  rw [unitRoundoff_eq]
  rfl

theorem underflowBound_eq :
    underflowBound Float32 = 2 ^ Format.binary32.minExponent / 2 := by
  rw [underflowBound, toReal_minSubnormal, show Format.binary32.minExponent = -149 from rfl]

theorem underflowBound_eq_two_zpow : underflowBound Float32 = 2 ^ (-150 : ℤ) := by
  rw [underflowBound_eq, show Format.binary32.minExponent = -149 from rfl,
    div_eq_iff (by norm_num), ← zpow_add_one₀ (by norm_num)]
  norm_num

end NumLean.Float32
