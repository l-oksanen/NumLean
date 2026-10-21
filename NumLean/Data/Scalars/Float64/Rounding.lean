module

public import NumLean.Data.Scalars.IEEE
public import NumLean.Data.Scalars.Float64.Algebra
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# `Float` and the standard model

The exact value `toReal` of a `Float` and the facts about it that the rounding laws of
`LawfulRoundingROps Float` are proved from. Everything is about Lean core's logical model
`Float.Model` (IEEE 754 binary64, round to nearest even): `x.toModel.unpack` is the unpacked float
of `x`, and the operations are `unpack ∘ pack ∘ UnpackedFloat.op` (`rfl` unfoldings below).
-/

namespace NumLean

/-- The exact real value of a `Float`: `0` for NaN and `±∞`. -/
noncomputable instance : ToReal Float := ⟨fun x => x.toModel.unpack.toReal⟩

end NumLean

namespace NumLean.Float

open Float.Model Float.Model.UnpackedFloat

theorem toReal_def (x : Float) : toReal x = x.toModel.unpack.toReal := rfl

theorem isFinite_eq (x : Float) : ROps.isFinite x = x.toModel.unpack.isFinite := rfl

theorem unpack_isCanonical (x : Float) : IsCanonical .binary64 x.toModel.unpack :=
  UnpackedFloat.unpack_isCanonical _ _

/-! ## The operations through the model -/

theorem unpack_add (a b : Float) : (a + b).toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.add .binary64 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_sub (a b : Float) : (a - b).toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.sub .binary64 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_mul (a b : Float) : (a * b).toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.mul .binary64 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_div (a b : Float) : (a / b).toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.div .binary64 a.toModel.unpack b.toModel.unpack)) :=
  rfl

theorem unpack_sqrt (a : Float) : a.sqrt.toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.sqrt .binary64 a.toModel.unpack)) :=
  rfl

theorem unpack_neg (a : Float) : (-a).toModel.unpack =
    UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 a.toModel.unpack.neg) :=
  rfl

theorem unpack_abs (a : Float) : a.abs.toModel.unpack =
    UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 a.toModel.unpack.abs) :=
  rfl

theorem unpack_exactFloor (a : Float) : (exactFloor a).toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.floorToIntegral .binary64 a.toModel.unpack)) :=
  rfl

theorem unpack_exactCeil (a : Float) : (exactCeil a).toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.ceilToIntegral .binary64 a.toModel.unpack)) :=
  rfl

theorem unpack_exactRound (a : Float) : (exactRound a).toModel.unpack =
    UnpackedFloat.unpack .binary64
      (UnpackedFloat.pack .binary64 (UnpackedFloat.roundToIntegral .binary64 a.toModel.unpack)) :=
  rfl

/-! ## The constants -/

/-- `machinePrec = 2⁻⁵² = 4503599627370496 * 2⁻¹⁰⁴`; the kernel evaluates core's slow decimal
literal `2.220446049250313e-16`. -/
theorem unpack_machinePrec :
    (RCOps.machinePrec (R := Float) (K := Float)).toModel.unpack =
      .finite .positive 4503599627370496 (-104) (by norm_num) :=
  rfl

/-- `minSubnormal = 2⁻¹⁰⁷⁴`. -/
theorem unpack_minSubnormal :
    (ROps.minSubnormal (R := Float)).toModel.unpack = .finite .positive 1 (-1074) (by norm_num) :=
  rfl

theorem toReal_machinePrec :
    toReal (RCOps.machinePrec (R := Float) (K := Float)) = 2 ^ (-52 : ℤ) := by
  rw [toReal_def, unpack_machinePrec]
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [show ((4503599627370496 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  norm_num

theorem toReal_minSubnormal : toReal (ROps.minSubnormal (R := Float)) = 2 ^ (-1074 : ℤ) := by
  rw [toReal_def, unpack_minSubnormal]
  simp [UnpackedFloat.toReal, Sign.toReal]

theorem unitRoundoff_eq :
    unitRoundoff Float = 2 ^ (-(Format.binary64.mantissaBits : ℤ)) := by
  rw [unitRoundoff, toReal_machinePrec, show Format.binary64.mantissaBits = 53 from rfl,
    div_eq_iff (by norm_num), ← zpow_add_one₀ (by norm_num)]
  norm_num

theorem unitRoundoff_eq_two_zpow : unitRoundoff Float = 2 ^ (-53 : ℤ) := by
  rw [unitRoundoff_eq]
  rfl

theorem underflowBound_eq :
    underflowBound Float = 2 ^ Format.binary64.minExponent / 2 := by
  rw [underflowBound, toReal_minSubnormal, show Format.binary64.minExponent = -1074 from rfl]

theorem underflowBound_eq_two_zpow : underflowBound Float = 2 ^ (-1075 : ℤ) := by
  rw [underflowBound_eq, show Format.binary64.minExponent = -1074 from rfl,
    div_eq_iff (by norm_num), ← zpow_add_one₀ (by norm_num)]
  norm_num

/-! ## The standard model

Each law is stated as the corresponding field of `LawfulRoundingROps Float`. -/

section StandardModel

theorem isFinite_add {a b : Float} (h : ROps.isFinite (a + b) = true) :
    ROps.isFinite a = true ∧ ROps.isFinite b = true := by
  have hc := add_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_add] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_add _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem isFinite_sub {a b : Float} (h : ROps.isFinite (a - b) = true) :
    ROps.isFinite a = true ∧ ROps.isFinite b = true := by
  have hc := sub_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_sub] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_sub _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem isFinite_mul {a b : Float} (h : ROps.isFinite (a * b) = true) :
    ROps.isFinite a = true ∧ ROps.isFinite b = true := by
  have hc := mul_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_mul] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_mul _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem add_error_le {a b : Float} (h : ROps.isFinite (a + b) = true) :
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff Float * |toReal a + toReal b| := by
  have hc := add_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_add] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, toReal_def, toReal_def, toReal_def, unpack_add, e]
  exact toReal_add_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem sub_error_le {a b : Float} (h : ROps.isFinite (a - b) = true) :
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff Float * |toReal a - toReal b| := by
  have hc := sub_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_sub] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, toReal_def, toReal_def, toReal_def, unpack_sub, e]
  exact toReal_sub_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem mul_error_le {a b : Float} (h : ROps.isFinite (a * b) = true) :
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff Float * |toReal a * toReal b| + underflowBound Float := by
  have hc := mul_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_mul] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, toReal_def, unpack_mul, e]
  exact toReal_mul_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem div_error_le {a b : Float} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true)
    (h : ROps.isFinite (a / b) = true) :
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff Float * |toReal a / toReal b| + underflowBound Float := by
  have hc := div_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_div] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, toReal_def, unpack_div, e]
  exact toReal_div_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) ha hb h

theorem isFinite_sqrt {a : Float} (h : ROps.isFinite (ROps.sqrt a) = true) :
    ROps.isFinite a = true := by
  have hc := sqrt_isCanonical (spec := .binary64) _ (unpack_isCanonical a)
  change ROps.isFinite a.sqrt = true at h
  rw [isFinite_eq, unpack_sqrt] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_sqrt _ (unpack_isCanonical a) h

theorem sqrt_error_le {a : Float} (h : ROps.isFinite (ROps.sqrt a) = true) :
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff Float * Real.sqrt (toReal a) + underflowBound Float := by
  have hc := sqrt_isCanonical (spec := .binary64) _ (unpack_isCanonical a)
  change ROps.isFinite a.sqrt = true at h
  rw [isFinite_eq, unpack_sqrt] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  change |toReal a.sqrt - Real.sqrt (toReal a)| ≤ _
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, unpack_sqrt, e]
  exact toReal_sqrt_error_le _ (unpack_isCanonical a) h

end StandardModel

end NumLean.Float
