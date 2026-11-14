module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Literals
public import NumLean.Rounding.Internal.IEEE.OfIEEEBinary
public import NumLean.Data.Scalars.Float32.Algebra
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# `Float32` and the standard model

`Float32` is IEEE 754 `binary32` through Lean core's logical model `Float32.Model`: the instance of
`IEEEBinary` below, whose fields are `rfl` unfoldings of `x.toModel.unpack`. The exact value
`toReal`, the standard model, the exact operations, the constants and the rounding family are then
the generic ones of `NumLean.IEEEBinary` (`NumLean/Rounding/Internal/IEEE/Binary.lean` and its neighbours), and
`LawfulRoundingROps Float32` is `LawfulRoundingROps.ofIEEEBinary`.

What stays here is per type: the numeric values `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`, the decimal literals
and `π`. For the literals, the table `Float32.exactlyRepresentablePowersOfTen` has 11 rows, each the
normalized `10 ^ e` (`IEEEBinary.toReal_of_unpack_eq_pow_ten`, one `rfl` and one `decide` for every
row), and `Float32.ofScientific_error_le` states the shape of core's `Float32.ofScientific` (fast path for
`m < 2 ^ P` and `e ≤ E`, the model's `ofScientific` otherwise) for
`IEEEBinary.ofScientific_error_le_of_table`. `π` is an `unpack` equation (`rfl`) and a numeric
bound, over `IEEEBinary.toReal_of_unpack_eq_finite` and `IEEEBinary.abs_toReal_sub_le_of_unpack_eq`.
-/

namespace NumLean

/-- `Float32` is IEEE 754 `binary32` through core's model `Float32.Model`: every field is an `rfl`
unfolding of `x.toModel.unpack`. -/
instance : IEEEBinary Float32 where
  format := .binary32
  unpack := NumLean.Float32.unpack
  exists_unpack_eq x := ⟨x.toModel.toBits.toBitVec, rfl⟩
  unpack_add _ _ := rfl
  unpack_sub _ _ := rfl
  unpack_mul _ _ := rfl
  fma := _root_.Float32.fma
  ofBits b := _root_.Float32.ofBits (UInt32.ofBitVec b)
  unpack_ofBits _ := Float.Model.UnpackedFloat.unpack_pack_unpack _ _
  unpack_fma _ _ _ := rfl
  unpack_div _ _ := rfl
  unpack_sqrt _ := rfl
  unpack_neg _ := rfl
  unpack_abs _ := rfl
  unpack_floor _ := rfl
  unpack_ceil _ := rfl
  unpack_round _ := rfl
  floorInt_eq _ := rfl
  isFinite_eq _ := rfl
  isNaN_eq _ := rfl
  le_iff _ _ := decide_eq_true_iff
  lt_iff _ _ := decide_eq_true_iff
  max_def _ _ := rfl
  min_def _ _ := rfl
  unpack_zero := rfl
  unpack_one := rfl
  unpack_machinePrec := rfl
  unpack_minSubnormal := rfl
  fitsExponentRange_zero :=
    (Float.Model.UnpackedFloat.fitsExponentRange_zero_iff _).2 (by decide)
  two63 := NumLean.Float32.two63
  unpack_two63 := rfl
  cellIndex_def _ _ := rfl

end NumLean

namespace NumLean.Float32

open Float.Model Float.Model.UnpackedFloat

/-- `u = 2⁻²⁴` for `Float32`. -/
theorem unitRoundoff_eq_two_zpow : unitRoundoff Float32 = 2 ^ (-24 : ℤ) := by
  rw [IEEEBinary.unitRoundoff_eq, Format.unitRoundoff]
  rfl

/-- `η = 2⁻¹⁵⁰` for `Float32`. -/
theorem underflowBound_eq_two_zpow : underflowBound Float32 = 2 ^ (-150 : ℤ) := by
  have h : (IEEEBinary.format Float32).minExponent = -149 := rfl
  rw [IEEEBinary.underflowBound_eq, Format.underflowBound, h, div_eq_iff (by norm_num),
    ← zpow_add_one₀ (by norm_num)]
  norm_num

/-! ## Decimal literals and `π` -/

section Literals

/-- The table of exact powers of ten used by `Float32.ofScientific`. -/
private theorem pow10 (e : ℕ) (h : e ≤ 10) :
    ROps.IsFinite (Float32.exactlyRepresentablePowersOfTen.getD e 0) ∧
      toReal (Float32.exactlyRepresentablePowersOfTen.getD e 0) = 10 ^ e := by
  interval_cases e <;>
    exact IEEEBinary.toReal_of_unpack_eq_pow_ten rfl (by decide)

/-- `Float32.ofScientific` has the shape that `IEEEBinary.ofScientific_error_le_of_table` needs. -/
theorem ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ}
    (h : ROps.IsFinite (OfScientific.ofScientific m s e : Float32)) :
    |toReal (OfScientific.ofScientific m s e : Float32) - scientificValue m s e| ≤
      unitRoundoff Float32 * |scientificValue m s e| + underflowBound Float32 :=
  IEEEBinary.ofScientific_error_le_of_table (f := Float32.ofScientific)
    (ofN := UInt64.toFloat32)
    (pow := fun e => Float32.exactlyRepresentablePowersOfTen.getD e 0) (P := 23) (E := 10)
    (by decide) (by decide) (fun _ => rfl) (fun e he => pow10 e he)
    (fun m s e hm he => by
      have h' : m < 2 ^ 23 ∧ e ≤ 10 := ⟨hm, he⟩
      simp only [Float32.ofScientific, h', and_self, ↓reduceDIte]
      simp only [Array.getElem_eq_getD (0 : Float32)])
    (fun m s e hn => by
      simp only [Float32.ofScientific, hn, ↓reduceDIte]; rfl) h

private theorem unpack_pi :
    IEEEBinary.unpack (ROps.pi : Float32) =
      .finite .positive 13176795 (-22) (by norm_num) :=
  rfl

theorem isFinite_pi : ROps.IsFinite (ROps.pi : Float32) :=
  (IEEEBinary.toReal_of_unpack_eq_finite unpack_pi).1

theorem pi_error_le :
    |toReal (ROps.pi : Float32) - Real.pi| ≤ unitRoundoff Float32 * Real.pi := by
  rw [unitRoundoff_eq_two_zpow]
  refine IEEEBinary.abs_toReal_sub_le_of_unpack_eq unpack_pi ?_
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

end Literals

end NumLean.Float32

namespace NumLean

/-- `Float32` satisfies the standard model of floating-point arithmetic (Higham §2.2) with
`u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`, for every IEEE-conforming evaluation. Proved
from Lean core's logical model `Float32.Model`; the compiled code calls the C operators, which Lean
already trusts to match the model. -/
instance : LawfulRoundingROps Float32 :=
  LawfulRoundingROps.ofIEEEBinary Float32.ofScientific_error_le Float32.isFinite_pi
    Float32.pi_error_le (fun _ => rfl)

end NumLean
