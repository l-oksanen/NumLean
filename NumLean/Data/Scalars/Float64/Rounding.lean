module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Literals
public import NumLean.Rounding.Internal.IEEE.OfIEEEBinary
public import NumLean.Data.Scalars.Float64.Algebra
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# `Float64` and the standard model

`Float64` is IEEE 754 `binary64` through Lean core's logical model `Float.Model`: the instance of
`IEEEBinary` below, whose fields are `rfl` unfoldings of `x.toModel.unpack`. The exact value
`toReal`, the standard model, the exact operations, the constants and the rounding family are then
the generic ones of `NumLean.IEEEBinary` (`NumLean/Rounding/Internal/IEEE/Binary.lean` and its neighbours), and
`LawfulRoundingROps Float64` is `LawfulRoundingROps.ofIEEEBinary`.

What stays here is per type: the numeric values `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`, the decimal literals
and `π`. For the literals, the table `Float.exactlyRepresentablePowersOfTen` has 23 rows, each the
normalized `10 ^ e` (`IEEEBinary.toReal_of_unpack_eq_pow_ten`, one `rfl` and one `decide` for every
row), and `Float64.ofScientific_error_le` states the shape of core's `Float.ofScientific` (fast path for
`m < 2 ^ P` and `e ≤ E`, the model's `ofScientific` otherwise) for
`IEEEBinary.ofScientific_error_le_of_table`. `π` is an `unpack` equation (`rfl`) and a numeric
bound, over `IEEEBinary.toReal_of_unpack_eq_finite` and `IEEEBinary.abs_toReal_sub_le_of_unpack_eq`.
-/

namespace NumLean

/-- `Float64` is IEEE 754 `binary64` through core's model `Float.Model`: every field is an `rfl`
unfolding of `x.toModel.unpack`. -/
instance : IEEEBinary Float64 where
  format := .binary64
  unpack := NumLean.Float64.unpack
  exists_unpack_eq x := ⟨x.toModel.toBits.toBitVec, rfl⟩
  unpack_add _ _ := rfl
  unpack_sub _ _ := rfl
  unpack_mul _ _ := rfl
  fma := Float.fma
  ofBits b := Float.ofBits (UInt64.ofBitVec b)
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
  two63 := NumLean.Float64.two63
  unpack_two63 := rfl
  cellIndex_def _ _ := rfl

end NumLean

namespace NumLean.Float64

open Float.Model Float.Model.UnpackedFloat

/-- `u = 2⁻⁵³` for `Float64`. -/
theorem unitRoundoff_eq_two_zpow : unitRoundoff Float64 = 2 ^ (-53 : ℤ) := by
  rw [IEEEBinary.unitRoundoff_eq, Format.unitRoundoff]
  rfl

/-- `η = 2⁻¹⁰⁷⁵` for `Float64`. -/
theorem underflowBound_eq_two_zpow : underflowBound Float64 = 2 ^ (-1075 : ℤ) := by
  have h : (IEEEBinary.format Float64).minExponent = -1074 := rfl
  rw [IEEEBinary.underflowBound_eq, Format.underflowBound, h, div_eq_iff (by norm_num),
    ← zpow_add_one₀ (by norm_num)]
  norm_num

/-! ## Decimal literals and `π` -/

section Literals

/-- The table of exact powers of ten used by `Float.ofScientific`. -/
private theorem pow10 (e : ℕ) (h : e ≤ 22) :
    ROps.IsFinite (Float.exactlyRepresentablePowersOfTen.getD e 0) ∧
      toReal (Float.exactlyRepresentablePowersOfTen.getD e 0) = 10 ^ e := by
  interval_cases e <;>
    exact IEEEBinary.toReal_of_unpack_eq_pow_ten rfl (by decide)

/-- `Float.ofScientific` has the shape that `IEEEBinary.ofScientific_error_le_of_table` needs. -/
theorem ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ}
    (h : ROps.IsFinite (OfScientific.ofScientific m s e : Float64)) :
    |toReal (OfScientific.ofScientific m s e : Float64) - scientificValue m s e| ≤
      unitRoundoff Float64 * |scientificValue m s e| + underflowBound Float64 :=
  IEEEBinary.ofScientific_error_le_of_table (f := Float.ofScientific)
    (ofN := UInt64.toFloat)
    (pow := fun e => Float.exactlyRepresentablePowersOfTen.getD e 0) (P := 53) (E := 22)
    (by decide) (by decide) (fun _ => rfl) (fun e he => pow10 e he)
    (fun m s e hm he => by
      have h' : m < 2 ^ 53 ∧ e ≤ 22 := ⟨hm, he⟩
      simp only [Float.ofScientific, h', and_self, ↓reduceDIte]
      simp only [Array.getElem_eq_getD (0 : Float)])
    (fun m s e hn => by
      simp only [Float.ofScientific, hn, ↓reduceDIte]; rfl) h

private theorem unpack_pi :
    IEEEBinary.unpack (ROps.pi : Float64) =
      .finite .positive 7074237752028440 (-51) (by norm_num) :=
  rfl

theorem isFinite_pi : ROps.IsFinite (ROps.pi : Float64) :=
  (IEEEBinary.toReal_of_unpack_eq_finite unpack_pi).1

theorem pi_error_le :
    |toReal (ROps.pi : Float64) - Real.pi| ≤ unitRoundoff Float64 * Real.pi := by
  rw [unitRoundoff_eq_two_zpow]
  refine IEEEBinary.abs_toReal_sub_le_of_unpack_eq unpack_pi ?_
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

end Literals

end NumLean.Float64

namespace NumLean

/-- `Float64` satisfies the standard model of floating-point arithmetic (Higham §2.2) with
`u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`, for every IEEE-conforming evaluation. Proved
from Lean core's logical model `Float.Model`; the compiled code calls the C operators, which Lean
already trusts to match the model. -/
instance : LawfulRoundingROps Float64 :=
  LawfulRoundingROps.ofIEEEBinary Float64.ofScientific_error_le Float64.isFinite_pi
    Float64.pi_error_le (fun _ => rfl)

end NumLean
