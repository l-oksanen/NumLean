module

public import NumLean.Data.Scalars.IEEE.Binary
public import NumLean.Data.Scalars.Float64.Fma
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
the generic ones of `NumLean.IEEEBinary` (`NumLean/Data/Scalars/IEEE/Binary.lean`), and
`LawfulRoundingROps Float64` is `LawfulRoundingROps.ofIEEEBinary`.

What stays here is per type: the numeric values `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`, the decimal literals
and `π`. For the literals, the table `Float.exactlyRepresentablePowersOfTen` has 23 rows (each
`10 ^ e` is exact, by `IEEEBinary.toReal_of_unpack_eq_finite`), and `Float64.ofScientific_error_le`
unfolds core's `Float.ofScientific` and applies the generic error of its fast path
(`IEEEBinary.ofScientific_fast_error_le`) or of its slow path
(`IEEEBinary.ofScientific_slow_error_le`); small naturals are exact by
`IEEEBinary.toReal_of_unpack_eq_ofNat`.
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
  fma := NumLean.Float64.exactFma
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
private theorem pow10 (e : ℕ) (h : e ≤ 22)
    (h' : e < Float.exactlyRepresentablePowersOfTen.size) :
    ROps.IsFinite (Float.exactlyRepresentablePowersOfTen[e]'h') ∧
      toReal (Float.exactlyRepresentablePowersOfTen[e]'h') = 10 ^ e := by
  interval_cases e
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 4503599627370496) (E := -52)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 5629499534213120) (E := -49)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 7036874417766400) (E := -46)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 8796093022208000) (E := -43)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 5497558138880000) (E := -39)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 6871947673600000) (E := -36)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 8589934592000000) (E := -33)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 5368709120000000) (E := -29)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 6710886400000000) (E := -26)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 8388608000000000) (E := -23)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 5242880000000000) (E := -19)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 6553600000000000) (E := -16)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 8192000000000000) (E := -13)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 5120000000000000) (E := -9)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 6400000000000000) (E := -6)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 8000000000000000) (E := -3)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 5000000000000000) (E := 1)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 6250000000000000) (E := 4)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 7812500000000000) (E := 7)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 4882812500000000) (E := 11)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 6103515625000000) (E := 14)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 7629394531250000) (E := 17)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 4768371582031250) (E := 21)
      (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)

/-- `n` converts exactly for `n < 2^53`. -/
private theorem ofNat_small (n : ℕ) (hn : n < 2 ^ 53) :
    ROps.IsFinite n.toUInt64.toFloat ∧ toReal n.toUInt64.toFloat = n := by
  have hn' : n.toUInt64.toNat = n := by
    simp only [Nat.toUInt64]; exact Nat.mod_eq_of_lt (by omega)
  have := IEEEBinary.toReal_of_unpack_eq_ofNat (x := n.toUInt64.toFloat)
    (n := n.toUInt64.toNat) rfl (by rw [hn']; exact hn)
  rwa [hn'] at this

theorem ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ}
    (h : ROps.IsFinite (OfScientific.ofScientific m s e : Float64)) :
    |toReal (OfScientific.ofScientific m s e : Float64) - scientificValue m s e| ≤
      unitRoundoff Float64 * |scientificValue m s e| + underflowBound Float64 := by
  change ROps.IsFinite (Float.ofScientific m s e) at h
  change |toReal (Float.ofScientific m s e) - scientificValue m s e| ≤ _
  unfold Float.ofScientific at h ⊢
  by_cases hfast : m < 2 ^ 53 ∧ e ≤ 22
  · simp only [hfast, and_self, ↓reduceDIte] at h ⊢
    obtain ⟨hxf, hxv⟩ := ofNat_small m (lt_of_lt_of_le hfast.1 (by norm_num))
    obtain ⟨hyf, hyv⟩ := pow10 e hfast.2 (by
      simp [Float.exactlyRepresentablePowersOfTen]; omega)
    exact IEEEBinary.ofScientific_fast_error_le hxf hxv hyf hyv h
  · simp only [hfast, ↓reduceDIte] at h ⊢
    exact IEEEBinary.ofScientific_slow_error_le rfl h

private theorem unpack_pi :
    IEEEBinary.unpack (ROps.pi : Float64) =
      .finite .positive 7074237752028440 (-51) (by norm_num) :=
  rfl

theorem isFinite_pi : ROps.IsFinite (ROps.pi : Float64) := by
  rw [IEEEBinary.isFinite_iff, unpack_pi]
  rfl

theorem pi_error_le :
    |toReal (ROps.pi : Float64) - Real.pi| ≤ unitRoundoff Float64 * Real.pi := by
  rw [unitRoundoff_eq_two_zpow, IEEEBinary.toReal_def, unpack_pi]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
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
    Float64.pi_error_le

end NumLean
