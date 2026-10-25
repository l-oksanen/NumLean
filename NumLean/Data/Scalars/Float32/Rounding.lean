module

public import NumLean.Data.Scalars.IEEE.Binary
public import NumLean.Data.Scalars.Float32.Fma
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
the generic ones of `NumLean.IEEEBinary` (`NumLean/Data/Scalars/IEEE/Binary.lean`), and
`LawfulRoundingROps Float32` is `LawfulRoundingROps.ofIEEEBinary`.

What stays here is per type: the numeric values `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`, the decimal literals
and `π`. For the literals, the table `Float32.exactlyRepresentablePowersOfTen` has 11 rows (each
`10 ^ e` is exact, by `IEEEBinary.toReal_of_unpack_eq_finite`), and `Float32.ofScientific_error_le`
unfolds core's `Float32.ofScientific` and applies the generic error of its fast path
(`IEEEBinary.ofScientific_fast_error_le`) or of its slow path
(`IEEEBinary.ofScientific_slow_error_le`); small naturals are exact by
`IEEEBinary.toReal_of_unpack_eq_ofNat`.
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
  fma := NumLean.Float32.exactFma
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
private theorem pow10 (e : ℕ) (h : e ≤ 10)
    (h' : e < Float32.exactlyRepresentablePowersOfTen.size) :
    ROps.IsFinite (Float32.exactlyRepresentablePowersOfTen[e]'h') ∧
      toReal (Float32.exactlyRepresentablePowersOfTen[e]'h') = 10 ^ e := by
  interval_cases e
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 8388608) (E := -23)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 10485760) (E := -20)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 13107200) (E := -17)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 16384000) (E := -14)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 10240000) (E := -10)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 12800000) (E := -7)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 16000000) (E := -4)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 10000000) (E := 0)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 12500000) (E := 3)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 15625000) (E := 6)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)
  · exact (IEEEBinary.toReal_of_unpack_eq_finite (M := 9765625) (E := 10)
      (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl)).imp_right
      fun hv => hv.trans (by norm_num)

/-- `n` converts exactly for `n < 2^24`. -/
private theorem ofNat_small (n : ℕ) (hn : n < 2 ^ 24) :
    ROps.IsFinite n.toUInt64.toFloat32 ∧ toReal n.toUInt64.toFloat32 = n := by
  have hn' : n.toUInt64.toNat = n := by
    simp only [Nat.toUInt64]; exact Nat.mod_eq_of_lt (by omega)
  have := IEEEBinary.toReal_of_unpack_eq_ofNat (x := n.toUInt64.toFloat32)
    (n := n.toUInt64.toNat) rfl (by rw [hn']; exact hn)
  rwa [hn'] at this

theorem ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ}
    (h : ROps.IsFinite (OfScientific.ofScientific m s e : Float32)) :
    |toReal (OfScientific.ofScientific m s e : Float32) - scientificValue m s e| ≤
      unitRoundoff Float32 * |scientificValue m s e| + underflowBound Float32 := by
  change ROps.IsFinite (Float32.ofScientific m s e) at h
  change |toReal (Float32.ofScientific m s e) - scientificValue m s e| ≤ _
  unfold Float32.ofScientific at h ⊢
  by_cases hfast : m < 2 ^ 23 ∧ e ≤ 10
  · simp only [hfast, and_self, ↓reduceDIte] at h ⊢
    obtain ⟨hxf, hxv⟩ := ofNat_small m (lt_of_lt_of_le hfast.1 (by norm_num))
    obtain ⟨hyf, hyv⟩ := pow10 e hfast.2 (by
      simp [Float32.exactlyRepresentablePowersOfTen]; omega)
    exact IEEEBinary.ofScientific_fast_error_le hxf hxv hyf hyv h
  · simp only [hfast, ↓reduceDIte] at h ⊢
    exact IEEEBinary.ofScientific_slow_error_le rfl h

private theorem unpack_pi :
    IEEEBinary.unpack (ROps.pi : Float32) =
      .finite .positive 13176795 (-22) (by norm_num) :=
  rfl

theorem isFinite_pi : ROps.IsFinite (ROps.pi : Float32) := by
  rw [IEEEBinary.isFinite_iff, unpack_pi]
  rfl

theorem pi_error_le :
    |toReal (ROps.pi : Float32) - Real.pi| ≤ unitRoundoff Float32 * Real.pi := by
  rw [unitRoundoff_eq_two_zpow, IEEEBinary.toReal_def, unpack_pi]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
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
    Float32.pi_error_le

end NumLean
