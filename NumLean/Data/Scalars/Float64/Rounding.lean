module

public import NumLean.Data.Scalars.IEEE
public import NumLean.Data.Scalars.Float64.Algebra
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# `Float` and the standard model

`Float` is IEEE 754 `binary64` through Lean core's logical model `Float.Model`: the instance of
`IEEEBinary` below, whose fields are `rfl` unfoldings of `x.toModel.unpack`. The exact value
`toReal`, the standard model, the exact operations, the constants and the rounding family are then
the generic ones of `NumLean.IEEEBinary` (`NumLean/Data/Scalars/IEEE/Binary.lean`), and
`LawfulRoundingROps Float` is `LawfulRoundingROps.ofIEEEBinary`.

What stays here is per type: the numeric values `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`, the decimal literals
(the table `Float.exactlyRepresentablePowersOfTen`) and `π`.
-/

namespace NumLean

/-- `Float` is IEEE 754 `binary64` through core's model `Float.Model`: every field is an `rfl`
unfolding of `x.toModel.unpack`. -/
instance : IEEEBinary Float where
  format := .binary64
  unpack x := x.toModel.unpack
  exists_unpack_eq x := ⟨x.toModel.toBits.toBitVec, rfl⟩
  unpack_add _ _ := rfl
  unpack_sub _ _ := rfl
  unpack_mul _ _ := rfl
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
  two63 := NumLean.Float.two63
  unpack_two63 := rfl
  cellIndex_def _ _ := rfl

end NumLean

namespace NumLean.Float

open Float.Model Float.Model.UnpackedFloat

/-- `u = 2⁻⁵³` for `Float`. -/
theorem unitRoundoff_eq_two_zpow : unitRoundoff Float = 2 ^ (-53 : ℤ) := by
  rw [IEEEBinary.unitRoundoff_eq, Format.unitRoundoff]
  rfl

/-- `η = 2⁻¹⁰⁷⁵` for `Float`. -/
theorem underflowBound_eq_two_zpow : underflowBound Float = 2 ^ (-1075 : ℤ) := by
  have h : (IEEEBinary.format Float).minExponent = -1074 := rfl
  rw [IEEEBinary.underflowBound_eq, Format.underflowBound, h, div_eq_iff (by norm_num),
    ← zpow_add_one₀ (by norm_num)]
  norm_num

/-! ## Decimal literals and `π` -/

section Literals

private theorem pow10_of_unpack {x : Float} {M : ℕ} {E : ℤ} {hM : 0 < M} {e : ℕ}
    (hx : x.toModel.unpack = .finite .positive M E hM) (hv : (M : ℝ) * 2 ^ E = 10 ^ e) :
    ROps.IsFinite x ∧ toReal x = 10 ^ e := by
  have hx' : IEEEBinary.unpack x = .finite .positive M E hM := hx
  rw [IEEEBinary.isFinite_iff, IEEEBinary.toReal_def, hx']
  exact ⟨rfl, by simpa [UnpackedFloat.toReal, Sign.toReal] using hv⟩

/-- The table of exact powers of ten used by `Float.ofScientific`. -/
private theorem pow10 (e : ℕ) (h : e ≤ 22) (h' : e < Float.exactlyRepresentablePowersOfTen.size) :
    ROps.IsFinite (Float.exactlyRepresentablePowersOfTen[e]'h') ∧
      toReal (Float.exactlyRepresentablePowersOfTen[e]'h') = 10 ^ e := by
  interval_cases e
  · exact pow10_of_unpack (M := 4503599627370496) (E := -52) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 5629499534213120) (E := -49) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 7036874417766400) (E := -46) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 8796093022208000) (E := -43) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 5497558138880000) (E := -39) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 6871947673600000) (E := -36) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 8589934592000000) (E := -33) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 5368709120000000) (E := -29) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 6710886400000000) (E := -26) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 8388608000000000) (E := -23) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 5242880000000000) (E := -19) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 6553600000000000) (E := -16) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 8192000000000000) (E := -13) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 5120000000000000) (E := -9) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 6400000000000000) (E := -6) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 8000000000000000) (E := -3) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 5000000000000000) (E := 1) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 6250000000000000) (E := 4) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 7812500000000000) (E := 7) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 4882812500000000) (E := 11) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 6103515625000000) (E := 14) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 7629394531250000) (E := 17) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 4768371582031250) (E := 21) (hM := by norm_num)
      (by simp only [Float.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)

/-- `n` converts exactly for `n < 2^53`. -/
private theorem ofNat_small (n : ℕ) (hn : n < 2 ^ 53) :
    ROps.IsFinite n.toUInt64.toFloat ∧ toReal n.toUInt64.toFloat = n := by
  have hn' : n.toUInt64.toNat = n := by
    simp only [Nat.toUInt64]; exact Nat.mod_eq_of_lt (by omega)
  have hlog : n.log2 + 1 ≤ Format.binary64.mantissaBits := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [Format.mantissaBits]
    · have := (Nat.log2_lt h.ne').mpr (show n < 2 ^ 53 from hn)
      simp only [Format.mantissaBits]; omega
  have hc := ofNat_isCanonical (spec := .binary64) n
  have hv := ofNat_exact (spec := .binary64) n hlog
  have hfin := isFinite_ofNat (spec := .binary64) n
  rw [IEEEBinary.isFinite_iff, IEEEBinary.toReal_def]
  change (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
    (UnpackedFloat.ofNat .binary64 n.toUInt64.toNat))).IsFinite ∧
    UnpackedFloat.toReal (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
      (UnpackedFloat.ofNat .binary64 n.toUInt64.toNat))) = _
  rw [hn']
  generalize hx : UnpackedFloat.ofNat .binary64 n = x at hc hv hfin ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at hfin
  | notANumber => simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at hfin
  | zero s => exact ⟨by rw [unpack_pack_zero]; rfl, by rw [unpack_pack_zero]; exact hv⟩
  | finite s m e hm =>
    have hu := unpack_pack_finite_of_lt hc 53 ?_
      (by norm_num [Format.exponentBias, Format.mantissaBits])
    · rw [hu]; exact ⟨rfl, hv⟩
    · have : Sign.toReal s * m * 2 ^ e = (n : ℝ) := hv
      have hpos : (0 : ℝ) < m * 2 ^ e := by positivity
      have hs : Sign.toReal s = 1 := by
        cases s
        · simp [Sign.toReal] at this; nlinarith [(by positivity : (0 : ℝ) ≤ n)]
        · rfl
      rw [hs, one_mul] at this
      rw [this]; exact_mod_cast (show n < 2 ^ 53 from hn)

theorem ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ}
    (h : ROps.IsFinite (OfScientific.ofScientific m s e : Float)) :
    |toReal (OfScientific.ofScientific m s e : Float) - scientificValue m s e| ≤
      unitRoundoff Float * |scientificValue m s e| + underflowBound Float := by
  change ROps.IsFinite (Float.ofScientific m s e) at h
  change |toReal (Float.ofScientific m s e) - scientificValue m s e| ≤ _
  unfold Float.ofScientific at h ⊢
  by_cases hfast : m < 2 ^ 53 ∧ e ≤ 22
  · simp only [hfast, and_self, ↓reduceDIte] at h ⊢
    obtain ⟨hxf, hxv⟩ := ofNat_small m (lt_of_lt_of_le hfast.1 (by norm_num))
    obtain ⟨hyf, hyv⟩ := pow10 e hfast.2 (by
      simp [Float.exactlyRepresentablePowersOfTen]; omega)
    cases s
    · simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      have := IEEEBinary.mul_error_le h
      rwa [hxv, hyv, show (m : ℝ) * 10 ^ e = scientificValue m false e by
        simp [scientificValue]] at this
    · simp only [↓reduceIte] at h ⊢
      have := IEEEBinary.div_error_le hxf hyf h
      rwa [hxv, hyv, show (m : ℝ) / 10 ^ e = scientificValue m true e by
        simp [scientificValue, zpow_neg, div_eq_mul_inv]] at this
  · simp only [hfast, ↓reduceDIte] at h ⊢
    rw [IEEEBinary.isFinite_iff] at h
    change (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
      (UnpackedFloat.ofScientific .binary64 m _))).IsFinite at h
    have hc := ofScientific_isCanonical (spec := .binary64) m
      (if s = true then Int.negOfNat e else Int.ofNat e)
    have e' := unpack_pack_of_isFinite hc h
    rw [e'] at h
    have := toReal_ofScientific_error_le (spec := .binary64) m
      (if s = true then Int.negOfNat e else Int.ofNat e) (by decide) h
    have hsv : (m : ℝ) * 10 ^ (if s = true then Int.negOfNat e else Int.ofNat e) =
        scientificValue m s e := by
      cases s <;> simp [scientificValue, Int.negOfNat_eq]
    rw [hsv] at this
    rw [IEEEBinary.unitRoundoff_eq, IEEEBinary.underflowBound_eq, IEEEBinary.toReal_def]
    change |UnpackedFloat.toReal (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
      (UnpackedFloat.ofScientific .binary64 m _))) - _| ≤ _
    rw [e']
    exact this

private theorem unpack_pi :
    IEEEBinary.unpack (ROps.pi : Float) =
      .finite .positive 7074237752028440 (-51) (by norm_num) :=
  rfl

theorem isFinite_pi : ROps.IsFinite (ROps.pi : Float) := by
  rw [IEEEBinary.isFinite_iff, unpack_pi]
  rfl

theorem pi_error_le : |toReal (ROps.pi : Float) - Real.pi| ≤ unitRoundoff Float * Real.pi := by
  rw [unitRoundoff_eq_two_zpow, IEEEBinary.toReal_def, unpack_pi]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

end Literals

end NumLean.Float

namespace NumLean

/-- `Float` satisfies the standard model of floating-point arithmetic (Higham §2.2) with
`u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`, for every IEEE-conforming evaluation. Proved
from Lean core's logical model `Float.Model`; the compiled code calls the C operators, which Lean
already trusts to match the model. -/
instance : LawfulRoundingROps Float :=
  LawfulRoundingROps.ofIEEEBinary Float.ofScientific_error_le Float.isFinite_pi Float.pi_error_le

end NumLean
