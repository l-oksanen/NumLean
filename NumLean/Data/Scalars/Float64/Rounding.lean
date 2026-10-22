module

public import NumLean.Data.Scalars.IEEE
public import NumLean.Data.Scalars.Float64.Algebra
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases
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
noncomputable instance : ToReal Float := ToReal.invFunOfZero fun x => x.toModel.unpack.toReal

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
  fitsExponentRange_zero := Float.Model.UnpackedFloat.fitsExponentRange_zero_binary64
  two63 := NumLean.Float.two63
  unpack_two63 := rfl
  cellIndex_def _ _ := rfl

end NumLean

namespace NumLean.Float

open Float.Model Float.Model.UnpackedFloat

theorem toReal_def (x : Float) : toReal x = x.toModel.unpack.toReal := rfl

theorem isFinite_iff (x : Float) : ROps.IsFinite x ↔ x.toModel.unpack.IsFinite := Iff.rfl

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
    (ROps.machinePrec (R := Float)).toModel.unpack =
      .finite .positive 4503599627370496 (-104) (by norm_num) :=
  rfl

/-- `minSubnormal = 2⁻¹⁰⁷⁴`. -/
theorem unpack_minSubnormal :
    (ROps.minSubnormal (R := Float)).toModel.unpack = .finite .positive 1 (-1074) (by norm_num) :=
  rfl

theorem toReal_machinePrec :
    toReal (ROps.machinePrec (R := Float)) = 2 ^ (-52 : ℤ) := by
  rw [toReal_def, unpack_machinePrec]
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [show ((4503599627370496 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  norm_num

theorem toReal_minSubnormal : toReal (ROps.minSubnormal (R := Float)) = 2 ^ (-1074 : ℤ) := by
  rw [toReal_def, unpack_minSubnormal]
  simp [UnpackedFloat.toReal, Sign.toReal]

theorem unitRoundoff_eq :
    unitRoundoff Float = Format.binary64.unitRoundoff := by
  rw [unitRoundoff, Format.unitRoundoff, toReal_machinePrec, show Format.binary64.mantissaBits = 53 from rfl,
    div_eq_iff (by norm_num), ← zpow_add_one₀ (by norm_num)]
  norm_num

theorem unitRoundoff_eq_two_zpow : unitRoundoff Float = 2 ^ (-53 : ℤ) := by
  rw [unitRoundoff_eq, Format.unitRoundoff]
  rfl

theorem underflowBound_eq :
    underflowBound Float = Format.binary64.underflowBound := by
  rw [underflowBound, Format.underflowBound, toReal_minSubnormal, show Format.binary64.minExponent = -1074 from rfl]

theorem underflowBound_eq_two_zpow : underflowBound Float = 2 ^ (-1075 : ℤ) := by
  rw [underflowBound_eq, Format.underflowBound, show Format.binary64.minExponent = -1074 from rfl,
    div_eq_iff (by norm_num), ← zpow_add_one₀ (by norm_num)]
  norm_num

/-- `2 u < 1`: the side condition of `γ 2`, which complex multiplication needs. -/
theorem gammaValid_two : Rounding.GammaValid (unitRoundoff Float) 2 := by
  norm_num [Rounding.GammaValid, unitRoundoff_eq_two_zpow]

/-! ## The standard model

Each law is stated as the corresponding field of `LawfulRoundingROps Float`. -/

section StandardModel

theorem isFinite_add {a b : Float} (h : ROps.IsFinite (a + b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := add_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_iff, unpack_add] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_add _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem isFinite_sub {a b : Float} (h : ROps.IsFinite (a - b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := sub_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_iff, unpack_sub] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_sub _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem isFinite_mul {a b : Float} (h : ROps.IsFinite (a * b)) :
    ROps.IsFinite a ∧ ROps.IsFinite b := by
  have hc := mul_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_iff, unpack_mul] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_mul _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem add_error_le {a b : Float} (h : ROps.IsFinite (a + b)) :
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff Float * |toReal a + toReal b| := by
  have hc := add_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_iff, unpack_add] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, toReal_def, toReal_def, toReal_def, unpack_add, e]
  exact toReal_add_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem sub_error_le {a b : Float} (h : ROps.IsFinite (a - b)) :
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff Float * |toReal a - toReal b| := by
  have hc := sub_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_iff, unpack_sub] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, toReal_def, toReal_def, toReal_def, unpack_sub, e]
  exact toReal_sub_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem mul_error_le {a b : Float} (h : ROps.IsFinite (a * b)) :
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff Float * |toReal a * toReal b| + underflowBound Float := by
  have hc := mul_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_iff, unpack_mul] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, toReal_def, unpack_mul, e]
  exact toReal_mul_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem div_error_le {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b)
    (h : ROps.IsFinite (a / b)) :
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff Float * |toReal a / toReal b| + underflowBound Float := by
  have hc := div_isCanonical (spec := .binary64) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_iff, unpack_div] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, toReal_def, unpack_div, e]
  exact toReal_div_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) ha hb h

theorem isFinite_sqrt {a : Float} (h : ROps.IsFinite (ROps.sqrt a)) :
    ROps.IsFinite a := by
  have hc := sqrt_isCanonical (spec := .binary64) _ (unpack_isCanonical a)
  change ROps.IsFinite a.sqrt at h
  rw [isFinite_iff, unpack_sqrt] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_sqrt _ (unpack_isCanonical a) h

theorem sqrt_error_le {a : Float} (h : ROps.IsFinite (ROps.sqrt a)) :
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff Float * Real.sqrt (toReal a) + underflowBound Float := by
  have hc := sqrt_isCanonical (spec := .binary64) _ (unpack_isCanonical a)
  change ROps.IsFinite a.sqrt at h
  rw [isFinite_iff, unpack_sqrt] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  change |toReal a.sqrt - Real.sqrt (toReal a)| ≤ _
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, unpack_sqrt, e]
  exact toReal_sqrt_error_le _ (unpack_isCanonical a) h

end StandardModel

/-! ## Exact operations -/

section ExactOperations

theorem unpack_eq (a : Float) :
    a.toModel.unpack = UnpackedFloat.unpack .binary64 a.toModel.toBits.toBitVec := rfl

theorem unpack_zero : (0 : Float).toModel.unpack = .zero .positive := rfl

theorem toReal_zero : toReal (0 : Float) = 0 := by
  rw [toReal_def, unpack_zero]
  rfl

theorem isNaN_eq_false_of_isFinite {a : Float} (h : ROps.IsFinite a) :
    a.isNaN = false := by
  change a.toModel.unpack.IsFinite at h
  change a.toModel.unpack.isNaN = false
  generalize a.toModel.unpack = x at h ⊢
  cases x <;> simp_all [UnpackedFloat.IsFinite, UnpackedFloat.isFinite, UnpackedFloat.isNaN]

theorem zero_add_exact {a : Float} (h : ROps.IsFinite (0 + a)) :
    toReal (0 + a) = toReal a := by
  rw [isFinite_iff, unpack_add, unpack_zero] at h
  rw [toReal_def, toReal_def, unpack_add, unpack_zero]
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb h ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.add, unpack_pack_infinity, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | notANumber => simp [UnpackedFloat.add, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s =>
    simp only [UnpackedFloat.add]
    split <;> simp [UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.add]
    rw [unpack_pack_resign .binary64 _ hb.symm s]

theorem isFinite_neg {a : Float} : ROps.IsFinite (-a) ↔ ROps.IsFinite a := by
  rw [isFinite_iff, isFinite_iff, unpack_neg]
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.neg, unpack_pack_infinity, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | notANumber => simp [UnpackedFloat.neg, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | zero s => simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [unpack_pack_resign .binary64 _ hb.symm (-s)]
    rfl

theorem neg_exact {a : Float} (h : ROps.IsFinite a) : toReal (-a) = -toReal a := by
  rw [toReal_def, toReal_def, unpack_neg]
  rw [isFinite_iff] at h
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb h ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | notANumber => simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [unpack_pack_resign .binary64 _ hb.symm (-s)]
    simp only [UnpackedFloat.toReal, Sign.toReal_neg]
    ring

theorem isFinite_abs {a : Float} : ROps.IsFinite (ROps.abs a) ↔ ROps.IsFinite a := by
  change ROps.IsFinite a.abs ↔ _
  rw [isFinite_iff, isFinite_iff, unpack_abs]
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.abs, unpack_pack_infinity, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | notANumber => simp [UnpackedFloat.abs, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | zero s => simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [unpack_pack_resign .binary64 _ hb.symm .positive]
    rfl

theorem abs_exact {a : Float} (h : ROps.IsFinite a) :
    toReal (ROps.abs a) = |toReal a| := by
  change toReal a.abs = _
  rw [toReal_def, toReal_def, unpack_abs]
  rw [isFinite_iff] at h
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb h ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | notANumber => simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [unpack_pack_resign .binary64 _ hb.symm .positive]
    simp only [UnpackedFloat.toReal, abs_mul, Sign.abs_toReal, one_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ e)]
    simp [Sign.toReal]

theorem le_iff_toReal_le {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    a ≤ b ↔ toReal a ≤ toReal b := by
  simp only [LE.le, Float.le, decide_eq_true_eq]
  change a.toModel.unpack.le b.toModel.unpack = true ↔ _
  exact UnpackedFloat.le_iff_toReal_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) ha hb

theorem lt_iff_toReal_lt {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    a < b ↔ toReal a < toReal b := by
  simp only [LT.lt, Float.lt, decide_eq_true_eq]
  change a.toModel.unpack.lt b.toModel.unpack = true ↔ _
  exact UnpackedFloat.lt_iff_toReal_lt _ _ (unpack_isCanonical a) (unpack_isCanonical b) ha hb

theorem max_eq_of_isFinite {a b : Float} (hb : ROps.IsFinite b) :
    ROps.max a b = if a < b then b else a := by
  change (if b.isNaN then b else if a < b then b else a) = _
  rw [isNaN_eq_false_of_isFinite hb]
  simp

theorem min_eq_of_isFinite {a b : Float} (hb : ROps.IsFinite b) :
    ROps.min a b = if b < a then b else a := by
  change (if b.isNaN then b else if b < a then b else a) = _
  rw [isNaN_eq_false_of_isFinite hb]
  simp

theorem isFinite_max {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    ROps.IsFinite (ROps.max a b) := by
  rw [max_eq_of_isFinite hb]
  split <;> assumption

theorem max_exact {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.max a b) = max (toReal a) (toReal b) := by
  rw [max_eq_of_isFinite hb]
  split
  · next h => exact (max_eq_right (((lt_iff_toReal_lt ha hb).mp h).le)).symm
  · next h =>
    exact (max_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt ha hb).mpr h')))).symm

theorem isFinite_min {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    ROps.IsFinite (ROps.min a b) := by
  rw [min_eq_of_isFinite hb]
  split <;> assumption

theorem min_exact {a b : Float} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.min a b) = min (toReal a) (toReal b) := by
  rw [min_eq_of_isFinite hb]
  split
  · next h => exact (min_eq_right (((lt_iff_toReal_lt hb ha).mp h).le)).symm
  · next h =>
    exact (min_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt hb ha).mpr h')))).symm

end ExactOperations

/-! ## Decimal literals and `π` -/

section Literals

private theorem pow10_of_unpack {x : Float} {M : ℕ} {E : ℤ} {hM : 0 < M} {e : ℕ}
    (hx : x.toModel.unpack = .finite .positive M E hM) (hv : (M : ℝ) * 2 ^ E = 10 ^ e) :
    ROps.IsFinite x ∧ toReal x = 10 ^ e := by
  rw [isFinite_iff, toReal_def, hx]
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
  rw [isFinite_iff, toReal_def]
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
      have := mul_error_le h
      rwa [hxv, hyv, show (m : ℝ) * 10 ^ e = scientificValue m false e by
        simp [scientificValue]] at this
    · simp only [↓reduceIte] at h ⊢
      have := div_error_le hxf hyf h
      rwa [hxv, hyv, show (m : ℝ) / 10 ^ e = scientificValue m true e by
        simp [scientificValue, zpow_neg, div_eq_mul_inv]] at this
  · simp only [hfast, ↓reduceDIte] at h ⊢
    rw [isFinite_iff] at h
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
    rw [unitRoundoff_eq, underflowBound_eq, toReal_def]
    change |UnpackedFloat.toReal (UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64
      (UnpackedFloat.ofScientific .binary64 m _))) - _| ≤ _
    rw [e']
    exact this

private theorem unpack_pi :
    (ROps.pi : Float).toModel.unpack = .finite .positive 7074237752028440 (-51) (by norm_num) :=
  rfl

theorem isFinite_pi : ROps.IsFinite (ROps.pi : Float) := by
  rw [isFinite_iff, unpack_pi]
  rfl

theorem pi_error_le : |toReal (ROps.pi : Float) - Real.pi| ≤ unitRoundoff Float * Real.pi := by
  rw [unitRoundoff_eq_two_zpow, toReal_def, unpack_pi]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

end Literals

/-! ## The rounding family -/

section RoundingFamily

theorem unpack_pack_toModel_unpack (a : Float) :
    UnpackedFloat.unpack .binary64 (UnpackedFloat.pack .binary64 a.toModel.unpack) = a.toModel.unpack :=
  UnpackedFloat.unpack_pack_unpack _ _

theorem unpack_exactFloor_eq (a : Float) :
    (exactFloor a).toModel.unpack = floorToIntegral .binary64 a.toModel.unpack := by
  rw [unpack_exactFloor]
  exact unpack_pack_floorToIntegral _ (unpack_isCanonical a) fitsExponentRange_zero_binary64
    (unpack_pack_toModel_unpack a)

theorem unpack_exactCeil_eq (a : Float) :
    (exactCeil a).toModel.unpack = ceilToIntegral .binary64 a.toModel.unpack := by
  rw [unpack_exactCeil]
  exact unpack_pack_ceilToIntegral _ (unpack_isCanonical a) fitsExponentRange_zero_binary64
    (unpack_pack_toModel_unpack a)

theorem unpack_exactRound_eq (a : Float) :
    (exactRound a).toModel.unpack = roundToIntegral .binary64 a.toModel.unpack := by
  rw [unpack_exactRound]
  exact unpack_pack_roundToIntegral _ (unpack_isCanonical a) fitsExponentRange_zero_binary64
    (unpack_pack_toModel_unpack a)

theorem isFinite_floor {x : Float} : ROps.IsFinite (ROps.floor x) ↔ ROps.IsFinite x := by
  change ROps.IsFinite (exactFloor x) ↔ _
  rw [isFinite_iff, isFinite_iff, unpack_exactFloor_eq,
    isFinite_floorToIntegral _ (unpack_isCanonical x)]

theorem floor_exact {x : Float} (_hx : ROps.IsFinite x) :
    toReal (ROps.floor x) = (⌊toReal x⌋ : ℝ) := by
  change toReal (exactFloor x) = _
  simp only [toReal_def]
  rw [unpack_exactFloor_eq, toReal_floorToIntegral _ (unpack_isCanonical x)]

theorem isFinite_ceil {x : Float} : ROps.IsFinite (ROps.ceil x) ↔ ROps.IsFinite x := by
  change ROps.IsFinite (exactCeil x) ↔ _
  rw [isFinite_iff, isFinite_iff, unpack_exactCeil_eq,
    isFinite_ceilToIntegral _ (unpack_isCanonical x)]

theorem ceil_exact {x : Float} (_hx : ROps.IsFinite x) :
    toReal (ROps.ceil x) = (⌈toReal x⌉ : ℝ) := by
  change toReal (exactCeil x) = _
  simp only [toReal_def]
  rw [unpack_exactCeil_eq, toReal_ceilToIntegral _ (unpack_isCanonical x)]

theorem isFinite_round {x : Float} : ROps.IsFinite (ROps.round x) ↔ ROps.IsFinite x := by
  change ROps.IsFinite (exactRound x) ↔ _
  rw [isFinite_iff, isFinite_iff, unpack_exactRound_eq,
    isFinite_roundToIntegral _ (unpack_isCanonical x)]

theorem round_exact {x : Float} (_hx : ROps.IsFinite x) :
    toReal (ROps.round x) = (realRound (toReal x) : ℝ) := by
  change toReal (exactRound x) = _
  simp only [toReal_def]
  rw [unpack_exactRound_eq, toReal_roundToIntegral _ (unpack_isCanonical x)]
  unfold realRound
  split_ifs <;> simp

theorem sub_floor_exact {x : Float} (hx : ROps.IsFinite x) (h0 : 0 ≤ toReal x) :
    toReal (x - ROps.floor x) = toReal x - (⌊toReal x⌋ : ℝ) := by
  change toReal (x - exactFloor x) = _
  have hxf : x.toModel.unpack.IsFinite := by rwa [isFinite_iff] at hx
  have h0' : 0 ≤ x.toModel.unpack.toReal := h0
  simp only [toReal_def]
  rw [unpack_sub, unpack_exactFloor_eq,
    unpack_pack_sub_floorToIntegral _ (unpack_isCanonical x) hxf h0' fitsExponentRange_zero_binary64,
    toReal_sub_floorToIntegral _ (unpack_isCanonical x) hxf h0']

theorem floorInt_exact {x : Float} (_hx : ROps.IsFinite x) :
    ROps.floorInt x = ⌊toReal x⌋ := by
  change x.toModel.unpack.floorInt = _
  exact floorInt_eq_floor _

private theorem unpack_one : (1 : Float).toModel.unpack =
    .finite .positive 4503599627370496 (-52) (by norm_num) := rfl

theorem isFinite_one : ROps.IsFinite (1 : Float) := by
  rw [isFinite_iff, unpack_one]; rfl

theorem toReal_one : toReal (1 : Float) = 1 := by
  rw [toReal_def, unpack_one]
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [show ((4503599627370496 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  norm_num

private theorem unpack_two63 : two63.toModel.unpack =
    .finite .positive 4503599627370496 (11) (by norm_num) := rfl

private theorem isFinite_two63 : ROps.IsFinite two63 := by
  rw [isFinite_iff, unpack_two63]; rfl

private theorem toReal_two63 : toReal two63 = 2 ^ 63 := by
  rw [toReal_def, unpack_two63]
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [show ((4503599627370496 : ℕ) : ℝ) = 2 ^ (52 : ℤ) by norm_num, ← zpow_add₀ (by norm_num)]
  norm_num

theorem cellIndex_exact {x : Float} {n : ℕ} (hx : ROps.IsFinite x) :
    (((ROps.cellIndex x n : Fin (n + 1)) : ℕ) : ℤ) = max 0 (min ⌊toReal x⌋ (n : ℤ)) := by
  change (((cellIndex x n : Fin (n + 1)) : ℕ) : ℤ) = _
  have hfl : floorInt x = ⌊toReal x⌋ := floorInt_exact hx
  unfold cellIndex
  by_cases h1 : 1 ≤ x
  · have h1' : 1 ≤ toReal x := by
      have := (le_iff_toReal_le isFinite_one hx).mp h1
      rwa [toReal_one] at this
    have hge : 1 ≤ ⌊toReal x⌋ := Int.le_floor.mpr (by simpa using h1')
    simp only [h1, ↓reduceIte]
    by_cases h2 : x < two63
    · have h2' : toReal x < 2 ^ 63 := by
        have := (lt_iff_toReal_lt hx isFinite_two63).mp h2
        rwa [toReal_two63] at this
      have h3 : x.toUInt64.toNat = (⌊toReal x⌋).toNat :=
        toNat_toUInt64_eq_floor x.toModel.unpack h1' h2'
      simp only [h2, ↓reduceIte]
      rw [h3]
      omega
    · simp only [h2, ↓reduceIte, show x.isFinite = true from hx]
      rw [hfl]
      omega
  · have h1' : ¬ 1 ≤ toReal x := by
      intro h
      exact h1 ((le_iff_toReal_le isFinite_one hx).mpr (by rwa [toReal_one]))
    have hlt : ⌊toReal x⌋ < 1 := Int.floor_lt.mpr (by simpa using not_le.mp h1')
    simp only [h1, ↓reduceIte]
    omega

theorem cellIndex_of_isNaN {x : Float} {n : ℕ} (h : ROps.isNaN x = true) :
    ((ROps.cellIndex x n : Fin (n + 1)) : ℕ) = 0 := by
  change ((cellIndex x n : Fin (n + 1)) : ℕ) = 0
  have hu : x.toModel.unpack = .notANumber := by
    change x.toModel.unpack.isNaN = true at h
    generalize x.toModel.unpack = u at h ⊢
    cases u <;> simp_all [UnpackedFloat.isNaN]
  have h1 : ¬ 1 ≤ x := by
    intro h1
    simp only [LE.le, Float.le, decide_eq_true_eq] at h1
    change (1 : Float).toModel.unpack.le x.toModel.unpack = true at h1
    rw [hu, unpack_one] at h1
    simp [UnpackedFloat.le, UnpackedFloat.compare] at h1
  unfold cellIndex
  simp only [h1, ↓reduceIte]

end RoundingFamily

end NumLean.Float

namespace NumLean

/-- `Float` satisfies the standard model of floating-point arithmetic (Higham §2.2) with
`u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`, for every IEEE-conforming evaluation. Proved
from Lean core's logical model `Float.Model`; the compiled code calls the C operators, which Lean
already trusts to match the model. -/
instance : LawfulRoundingROps Float where
  isRoundingModel :=
    { u_nonneg := (by rw [Float.unitRoundoff_eq_two_zpow]; positivity)
      η_nonneg := (by rw [Float.underflowBound_eq_two_zpow]; positivity)
      isFinite_add := NumLean.Float.isFinite_add
      isFinite_sub := NumLean.Float.isFinite_sub
      isFinite_mul := NumLean.Float.isFinite_mul
      add_error_le := NumLean.Float.add_error_le
      sub_error_le := NumLean.Float.sub_error_le
      mul_error_le := NumLean.Float.mul_error_le
      div_error_le := NumLean.Float.div_error_le
      toReal_zero := NumLean.Float.toReal_zero
      zero_add_exact := NumLean.Float.zero_add_exact }
  isFinite_sqrt := NumLean.Float.isFinite_sqrt
  sqrt_error_le := NumLean.Float.sqrt_error_le
  toReal_one := NumLean.Float.toReal_one
  isFinite_neg := NumLean.Float.isFinite_neg
  neg_exact := NumLean.Float.neg_exact
  isFinite_abs := NumLean.Float.isFinite_abs
  abs_exact := NumLean.Float.abs_exact
  le_iff_toReal_le := NumLean.Float.le_iff_toReal_le
  lt_iff_toReal_lt := NumLean.Float.lt_iff_toReal_lt
  isFinite_max := NumLean.Float.isFinite_max
  max_exact := NumLean.Float.max_exact
  isFinite_min := NumLean.Float.isFinite_min
  min_exact := NumLean.Float.min_exact
  isFinite_floor := NumLean.Float.isFinite_floor
  floor_exact := NumLean.Float.floor_exact
  isFinite_ceil := NumLean.Float.isFinite_ceil
  ceil_exact := NumLean.Float.ceil_exact
  isFinite_round := NumLean.Float.isFinite_round
  round_exact := NumLean.Float.round_exact
  sub_floor_exact := NumLean.Float.sub_floor_exact
  floorInt_exact := NumLean.Float.floorInt_exact
  cellIndex_exact := NumLean.Float.cellIndex_exact
  cellIndex_of_isNaN := NumLean.Float.cellIndex_of_isNaN
  ofScientific_error_le := NumLean.Float.ofScientific_error_le
  isFinite_pi := NumLean.Float.isFinite_pi
  pi_error_le := NumLean.Float.pi_error_le

end NumLean
