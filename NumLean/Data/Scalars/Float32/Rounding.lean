module

public import NumLean.Data.Scalars.IEEE
public import NumLean.Data.Scalars.Float32.Algebra
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.IntervalCases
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

/-! ## The standard model

Each law is stated as the corresponding field of `LawfulRoundingROps Float32`. -/

section StandardModel

theorem isFinite_add {a b : Float32} (h : ROps.isFinite (a + b) = true) :
    ROps.isFinite a = true ∧ ROps.isFinite b = true := by
  have hc := add_isCanonical (spec := .binary32) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_add] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_add _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem isFinite_sub {a b : Float32} (h : ROps.isFinite (a - b) = true) :
    ROps.isFinite a = true ∧ ROps.isFinite b = true := by
  have hc := sub_isCanonical (spec := .binary32) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_sub] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_sub _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem isFinite_mul {a b : Float32} (h : ROps.isFinite (a * b) = true) :
    ROps.isFinite a = true ∧ ROps.isFinite b = true := by
  have hc := mul_isCanonical (spec := .binary32) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_mul] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_mul _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem add_error_le {a b : Float32} (h : ROps.isFinite (a + b) = true) :
    |toReal (a + b) - (toReal a + toReal b)| ≤ unitRoundoff Float32 * |toReal a + toReal b| := by
  have hc := add_isCanonical (spec := .binary32) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_add] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, toReal_def, toReal_def, toReal_def, unpack_add, e]
  exact toReal_add_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem sub_error_le {a b : Float32} (h : ROps.isFinite (a - b) = true) :
    |toReal (a - b) - (toReal a - toReal b)| ≤ unitRoundoff Float32 * |toReal a - toReal b| := by
  have hc := sub_isCanonical (spec := .binary32) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_sub] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, toReal_def, toReal_def, toReal_def, unpack_sub, e]
  exact toReal_sub_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem mul_error_le {a b : Float32} (h : ROps.isFinite (a * b) = true) :
    |toReal (a * b) - toReal a * toReal b| ≤
      unitRoundoff Float32 * |toReal a * toReal b| + underflowBound Float32 := by
  have hc := mul_isCanonical (spec := .binary32) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_mul] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, toReal_def, unpack_mul, e]
  exact toReal_mul_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) h

theorem div_error_le {a b : Float32} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true)
    (h : ROps.isFinite (a / b) = true) :
    |toReal (a / b) - toReal a / toReal b| ≤
      unitRoundoff Float32 * |toReal a / toReal b| + underflowBound Float32 := by
  have hc := div_isCanonical (spec := .binary32) _ _ (unpack_isCanonical a) (unpack_isCanonical b)
  rw [isFinite_eq, unpack_div] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, toReal_def, unpack_div, e]
  exact toReal_div_error_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) ha hb h

theorem isFinite_sqrt {a : Float32} (h : ROps.isFinite (ROps.sqrt a) = true) :
    ROps.isFinite a = true := by
  have hc := sqrt_isCanonical (spec := .binary32) _ (unpack_isCanonical a)
  change ROps.isFinite a.sqrt = true at h
  rw [isFinite_eq, unpack_sqrt] at h
  rw [unpack_pack_of_isFinite hc h] at h
  exact isFinite_of_isFinite_sqrt _ (unpack_isCanonical a) h

theorem sqrt_error_le {a : Float32} (h : ROps.isFinite (ROps.sqrt a) = true) :
    |toReal (ROps.sqrt a) - Real.sqrt (toReal a)| ≤
      unitRoundoff Float32 * Real.sqrt (toReal a) + underflowBound Float32 := by
  have hc := sqrt_isCanonical (spec := .binary32) _ (unpack_isCanonical a)
  change ROps.isFinite a.sqrt = true at h
  rw [isFinite_eq, unpack_sqrt] at h
  have e := unpack_pack_of_isFinite hc h
  rw [e] at h
  change |toReal a.sqrt - Real.sqrt (toReal a)| ≤ _
  rw [unitRoundoff_eq, underflowBound_eq, toReal_def, toReal_def, unpack_sqrt, e]
  exact toReal_sqrt_error_le _ (unpack_isCanonical a) h

end StandardModel

/-! ## Exact operations -/

section ExactOperations

theorem unpack_eq (a : Float32) :
    a.toModel.unpack = UnpackedFloat.unpack .binary32 a.toModel.toBits.toBitVec := rfl

theorem unpack_zero : (0 : Float32).toModel.unpack = .zero .positive := rfl

theorem toReal_zero : toReal (0 : Float32) = 0 := by
  rw [toReal_def, unpack_zero]
  rfl

theorem isNaN_eq_false_of_isFinite {a : Float32} (h : ROps.isFinite a = true) :
    a.isNaN = false := by
  change a.toModel.unpack.isFinite = true at h
  change a.toModel.unpack.isNaN = false
  generalize a.toModel.unpack = x at h ⊢
  cases x <;> simp_all [UnpackedFloat.isFinite, UnpackedFloat.isNaN]

theorem zero_add_exact {a : Float32} (h : ROps.isFinite (0 + a) = true) :
    toReal (0 + a) = toReal a := by
  rw [isFinite_eq, unpack_add, unpack_zero] at h
  rw [toReal_def, toReal_def, unpack_add, unpack_zero]
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb h ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.add, unpack_pack_infinity, UnpackedFloat.isFinite] at h
  | notANumber => simp [UnpackedFloat.add, unpack_pack_nan, UnpackedFloat.isFinite] at h
  | zero s =>
    simp only [UnpackedFloat.add]
    split <;> simp [UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.add]
    rw [unpack_pack_resign .binary32 _ hb.symm s]

theorem isFinite_neg {a : Float32} : ROps.isFinite (-a) = ROps.isFinite a := by
  rw [isFinite_eq, isFinite_eq, unpack_neg]
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.neg, unpack_pack_infinity, UnpackedFloat.isFinite]
  | notANumber => simp [UnpackedFloat.neg, unpack_pack_nan, UnpackedFloat.isFinite]
  | zero s => simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [unpack_pack_resign .binary32 _ hb.symm (-s)]
    rfl

theorem neg_exact {a : Float32} (h : ROps.isFinite a = true) : toReal (-a) = -toReal a := by
  rw [toReal_def, toReal_def, unpack_neg]
  rw [isFinite_eq] at h
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb h ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.isFinite] at h
  | notANumber => simp [UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [unpack_pack_resign .binary32 _ hb.symm (-s)]
    simp only [UnpackedFloat.toReal, Sign.toReal_neg]
    ring

theorem isFinite_abs {a : Float32} : ROps.isFinite (ROps.abs a) = ROps.isFinite a := by
  change ROps.isFinite a.abs = _
  rw [isFinite_eq, isFinite_eq, unpack_abs]
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.abs, unpack_pack_infinity, UnpackedFloat.isFinite]
  | notANumber => simp [UnpackedFloat.abs, unpack_pack_nan, UnpackedFloat.isFinite]
  | zero s => simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [unpack_pack_resign .binary32 _ hb.symm .positive]
    rfl

theorem abs_exact {a : Float32} (h : ROps.isFinite a = true) :
    toReal (ROps.abs a) = |toReal a| := by
  change toReal a.abs = _
  rw [toReal_def, toReal_def, unpack_abs]
  rw [isFinite_eq] at h
  have hb := unpack_eq a
  generalize a.toModel.unpack = x at hb h ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.isFinite] at h
  | notANumber => simp [UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [unpack_pack_resign .binary32 _ hb.symm .positive]
    simp only [UnpackedFloat.toReal, abs_mul, Sign.abs_toReal, one_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m), abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ e)]
    simp [Sign.toReal]

theorem le_iff_toReal_le {a b : Float32} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true) :
    a ≤ b ↔ toReal a ≤ toReal b := by
  simp only [LE.le, Float32.le, decide_eq_true_eq]
  change a.toModel.unpack.le b.toModel.unpack = true ↔ _
  exact UnpackedFloat.le_iff_toReal_le _ _ (unpack_isCanonical a) (unpack_isCanonical b) ha hb

theorem lt_iff_toReal_lt {a b : Float32} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true) :
    a < b ↔ toReal a < toReal b := by
  simp only [LT.lt, Float32.lt, decide_eq_true_eq]
  change a.toModel.unpack.lt b.toModel.unpack = true ↔ _
  exact UnpackedFloat.lt_iff_toReal_lt _ _ (unpack_isCanonical a) (unpack_isCanonical b) ha hb

theorem max_eq_of_isFinite {a b : Float32} (hb : ROps.isFinite b = true) :
    ROps.max a b = if a < b then b else a := by
  change (if b.isNaN then b else if a < b then b else a) = _
  rw [isNaN_eq_false_of_isFinite hb]
  simp

theorem min_eq_of_isFinite {a b : Float32} (hb : ROps.isFinite b = true) :
    ROps.min a b = if b < a then b else a := by
  change (if b.isNaN then b else if b < a then b else a) = _
  rw [isNaN_eq_false_of_isFinite hb]
  simp

theorem isFinite_max {a b : Float32} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true) :
    ROps.isFinite (ROps.max a b) = true := by
  rw [max_eq_of_isFinite hb]
  split <;> assumption

theorem max_exact {a b : Float32} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true) :
    toReal (ROps.max a b) = max (toReal a) (toReal b) := by
  rw [max_eq_of_isFinite hb]
  split
  · next h => exact (max_eq_right (((lt_iff_toReal_lt ha hb).mp h).le)).symm
  · next h =>
    exact (max_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt ha hb).mpr h')))).symm

theorem isFinite_min {a b : Float32} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true) :
    ROps.isFinite (ROps.min a b) = true := by
  rw [min_eq_of_isFinite hb]
  split <;> assumption

theorem min_exact {a b : Float32} (ha : ROps.isFinite a = true) (hb : ROps.isFinite b = true) :
    toReal (ROps.min a b) = min (toReal a) (toReal b) := by
  rw [min_eq_of_isFinite hb]
  split
  · next h => exact (min_eq_right (((lt_iff_toReal_lt hb ha).mp h).le)).symm
  · next h =>
    exact (min_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt hb ha).mpr h')))).symm

end ExactOperations

/-! ## Decimal literals and `π` -/

section Literals

private theorem eta_aux (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (h : 4 * b ≤ a) :
    2 * a⁻¹ ≤ b⁻¹ / 2 := by
  rw [show 2 * a⁻¹ = 2 / a by ring, show b⁻¹ / 2 = 1 / (2 * b) by field_simp,
    div_le_div_iff₀ ha (by positivity)]
  linarith

private theorem pow10_bound (k n : ℕ) (h : k + 2 ≤ n) : (4 : ℝ) * 2 ^ k ≤ 10 ^ n := by
  rw [show (4 : ℝ) = 2 ^ 2 by norm_num, ← pow_add]
  exact le_trans (pow_le_pow_left₀ (by norm_num) (by norm_num) _)
    (pow_le_pow_right₀ (by norm_num) (by omega))

private theorem pow10_of_unpack {x : Float32} {M : ℕ} {E : ℤ} {hM : 0 < M} {e : ℕ}
    (hx : x.toModel.unpack = .finite .positive M E hM) (hv : (M : ℝ) * 2 ^ E = 10 ^ e) :
    ROps.isFinite x = true ∧ toReal x = 10 ^ e := by
  rw [isFinite_eq, toReal_def, hx]
  exact ⟨rfl, by simpa [UnpackedFloat.toReal, Sign.toReal] using hv⟩

/-- The table of exact powers of ten used by `Float32.ofScientific`. -/
private theorem pow10 (e : ℕ) (h : e ≤ 10) (h' : e < Float32.exactlyRepresentablePowersOfTen.size) :
    ROps.isFinite (Float32.exactlyRepresentablePowersOfTen[e]'h') = true ∧
      toReal (Float32.exactlyRepresentablePowersOfTen[e]'h') = 10 ^ e := by
  interval_cases e
  · exact pow10_of_unpack (M := 8388608) (E := -23) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 10485760) (E := -20) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 13107200) (E := -17) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 16384000) (E := -14) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 10240000) (E := -10) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 12800000) (E := -7) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 16000000) (E := -4) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 10000000) (E := 0) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 12500000) (E := 3) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 15625000) (E := 6) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)
  · exact pow10_of_unpack (M := 9765625) (E := 10) (hM := by norm_num)
      (by simp only [Float32.exactlyRepresentablePowersOfTen, List.getElem_toArray,
        List.getElem_cons_succ, List.getElem_cons_zero]; rfl) (by norm_num)

/-- `n` converts exactly for `n < 2^24`. -/
private theorem ofNat_small (n : ℕ) (hn : n < 2 ^ 24) :
    ROps.isFinite n.toUInt64.toFloat32 = true ∧ toReal n.toUInt64.toFloat32 = n := by
  have hn' : n.toUInt64.toNat = n := by
    simp only [Nat.toUInt64]; exact Nat.mod_eq_of_lt (by omega)
  have hlog : n.log2 + 1 ≤ Format.binary32.mantissaBits := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; simp [Format.mantissaBits]
    · have := (Nat.log2_lt h.ne').mpr (show n < 2 ^ 24 from hn)
      simp only [Format.mantissaBits]; omega
  have hc := ofNat_isCanonical (spec := .binary32) n
  have hv := ofNat_exact (spec := .binary32) n hlog
  have hfin := isFinite_ofNat (spec := .binary32) n
  rw [isFinite_eq, toReal_def]
  change (UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
    (UnpackedFloat.ofNat .binary32 n.toUInt64.toNat))).isFinite = true ∧
    UnpackedFloat.toReal (UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.ofNat .binary32 n.toUInt64.toNat))) = _
  rw [hn']
  generalize hx : UnpackedFloat.ofNat .binary32 n = x at hc hv hfin ⊢
  cases x with
  | infinity s => simp [UnpackedFloat.isFinite] at hfin
  | notANumber => simp [UnpackedFloat.isFinite] at hfin
  | zero s => exact ⟨by rw [unpack_pack_zero]; rfl, by rw [unpack_pack_zero]; exact hv⟩
  | finite s m e hm =>
    have hu := unpack_pack_finite_of_lt hc 24 ?_
      (by norm_num [Format.exponentBias, Format.mantissaBits])
    · rw [hu]; exact ⟨rfl, hv⟩
    · have : Sign.toReal s * m * 2 ^ e = (n : ℝ) := hv
      have hpos : (0 : ℝ) < m * 2 ^ e := by positivity
      have hs : Sign.toReal s = 1 := by
        cases s
        · simp [Sign.toReal] at this; nlinarith [(by positivity : (0 : ℝ) ≤ n)]
        · rfl
      rw [hs, one_mul] at this
      rw [this]; exact_mod_cast (show n < 2 ^ 24 from hn)

theorem ofScientific_error_le {m : ℕ} {s : Bool} {e : ℕ}
    (h : ROps.isFinite (OfScientific.ofScientific m s e : Float32) = true) :
    |toReal (OfScientific.ofScientific m s e : Float32) - scientificValue m s e| ≤
      unitRoundoff Float32 * |scientificValue m s e| + underflowBound Float32 := by
  change ROps.isFinite (Float32.ofScientific m s e) = true at h
  change |toReal (Float32.ofScientific m s e) - scientificValue m s e| ≤ _
  unfold Float32.ofScientific at h ⊢
  by_cases hfast : m < 2 ^ 23 ∧ e ≤ 10
  · simp only [hfast, and_self, ↓reduceDIte] at h ⊢
    obtain ⟨hxf, hxv⟩ := ofNat_small m (lt_of_lt_of_le hfast.1 (by norm_num))
    obtain ⟨hyf, hyv⟩ := pow10 e hfast.2 (by
      simp [Float32.exactlyRepresentablePowersOfTen]; omega)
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
    rw [isFinite_eq] at h
    change (UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.ofScientific .binary32 m _))).isFinite = true at h
    have hc := ofScientific_isCanonical (spec := .binary32) m
      (if s = true then Int.negOfNat e else Int.ofNat e)
    have e' := unpack_pack_of_isFinite hc h
    rw [e'] at h
    have hη : 2 * (10 : ℝ) ^ (-((2 ^ Format.binary32.exponentBits : ℕ) + 1 : ℤ)) ≤
        (2 : ℝ) ^ Format.binary32.minExponent / 2 := by
      have h : (4 : ℝ) * 2 ^ 149 ≤ 10 ^ 257 := pow10_bound 149 257 (by norm_num)
      have := eta_aux _ _ (by positivity) (by positivity) h
      convert this using 1 <;> norm_num [Format.minExponent, Format.mantissaBits, zpow_neg]
    have := toReal_ofScientific_error_le (spec := .binary32) m
      (if s = true then Int.negOfNat e else Int.ofNat e) hη h
    have hsv : (m : ℝ) * 10 ^ (if s = true then Int.negOfNat e else Int.ofNat e) =
        scientificValue m s e := by
      cases s <;> simp [scientificValue, Int.negOfNat_eq]
    rw [hsv] at this
    rw [unitRoundoff_eq, underflowBound_eq, toReal_def]
    change |UnpackedFloat.toReal (UnpackedFloat.unpack .binary32 (UnpackedFloat.pack .binary32
      (UnpackedFloat.ofScientific .binary32 m _))) - _| ≤ _
    rw [e']
    exact this

private theorem unpack_pi :
    (ROps.pi : Float32).toModel.unpack = .finite .positive 13176795 (-22) (by norm_num) :=
  rfl

theorem isFinite_pi : ROps.isFinite (ROps.pi : Float32) = true := by
  rw [isFinite_eq, unpack_pi]
  rfl

theorem pi_error_le : |toReal (ROps.pi : Float32) - Real.pi| ≤ unitRoundoff Float32 * Real.pi := by
  rw [unitRoundoff_eq_two_zpow, toReal_def, unpack_pi]
  have h1 := Real.pi_gt_d20
  have h2 := Real.pi_lt_d20
  simp only [UnpackedFloat.toReal, Sign.toReal, one_mul]
  rw [abs_le]
  constructor <;> norm_num <;> nlinarith

end Literals

end NumLean.Float32
