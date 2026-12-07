/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary

@[expose] public section

/-!
# Exact operations

The exact operations `neg`, `abs`, `max` and `min`, the comparisons, and `isNaN`, stated as the
corresponding fields of `LawfulRoundingROps`; and adding a zero is exact
(`Internal.IEEEBinary.addZeroExact`, the proof of `AddZeroExact.of_ieeeBinary`).

It serves `Rounding/Instances.lean` (through `OfIEEEBinary.lean`).
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

theorem isNaN_eq_false_of_isFinite {a : F} (h : ROps.IsFinite a) : ROps.isNaN a = false := by
  rw [isNaN_eq]
  rw [isFinite_iff] at h
  generalize unpack a = x at h
  cases x <;> simp_all [UnpackedFloat.IsFinite, UnpackedFloat.isFinite, UnpackedFloat.isNaN]

theorem toReal_zero_add {a : F} (h : ROps.IsFinite (0 + a)) : toReal (0 + a) = toReal a := by
  rw [isFinite_iff, unpack_add, unpack_zero] at h
  rw [toReal_def, toReal_def, unpack_add, unpack_zero]
  cases hx : unpack a with
  | infinity s =>
    rw [hx] at h
    simp [UnpackedFloat.add, unpack_pack_infinity, UnpackedFloat.IsFinite,
      UnpackedFloat.isFinite] at h
  | notANumber =>
    rw [hx] at h
    simp [UnpackedFloat.add, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s =>
    simp only [UnpackedFloat.add]
    split <;> simp [UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.add]
    rw [IEEEBinary.unpack_pack_resign hx s]

theorem isFinite_neg {a : F} : ROps.IsFinite (-a) ↔ ROps.IsFinite a := by
  rw [isFinite_iff, isFinite_iff, unpack_neg]
  cases hx : unpack a with
  | infinity s =>
    simp [UnpackedFloat.neg, unpack_pack_infinity, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | notANumber =>
    simp [UnpackedFloat.neg, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | zero s =>
    simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [IEEEBinary.unpack_pack_resign hx (-s)]
    rfl

theorem toReal_neg {a : F} (h : ROps.IsFinite a) : toReal (-a) = -toReal a := by
  rw [toReal_def, toReal_def, unpack_neg]
  rw [isFinite_iff] at h
  cases hx : unpack a with
  | infinity s => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | notANumber => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.neg, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.neg]
    rw [IEEEBinary.unpack_pack_resign hx (-s)]
    simp only [UnpackedFloat.toReal, Sign.toReal_neg]
    ring

theorem isFinite_abs {a : F} : ROps.IsFinite (ROps.abs a) ↔ ROps.IsFinite a := by
  rw [isFinite_iff, isFinite_iff, unpack_abs]
  cases hx : unpack a with
  | infinity s =>
    simp [UnpackedFloat.abs, unpack_pack_infinity, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | notANumber =>
    simp [UnpackedFloat.abs, unpack_pack_nan, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | zero s =>
    simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.IsFinite, UnpackedFloat.isFinite]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [IEEEBinary.unpack_pack_resign hx .positive]
    rfl

theorem toReal_abs {a : F} (h : ROps.IsFinite a) : toReal (ROps.abs a) = |toReal a| := by
  rw [toReal_def, toReal_def, unpack_abs]
  rw [isFinite_iff] at h
  cases hx : unpack a with
  | infinity s => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | notANumber => simp [hx, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s => simp [UnpackedFloat.abs, unpack_pack_zero, UnpackedFloat.toReal]
  | finite s m e hm =>
    simp only [UnpackedFloat.abs]
    rw [IEEEBinary.unpack_pack_resign hx .positive]
    simp only [UnpackedFloat.toReal, abs_mul, Sign.abs_toReal, one_mul]
    rw [abs_of_nonneg (by positivity : (0 : ℝ) ≤ m),
      abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 ^ e)]
    simp [Sign.toReal]

theorem le_iff_toReal_le {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    a ≤ b ↔ toReal a ≤ toReal b := by
  rw [le_iff, toReal_def, toReal_def]
  exact UnpackedFloat.le_iff_toReal_le _ _ (unpack_isCanonical a) (unpack_isCanonical b)
    ((isFinite_iff a).mp ha) ((isFinite_iff b).mp hb)

theorem lt_iff_toReal_lt {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    a < b ↔ toReal a < toReal b := by
  rw [lt_iff, toReal_def, toReal_def]
  exact UnpackedFloat.lt_iff_toReal_lt _ _ (unpack_isCanonical a) (unpack_isCanonical b)
    ((isFinite_iff a).mp ha) ((isFinite_iff b).mp hb)

theorem max_eq_of_isFinite {a b : F} (hb : ROps.IsFinite b) :
    ROps.max a b = if a < b then b else a := by
  rw [max_def, isNaN_eq_false_of_isFinite hb]
  simp

theorem min_eq_of_isFinite {a b : F} (hb : ROps.IsFinite b) :
    ROps.min a b = if b < a then b else a := by
  rw [min_def, isNaN_eq_false_of_isFinite hb]
  simp

theorem isFinite_max {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    ROps.IsFinite (ROps.max a b) := by
  rw [max_eq_of_isFinite hb]
  split <;> assumption

theorem toReal_max {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.max a b) = max (toReal a) (toReal b) := by
  rw [max_eq_of_isFinite hb]
  split
  · next h => exact (max_eq_right (((lt_iff_toReal_lt ha hb).mp h).le)).symm
  · next h =>
    exact (max_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt ha hb).mpr h')))).symm

theorem isFinite_min {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    ROps.IsFinite (ROps.min a b) := by
  rw [min_eq_of_isFinite hb]
  split <;> assumption

theorem toReal_min {a b : F} (ha : ROps.IsFinite a) (hb : ROps.IsFinite b) :
    toReal (ROps.min a b) = min (toReal a) (toReal b) := by
  rw [min_eq_of_isFinite hb]
  split
  · next h => exact (min_eq_right (((lt_iff_toReal_lt hb ha).mp h).le)).symm
  · next h =>
    exact (min_eq_left (not_lt.mp (fun h' => h ((lt_iff_toReal_lt hb ha).mpr h')))).symm

end IEEEBinary

namespace Internal.IEEEBinary

open Float.Model NumLean.IEEEBinary

/-- A finite unpacked float is not zero. -/
theorem toReal_finite_ne_zero (s : UnpackedFloat.Sign) (m : ℕ) (e : ℤ) (hm : 0 < m) :
    (UnpackedFloat.finite s m e hm).toReal ≠ 0 := by
  have hm' : (m : ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  have h2 : (2 : ℝ) ^ e ≠ 0 := zpow_ne_zero _ (by norm_num)
  cases s <;> simp [UnpackedFloat.toReal, UnpackedFloat.Sign.toReal, hm', h2]

/-- **Adding a zero is exact on IEEE floats.** -/
theorem addZeroExact {F : Type} [ROps F] [IEEEBinary F] : AddZeroExact F := by
  intro a b h
  rw [isFinite_iff, unpack_add] at h
  rw [toReal_def, toReal_def, toReal_def, unpack_add]
  cases ha : unpack a with
  | notANumber =>
    rw [ha] at h
    simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | infinity s =>
    rw [ha] at h
    cases hb : unpack b with
    | infinity s' =>
      rw [hb] at h
      simp only [UnpackedFloat.add] at h
      split at h <;> simp [UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | _ =>
      rw [hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
  | zero s =>
    cases hb : unpack b with
    | notANumber =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | infinity s' =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | zero s' =>
      simp only [UnpackedFloat.add]
      split <;> simp [UnpackedFloat.toReal]
    | finite s' m e hm =>
      simp only [UnpackedFloat.add]
      rw [IEEEBinary.unpack_pack_resign hb s']
      exact ⟨fun _ => rfl, fun h0 => absurd h0 (toReal_finite_ne_zero s' m e hm)⟩
  | finite s m e hm =>
    cases hb : unpack b with
    | notANumber =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | infinity s' =>
      rw [ha, hb] at h
      simp [UnpackedFloat.add, UnpackedFloat.IsFinite, UnpackedFloat.isFinite] at h
    | zero s' =>
      simp only [UnpackedFloat.add]
      rw [IEEEBinary.unpack_pack_resign ha s]
      exact ⟨fun h0 => absurd h0 (toReal_finite_ne_zero s m e hm), fun _ => rfl⟩
    | finite s' m' e' hm' =>
      exact ⟨fun h0 => absurd h0 (toReal_finite_ne_zero s m e hm),
        fun h0 => absurd h0 (toReal_finite_ne_zero s' m' e' hm')⟩

end Internal.IEEEBinary

end NumLean
