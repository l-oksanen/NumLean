/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Constants
public import NumLean.Rounding.Internal.IEEE.ExactOps

@[expose] public section

/-!
# The rounding family

`floor`, `ceil`, `round`, `floorInt` and `cellIndex`, stated as the corresponding fields of
`LawfulRoundingROps`.

It serves `Rounding/Instances.lean` (through `OfIEEEBinary.lean`).
-/

namespace NumLean

open Float.Model

namespace IEEEBinary

open UnpackedFloat

variable {F : Type} [ROps F] [IEEEBinary F]

theorem unpack_floor_eq (x : F) :
    unpack (ROps.floor x) = UnpackedFloat.floorToIntegral (format F) (unpack x) := by
  rw [unpack_floor]
  exact unpack_pack_floorToIntegral _ (unpack_isCanonical x) (fitsExponentRange_zero (F := F))
    (unpack_pack_unpack x)

theorem unpack_ceil_eq (x : F) :
    unpack (ROps.ceil x) = UnpackedFloat.ceilToIntegral (format F) (unpack x) := by
  rw [unpack_ceil]
  exact unpack_pack_ceilToIntegral _ (unpack_isCanonical x) (fitsExponentRange_zero (F := F))
    (unpack_pack_unpack x)

theorem unpack_round_eq (x : F) :
    unpack (ROps.round x) = UnpackedFloat.roundToIntegral (format F) (unpack x) := by
  rw [unpack_round]
  exact unpack_pack_roundToIntegral _ (unpack_isCanonical x) (fitsExponentRange_zero (F := F))
    (unpack_pack_unpack x)

theorem isFinite_floor {x : F} : ROps.IsFinite (ROps.floor x) ↔ ROps.IsFinite x := by
  rw [isFinite_iff, isFinite_iff, unpack_floor_eq,
    isFinite_floorToIntegral _ (unpack_isCanonical x)]

theorem toReal_floor {x : F} (_hx : ROps.IsFinite x) :
    toReal (ROps.floor x) = (⌊toReal x⌋ : ℝ) := by
  simp only [toReal_def]
  rw [unpack_floor_eq, toReal_floorToIntegral _ (unpack_isCanonical x)]

theorem isFinite_ceil {x : F} : ROps.IsFinite (ROps.ceil x) ↔ ROps.IsFinite x := by
  rw [isFinite_iff, isFinite_iff, unpack_ceil_eq,
    isFinite_ceilToIntegral _ (unpack_isCanonical x)]

theorem toReal_ceil {x : F} (_hx : ROps.IsFinite x) :
    toReal (ROps.ceil x) = (⌈toReal x⌉ : ℝ) := by
  simp only [toReal_def]
  rw [unpack_ceil_eq, toReal_ceilToIntegral _ (unpack_isCanonical x)]

theorem isFinite_round {x : F} : ROps.IsFinite (ROps.round x) ↔ ROps.IsFinite x := by
  rw [isFinite_iff, isFinite_iff, unpack_round_eq,
    isFinite_roundToIntegral _ (unpack_isCanonical x)]

theorem toReal_round {x : F} (_hx : ROps.IsFinite x) :
    toReal (ROps.round x) = (realRound (toReal x) : ℝ) := by
  simp only [toReal_def]
  rw [unpack_round_eq, toReal_roundToIntegral _ (unpack_isCanonical x)]
  unfold realRound
  split_ifs <;> simp

theorem toReal_sub_floor {x : F} (hx : ROps.IsFinite x) (h0 : 0 ≤ toReal x) :
    toReal (x - ROps.floor x) = toReal x - (⌊toReal x⌋ : ℝ) := by
  have hxf : (unpack x).IsFinite := (isFinite_iff x).mp hx
  have h0' : 0 ≤ (unpack x).toReal := h0
  simp only [toReal_def]
  rw [unpack_sub, unpack_floor_eq,
    unpack_pack_sub_floorToIntegral _ (unpack_isCanonical x) hxf h0'
      (fitsExponentRange_zero (F := F)),
    toReal_sub_floorToIntegral _ (unpack_isCanonical x) hxf h0']

theorem floorInt_eq_floor_toReal {x : F} (_hx : ROps.IsFinite x) : ROps.floorInt x = ⌊toReal x⌋ := by
  rw [floorInt_eq]
  exact floorInt_eq_floor _

theorem cellIndex_eq {x : F} {n : ℕ} (hx : ROps.IsFinite x) :
    (((ROps.cellIndex x n : Fin (n + 1)) : ℕ) : ℤ) = max 0 (min ⌊toReal x⌋ (n : ℤ)) := by
  have hfl : ROps.floorInt x = ⌊toReal x⌋ := floorInt_eq_floor_toReal hx
  rw [cellIndex_def]
  unfold IEEEBinary.cellIndex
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
      have h3 : (unpack x).toUInt64.toNat = (⌊toReal x⌋).toNat :=
        toNat_toUInt64_eq_floor (unpack x) h1' h2'
      simp only [h2, ↓reduceIte]
      rw [h3]
      omega
    · simp only [h2, ↓reduceIte, show ROps.isFinite x = true from hx]
      rw [hfl]
      omega
  · have h1' : ¬ 1 ≤ toReal x := by
      intro h
      exact h1 ((le_iff_toReal_le isFinite_one hx).mpr (by rwa [toReal_one]))
    have hlt : ⌊toReal x⌋ < 1 := Int.floor_lt.mpr (by simpa using not_le.mp h1')
    simp only [h1, ↓reduceIte]
    omega

theorem cellIndex_of_isNaN {x : F} {n : ℕ} (h : ROps.isNaN x = true) :
    ((ROps.cellIndex x n : Fin (n + 1)) : ℕ) = 0 := by
  have hu : unpack x = .notANumber := by
    rw [isNaN_eq] at h
    generalize unpack x = u at h ⊢
    cases u <;> simp_all [UnpackedFloat.isNaN]
  have h1 : ¬ 1 ≤ x := by
    intro h1
    rw [le_iff, hu, unpack_one] at h1
    simp [UnpackedFloat.le, UnpackedFloat.compare] at h1
  rw [cellIndex_def]
  unfold IEEEBinary.cellIndex
  simp only [h1, ↓reduceIte]

end IEEEBinary

end NumLean
