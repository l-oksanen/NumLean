/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.IEEE.Binary
public import NumLean.Rounding.Internal.IEEE.Constants
public import NumLean.Rounding.Internal.IEEE.StandardModel
public import NumLean.Rounding.Internal.IEEE.ExactOps
public import NumLean.Rounding.Internal.IEEE.Fma
public import NumLean.Rounding.Internal.IEEE.RoundingFamily

@[expose] public section

/-!
# `LawfulRoundingROps` from the layer

`LawfulRoundingROps.ofIEEEBinary` assembles the rounding laws of an IEEE binary type from the generic
lemmas of `NumLean.IEEEBinary`.

It serves `Rounding/Instances.lean`.
-/

namespace NumLean

open Float.Model

/-- The rounding laws of `LawfulRoundingROps F` for an IEEE binary type, assembled from the
generic lemmas of `NumLean.IEEEBinary`. A constructor, not a generic instance: the decimal
literals and `π` are per type (the table of exact powers of ten `exactlyRepresentablePowersOfTen`
and the bits of `π`), and as `IEEEBinary` fields their proofs would put non-definitional per-type
facts into the class, whose fields are `rfl` facts about the model. The two laws are hypotheses
here, and each type states them once. `natCast_eq` says that `Nat.cast` is the literal
`ofScientific n false 0` (by `rfl` at the float types), so the `Nat.cast` law is the literal law. `npow_two` and
`npow_three` are about the implementation of `npow`, which the model does not know (by `rfl` too). -/
theorem LawfulRoundingROps.ofIEEEBinary {F : Type} [ROps F] [IEEEBinary F]
    (ofScientific_error_le : ∀ {m : ℕ} {s : Bool} {e : ℕ},
      ROps.IsFinite (OfScientific.ofScientific m s e : F) →
        |toReal (OfScientific.ofScientific m s e : F) - scientificValue m s e| ≤
          unitRoundoff F * |scientificValue m s e| + underflowBound F)
    (isFinite_pi : ROps.IsFinite (ROps.pi : F))
    (pi_error_le : |toReal (ROps.pi : F) - Real.pi| ≤ unitRoundoff F * Real.pi)
    (star_eq : ∀ x : F, star x = x)
    (natCast_eq : ∀ n : ℕ, (n : F) = OfScientific.ofScientific n false 0)
    (npow_two : ∀ x : F, x ^ 2 = x * x) (npow_three : ∀ x : F, x ^ 3 = x * x * x) :
    LawfulRoundingROps F where
  npow_two := npow_two
  npow_three := npow_three
  star_eq := star_eq
  isRoundingModel :=
    { u_nonneg := IEEEBinary.unitRoundoff_pos.le
      η_nonneg := IEEEBinary.underflowBound_pos.le
      isFinite_add := IEEEBinary.isFinite_add
      isFinite_sub := IEEEBinary.isFinite_sub
      isFinite_mul := IEEEBinary.isFinite_mul
      add_error_le := IEEEBinary.add_error_le
      sub_error_le := IEEEBinary.sub_error_le
      mul_error_le := IEEEBinary.mul_error_le
      div_error_le := IEEEBinary.div_error_le
      toReal_zero := IEEEBinary.toReal_zero
      toReal_zero_add := IEEEBinary.toReal_zero_add }
  isFinite_sqrt := IEEEBinary.isFinite_sqrt
  sqrt_error_le := IEEEBinary.sqrt_error_le
  isFinite_fma := IEEEBinary.isFinite_fma
  fma_error_le := IEEEBinary.fma_error_le
  toReal_one := IEEEBinary.toReal_one
  isFinite_neg := IEEEBinary.isFinite_neg
  toReal_neg := IEEEBinary.toReal_neg
  isFinite_abs := IEEEBinary.isFinite_abs
  toReal_abs := IEEEBinary.toReal_abs
  le_iff_toReal_le := IEEEBinary.le_iff_toReal_le
  lt_iff_toReal_lt := IEEEBinary.lt_iff_toReal_lt
  isFinite_max := IEEEBinary.isFinite_max
  toReal_max := IEEEBinary.toReal_max
  isFinite_min := IEEEBinary.isFinite_min
  toReal_min := IEEEBinary.toReal_min
  isFinite_floor := IEEEBinary.isFinite_floor
  toReal_floor := IEEEBinary.toReal_floor
  isFinite_ceil := IEEEBinary.isFinite_ceil
  toReal_ceil := IEEEBinary.toReal_ceil
  isFinite_round := IEEEBinary.isFinite_round
  toReal_round := IEEEBinary.toReal_round
  toReal_sub_floor := IEEEBinary.toReal_sub_floor
  floorInt_eq := IEEEBinary.floorInt_eq_floor_toReal
  cellIndex_eq := IEEEBinary.cellIndex_eq
  cellIndex_of_isNaN := IEEEBinary.cellIndex_of_isNaN
  ofScientific_error_le := ofScientific_error_le
  natCast_error_le {n} h := by
    rw [natCast_eq] at h ⊢
    have := ofScientific_error_le (m := n) (s := false) (e := 0) h
    simpa [scientificValue] using this
  isFinite_pi := isFinite_pi
  pi_error_le := pi_error_le

end NumLean
