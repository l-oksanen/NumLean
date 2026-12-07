/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
# Axiom guards for the exactness toolkit

`#guard_axioms c₁ c₂ …` is a checked `#print axioms`: it fails the build if one of the constants does
not exist or depends on a postulate other than `propext`, `Classical.choice` and `Quot.sound` (so on
`sorryAx`, the per-theorem axiom of the native-code decision tactic, or a declared postulate), and it is silent on success. Below, one
guard per main theorem of the toolkit: the pure-ℝ grid, the
bridge to `IEEEBinary`, FMA, exact scaling by `2^k`, Sterbenz, Fast2Sum / TwoSum / TwoProduct, the
magic-number rounding, and the exact value of a bit pattern. The section "Double-double" guards the
double-double theorems (`normalize_spec`, `mulF_spec`, `mul_spec`, `add_spec` and its two cases)
and the pure-ℝ analysis of `add` (`NumLean/Mathlib/Rounding/DoubleWord.lean`). (`Tests/Audit.lean` checks all library
constants at once; these guards pin the named theorems, so that renaming or removing one
of them is an error here.)
-/

namespace NumLean.Tests.ExactnessAxioms

open Lean Elab Command

/-- The axioms that the toolkit may depend on. -/
meta def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- `#guard_axioms c₁ c₂ …`: each constant exists and uses only `allowedAxioms`. -/
syntax (name := guardAxioms) "#guard_axioms " ident+ : command

@[command_elab guardAxioms] meta def elabGuardAxioms : CommandElab := fun stx => do
  for id in stx[1].getArgs do
    liftTermElabM do
      let c ← realizeGlobalConstNoOverloadWithInfo id
      let axs ← collectAxioms c
      let bad := axs.filter fun a => !allowedAxioms.contains a
      unless bad.isEmpty do
        throwError "`{c}` depends on axioms outside `propext`, `Classical.choice`, `Quot.sound`: \
          {bad.toList}"

/-- A theorem proved by the native-code decision tactic, for the negative test only. -/
theorem nativeDecideWitness : 2 ^ 10 = 1024 := by native_decide

/-- Negative test: the check flags `sorryAx` and the axiom of `native_decide`, and accepts
`Nat.add_comm`. -/
elab "#guard_axioms_negative_test" : command => liftTermElabM do
  let axs ← collectAxioms ``sorryAx
  unless axs.any fun a => !allowedAxioms.contains a do
    throwError "the guard did not flag `sorryAx`"
  let axs ← collectAxioms ``nativeDecideWitness
  unless axs.any fun a => !allowedAxioms.contains a && (`native_decide).isSuffixOf a.getPrefix do
    throwError "the guard did not flag the axiom of `native_decide`: {axs.toList}"
  let axs ← collectAxioms ``Nat.add_comm
  unless axs.all allowedAxioms.contains do
    throwError "the guard flagged `Nat.add_comm`"

#guard_axioms_negative_test

/-! ### The pure-ℝ grid (`Mathlib/Rounding/BinaryFormat.lean`) -/

#guard_axioms NumLean.Rounding.isNearestFloat_of_lattice
  NumLean.Rounding.abs_sub_le_of_lattice
  NumLean.Rounding.IsNearestFloat.mono
  NumLean.Rounding.IsNearestFloat.le_of_le
  NumLean.Rounding.IsNearestFloat.ge_of_le
  NumLean.Rounding.IsNearestFloat.abs_le_of_abs_le
  NumLean.Rounding.IsNearestFloat.le_abs_of_le_abs
  NumLean.Rounding.IsNearestFloat.abs_sub_add_le_min
  NumLean.Rounding.IsNearestFloat.eq_of_isBinaryFloat
  NumLean.Rounding.IsNearestFloat.neg
  NumLean.Rounding.IsBinaryFloat.exists_eq_int_mul_of_le_abs
  NumLean.Rounding.IsBinaryFloat.exists_eq_int_mul_two_zpow_emin
  NumLean.Rounding.IsBinaryFloat.mul_two_zpow
  NumLean.Rounding.IsBinaryFloat.mul_two_zpow_of_le_abs
  NumLean.Rounding.IsBinaryFloat.sub_of_sterbenz
  NumLean.Rounding.isBinaryFloat_two_zpow

/-! ### The bridge from `IEEEBinary` to the grid (`IEEE/Grid.lean`) -/

#guard_axioms NumLean.IEEEBinary.isBinaryFloat_toReal
  NumLean.IEEEBinary.isNearestFloat_add
  NumLean.IEEEBinary.isNearestFloat_sub
  NumLean.IEEEBinary.isNearestFloat_mul
  NumLean.IEEEBinary.toReal_add_of_isBinaryFloat
  NumLean.IEEEBinary.toReal_sub_of_isBinaryFloat
  NumLean.IEEEBinary.toReal_mul_of_isBinaryFloat
  NumLean.IEEEBinary.toReal_of_unpack_pack_of_abs_le
  Float.Model.UnpackedFloat.fitsExponentRange_iff
  Float.Model.UnpackedFloat.unpack_pack_of_abs_toReal_le
  Float.Model.UnpackedFloat.isNearestFloat_toReal_add
  Float.Model.UnpackedFloat.isNearestFloat_toReal_sub
  Float.Model.UnpackedFloat.isNearestFloat_toReal_mul
  Float.Model.UnpackedFloat.isNearestFloat_toReal_roundWithAccuracy

/-! ### FMA: the model function and its law (`IEEE/Model/Fma.lean`, `IEEE/Fma.lean`) -/

#guard_axioms Float.Model.UnpackedFloat.fma_spec
  Float.Model.UnpackedFloat.fma_finite_spec
  Float.Model.UnpackedFloat.round_any
  Float.Model.UnpackedFloat.normalize_any
  Float.Model.UnpackedFloat.isFinite_fma_of_isFinite
  Float.Model.UnpackedFloat.isFinite_of_isFinite_fma
  NumLean.IEEEBinary.isFinite_fma
  NumLean.IEEEBinary.fma_error_le
  NumLean.IEEEBinary.isNearestFloat_fma
  NumLean.IEEEBinary.toReal_fma_of_isBinaryFloat
  NumLean.instIEEEBinaryFloat64
  NumLean.instIEEEBinaryFloat32

/-! ### Exact scaling by `2^k` (`IEEE/TwoPow.lean`, `IEEE/Exact.lean`) -/

#guard_axioms NumLean.IEEEBinary.toReal_twoPow
  NumLean.IEEEBinary.isFinite_twoPow
  NumLean.IEEEBinary.unpack_twoPow
  NumLean.IEEEBinary.toReal_scaleB

/-! ### Sterbenz and the finiteness of rounded results (`IEEE/Exact.lean`) -/

#guard_axioms NumLean.IEEEBinary.sterbenz
  NumLean.IEEEBinary.abs_toReal_le_maxFinite
  NumLean.IEEEBinary.isBinaryFloat_maxFinite
  NumLean.IEEEBinary.isFinite_add_of_abs_le
  NumLean.IEEEBinary.isFinite_sub_of_abs_le
  NumLean.IEEEBinary.isFinite_mul_of_abs_le
  NumLean.IEEEBinary.isFinite_fma_of_abs_le

/-! ### Fast2Sum, TwoSum, TwoProduct (`IEEE/ErrorFree.lean`, `Mathlib/Rounding/ErrorFreeGrid.lean`) -/

#guard_axioms NumLean.IEEEBinary.fastTwoSum_spec
  NumLean.IEEEBinary.twoSum_spec
  NumLean.IEEEBinary.twoProd_spec
  NumLean.IEEEBinary.fastTwoSum_spec_of_exponent_le
  NumLean.Rounding.IsNearestFloat.isBinaryFloat_sub_of_exponent_le
  NumLean.Rounding.IsNearestFloat.abs_le_two_zpow_of_abs_lt
  NumLean.Rounding.IsNearestFloat.isBinaryFloat_add_sub
  NumLean.Rounding.IsNearestFloat.abs_sub_add_le
  NumLean.Rounding.IsNearestFloat.abs_sub_le_of_normal
  NumLean.Rounding.IsNearestFloat.isBinaryFloat_sub_of_abs_le
  NumLean.Rounding.IsNearestFloat.isBinaryFloat_sub_sub
  NumLean.Rounding.IsNearestFloat.isBinaryFloat_sub_sub_sub
  NumLean.Rounding.IsNearestFloat.isBinaryFloat_mul_sub

/-! ### Magic-number rounding to an integer (`IEEE/ErrorFree.lean`) -/

#guard_axioms NumLean.IEEEBinary.roundToIntMagic_spec
  NumLean.IEEEBinary.toReal_roundToIntMagic_of_not_tie
  NumLean.Rounding.IsNearestFloat.magic_round

/-! ### The exact value of a bit pattern (`IEEE/OfBits.lean`) -/

#guard_axioms Float.Model.UnpackedFloat.toReal_unpack
  NumLean.IEEEBinary.toReal_ofBits
  NumLean.bitsValue_binary64
  NumLean.bitsValue_binary32
  NumLean.Float64.Lemmas.toReal_ofBits
  NumLean.Float32.Lemmas.toReal_ofBits

/-! ## Double-double -/

#guard_axioms NumLean.DoubleDouble.Lemmas.eval_ofFloat
  NumLean.DoubleDouble.Lemmas.isNormalized_ofFloat
  NumLean.DoubleDouble.IsNormalized.abs_lo_le
  NumLean.DoubleDouble.Lemmas.normalize_spec
  NumLean.DoubleDouble.IsNormalized.abs_lo_le_two_zpow
  NumLean.DoubleDouble.Lemmas.underflowBound_eq_productBound
  NumLean.DoubleDouble.Lemmas.exactProductBound_le_productBound
  NumLean.DoubleDouble.Lemmas.mulF_spec
  NumLean.DoubleDouble.Lemmas.mul_spec
  NumLean.DoubleDouble.Lemmas.add_spec_of_not_isBinaryFloat
  NumLean.DoubleDouble.Lemmas.add_spec_of_isBinaryFloat
  NumLean.DoubleDouble.Lemmas.add_spec
  NumLean.DoubleDouble.Lemmas.normalize_spec_of_exponent_le
  NumLean.Rounding.eq_zero_or_two_zpow_le_abs_of_lattice
  NumLean.Rounding.accurateDWPlusDW_lattice
  NumLean.Rounding.accurateDWPlusDW_exact_of_lattice
  NumLean.Rounding.accurateDWPlusDW_bound_exact
  NumLean.Rounding.IsBinaryFloat.abs_add_abs_le_of_not_isBinaryFloat_add
  NumLean.Rounding.accurateDWPlusDW_bound_c
  NumLean.Rounding.accurateDWPlusDW_bound_v
  NumLean.Rounding.accurateDWPlusDW_bound_tl_vl
  NumLean.Rounding.accurateDWPlusDW_bound_w

end NumLean.Tests.ExactnessAxioms
