module

public import NumLean.Scalar.Complex32.Storage
public import NumLean.Interface.Host.Complex64.TensorAlgebra
public import NumLean.Scalar.Float32
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float64
public import NumLean.Scalar.Float64.Storage
public import NumLean.Scalar.Model
public import NumLean.Rounding.Internal.ComplexHost
public import NumLean.Rounding.Internal.Float64
public import NumLean.Rounding.Internal.Float32
public import NumLean.Rounding.Internal.Host
public import NumLean.Rounding.Internal.Instances
public import NumLean.Rounding.Internal.IEEE.OfIEEEBinary
public import NumLean.Rounding.ElementaryFnLemmas
public import NumLean.Rounding.ScalarLemmas

@[expose] public section

/-!
# The rounding instances of the scalar types

One instance per scalar type:
* `LawfulRoundingROps Float64` and `LawfulRoundingROps Float32`, from
  `LawfulRoundingROps.ofIEEEBinary` and the literal and `π` facts of `Internal/Float64.lean` and
  `Internal/Float32.lean`;
* `LawfulRoundingRCOps (R := Float64) Complex64`, `LawfulRoundingRCOps (R := Float32) Complex32` and
  `LawfulRoundingRCOps (R := ℝ) ℂ`, the theorems of `Internal/Instances.lean`;
* `ElementaryFnAccuracy ℝ`, the exact model with a zero budget;
* `LawfulRoundingTensorRingOps` at `Buffer Float64`, `Buffer Float32` and `Array ℝ`, and
  `LawfulRoundingComplexTensorRingOps` at `Buffer Complex64`, `Buffer Complex32` and `Array ℂ`, each
  the generic proof `ArrayType.lawfulRounding…` of `Internal/Host.lean` and `Internal/ComplexHost.lean`
  (for `Complex64`, read at the native instance). `star` is the identity on the real scalars. The
  bounds hold for every IEEE evaluation of the kernels, in particular for the C loops compiled with
  `-ffp-contract=off`.

`LawfulRoundingROps ℝ` is the generic instance `LawfulROps.toLawfulRoundingROps`
(`NumLean/Rounding/ScalarLemmas.lean`). The headline values `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵` at `Float64`,
`u = 2⁻²⁴`, `η = 2⁻¹⁵⁰` at `Float32` and `u = η = 0` at `ℝ` are stated here.
-/

namespace NumLean

open Tensor

/-- `Float64` satisfies the standard model (Higham §2.2) with `u = 2⁻⁵³` and `η = 2⁻¹⁰⁷⁵`. -/
instance : LawfulRoundingROps Float64 :=
  LawfulRoundingROps.ofIEEEBinary Float64.Lemmas.ofScientific_error_le Float64.Lemmas.isFinite_pi
    Float64.Lemmas.pi_error_le (fun _ => rfl) (fun _ => rfl)

/-- `Float32` satisfies the standard model (Higham §2.2) with `u = 2⁻²⁴` and `η = 2⁻¹⁵⁰`. -/
instance : LawfulRoundingROps Float32 :=
  LawfulRoundingROps.ofIEEEBinary Float32.Lemmas.ofScientific_error_le Float32.Lemmas.isFinite_pi
    Float32.Lemmas.pi_error_le (fun _ => rfl) (fun _ => rfl)

/-- Rounding laws of `Complex64` over `Float64`, componentwise by `rfl`. -/
instance : LawfulRoundingRCOps (R := Float64) Complex64 :=
  Internal.instLawfulRoundingRCOpsFloat64Complex64 inferInstance

/-- Rounding laws of `Complex32` over `Float32`, componentwise by `rfl`. -/
instance : LawfulRoundingRCOps (R := Float32) Complex32 :=
  Internal.instLawfulRoundingRCOpsFloat32Complex32 inferInstance

/-- Rounding laws of `ℂ` over `ℝ`: the exact model. -/
noncomputable instance : LawfulRoundingRCOps (R := ℝ) ℂ :=
  Internal.instLawfulRoundingRCOpsRealComplex

/-- `u = 2⁻⁵³` for `Float64`. -/
theorem Float64.Lemmas.unitRoundoff_eq_two_zpow :
    unitRoundoff Float64 = 2 ^ (-53 : ℤ) :=
  Internal.Float64.unitRoundoff_eq_two_zpow

open NumLean.Float64.Lemmas

/-- `η = 2⁻¹⁰⁷⁵` for `Float64`. -/
theorem Float64.Lemmas.underflowBound_eq_two_zpow :
    underflowBound Float64 = 2 ^ (-1075 : ℤ) :=
  Internal.Float64.underflowBound_eq_two_zpow

/-- `u = 2⁻²⁴` for `Float32`. -/
theorem Float32.Lemmas.unitRoundoff_eq_two_zpow :
    unitRoundoff Float32 = 2 ^ (-24 : ℤ) :=
  Internal.Float32.unitRoundoff_eq_two_zpow

open NumLean.Float32.Lemmas

/-- `η = 2⁻¹⁵⁰` for `Float32`. -/
theorem Float32.Lemmas.underflowBound_eq_two_zpow :
    underflowBound Float32 = 2 ^ (-150 : ℤ) :=
  Internal.Float32.underflowBound_eq_two_zpow

theorem unitRoundoff_real : unitRoundoff ℝ = 0 := LawfulROps.unitRoundoff_eq_zero

theorem underflowBound_real : underflowBound ℝ = 0 := LawfulROps.underflowBound_eq_zero

/-- The exact model has a zero error budget. -/
noncomputable instance : ElementaryFnAccuracy ℝ where
  ulpBudget _ := 0
  ulpBudget₂ _ := 0
  ulpBudget_nonneg _ := le_rfl
  ulpBudget₂_nonneg _ := le_rfl
  error_le f x _ _ := by
    simp [unitRoundoff_real, underflowBound_real, LawfulROps.toReal_eval]
  error_le₂ f x y _ _ _ := by
    simp [unitRoundoff_real, underflowBound_real, LawfulROps.toReal_eval₂]

instance : LawfulRoundingTensorRingOps (Buffer Float64) Float64 :=
  ArrayType.lawfulRoundingTensorRingOps

instance : LawfulRoundingTensorRingOps (Buffer Float32) Float32 :=
  ArrayType.lawfulRoundingTensorRingOps

instance : LawfulRoundingTensorRingOps (Array ℝ) ℝ := ArrayType.lawfulRoundingTensorRingOps

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 :=
  ArrayType.lawfulRoundingComplexTensorRingOps (Ks := Buffer Complex64) (K := Complex64)

instance : LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 :=
  ArrayType.lawfulRoundingComplexTensorRingOps

instance : LawfulRoundingComplexTensorRingOps (Array ℂ) ℂ :=
  ArrayType.lawfulRoundingComplexTensorRingOps

end NumLean
