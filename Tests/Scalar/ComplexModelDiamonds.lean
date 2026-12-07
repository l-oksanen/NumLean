/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

@[expose] public section

/-!
Diamond tests for `ComplexModelOps R K Ks`.

`ComplexModelOps` takes `RealModelOps R Rs` as an instance argument, not as a parent, so the only
parents it shares with `RealModelOps` are reached through `FieldOps R` (one path, in
`RealModelOps.toROps`) and, at `K = R`, through a real-case instance, which is left out (it would
change the instance path of all real code and slow it down). Here:

* at a concrete `K`, each parent read from the model equals the standalone instance, at
  `with_reducible_and_instances`;
* at a generic `K`, instance search takes the model's fields, and `FieldOps R` is the one of
  `RealModelOps`;
* representative generic signatures elaborate under a low `synthInstance.maxHeartbeats`.
-/

namespace NumLean.Tests.ComplexModelDiamonds

open NumLean

/-! ## `Float` / `Complex64` -/

section Complex64

example : (RealModelOps.toROps (R := Float)).toFieldOps = instFieldOpsFloat64 := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toRCOps (R := Float) (K := Complex64) : RCOps Float Complex64) =
    instRCOpsFloat64Complex64 := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toArrayType (R := Float) (K := Complex64) :
    ArrayType (Buffer Complex64) Complex64) = instArrayTypeBuffer := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toHasDefaultFlatRepr (R := Float) (K := Complex64) :
    HasDefaultFlatRepr Complex64 (Buffer Complex64)) = instHasDefaultFlatReprComplex64Buffer := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toTensorType (R := Float) (K := Complex64) :
    TensorType (Buffer Complex64)) = instTensorType := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toTensorRingOps (R := Float) (K := Complex64) :
    TensorRingOps (Buffer Complex64) Complex64) = instTensorRingOpsBufferComplex64 := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toAxpy (R := Float) (K := Complex64) : Axpy Complex64 Complex64) =
    instAxpyComplex64 := by
  with_reducible_and_instances rfl

#synth ComplexModelOps Float Complex64 _
#synth RCOps Float Complex64
#synth ArrayType (Buffer Complex64) Complex64
#synth HasDefaultFlatRepr Complex64 (Buffer Complex64)
#synth TensorType (Buffer Complex64)
#synth TensorRingOps (Buffer Complex64) Complex64
#synth Axpy Complex64 Complex64

end Complex64

/-! ## `Float32` / `Complex32` -/

section Complex32

example : (RealModelOps.toROps (R := Float32)).toFieldOps = instFieldOpsFloat32 := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toRCOps (R := Float32) (K := Complex32) : RCOps Float32 Complex32) =
    instRCOpsFloat32Complex32 := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toArrayType (R := Float32) (K := Complex32) :
    ArrayType (Buffer Complex32) Complex32) = instArrayTypeBuffer := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toHasDefaultFlatRepr (R := Float32) (K := Complex32) :
    HasDefaultFlatRepr Complex32 (Buffer Complex32)) = instHasDefaultFlatReprComplex32Buffer := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toTensorType (R := Float32) (K := Complex32) :
    TensorType (Buffer Complex32)) = instTensorType := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toTensorRingOps (R := Float32) (K := Complex32) :
    TensorRingOps (Buffer Complex32) Complex32) = instTensorRingOpsOfArrayType := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toAxpy (R := Float32) (K := Complex32) : Axpy Complex32 Complex32) =
    instAxpyComplex32 := by
  with_reducible_and_instances rfl

#synth ComplexModelOps Float32 Complex32 _
#synth RCOps Float32 Complex32
#synth ArrayType (Buffer Complex32) Complex32
#synth HasDefaultFlatRepr Complex32 (Buffer Complex32)
#synth TensorType (Buffer Complex32)
#synth TensorRingOps (Buffer Complex32) Complex32
#synth Axpy Complex32 Complex32

end Complex32

/-! ## `ℝ` / `ℂ` -/

section RealComplex

example : (ComplexModelOps.toRCOps (R := ℝ) (K := ℂ) : RCOps ℝ ℂ) =
    instRCOpsRealComplex := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toHasDefaultFlatRepr (R := ℝ) (K := ℂ) :
    HasDefaultFlatRepr ℂ (Array ℂ)) = instHasDefaultFlatReprComplex := by
  with_reducible_and_instances rfl
example : (ComplexModelOps.toAxpy (R := ℝ) (K := ℂ) : Axpy ℂ ℂ) = instAxpyComplex := by
  with_reducible_and_instances rfl

#synth ComplexModelOps ℝ ℂ _
#synth RCOps ℝ ℂ
#synth ArrayType (Array ℂ) ℂ
#synth HasDefaultFlatRepr ℂ (Array ℂ)
#synth TensorType (Array ℂ)
#synth TensorRingOps (Array ℂ) ℂ
#synth Axpy ℂ ℂ

example : LawfulComplexModelOps ℂ := inferInstance
example : LawfulTensorRingOps (Array ℂ) ℂ := inferInstance

end RealComplex

/-! ## Generic `K`

Instance search takes the fields of the model `ComplexModelOps R K Ks` (and `RealModelOps` for
`FieldOps R`), not the global `ArrayType` instances. -/

section Generic

variable {R Rs : Type} [RealModelOps R Rs] {K Ks : Type} [ComplexModelOps R K Ks]

example : (inferInstance : FieldOps R) = RealModelOps.toROps.toFieldOps := by
  with_reducible_and_instances rfl
example : (inferInstance : RCOps R K) = ComplexModelOps.toRCOps (R := R) (K := K) := by
  with_reducible_and_instances rfl
example : (inferInstance : ArrayType Ks K) = ComplexModelOps.toArrayType (R := R) (K := K) := by
  with_reducible_and_instances rfl
example : (inferInstance : HasDefaultFlatRepr K Ks) =
    ComplexModelOps.toHasDefaultFlatRepr (R := R) (K := K) := by
  with_reducible_and_instances rfl
example : (inferInstance : TensorType Ks) = ComplexModelOps.toTensorType (R := R) (K := K) := by
  with_reducible_and_instances rfl
example : (inferInstance : TensorRingOps Ks K) =
    ComplexModelOps.toTensorRingOps (R := R) (K := K) := by
  with_reducible_and_instances rfl
example : (inferInstance : Axpy K K) = ComplexModelOps.toAxpy (R := R) (K := K) := by
  with_reducible_and_instances rfl

#synth FieldOps R
#synth RCOps R K
#synth ArrayType Ks K
#synth HasDefaultFlatRepr K Ks
#synth TensorType Ks
#synth TensorRingOps Ks K
#synth Axpy K K

/-! Representative generic signatures. The synthesis of the largest one (`Axpy K (K^[n])`) fails below
about 95 (the whole `#count_heartbeats` of the `example` is about 300, elaboration included);
the bound is about 2.6 times the synthesis cost. -/

set_option synthInstance.maxHeartbeats 250

example (m n : Nat) : Type := K^[m, n]
example (n : Nat) : Axpy K (K^[n]) := inferInstance
example : TensorRingOps Ks K := inferInstance
example : HasFlatRepr K Ks 1 := inferInstance
example (n : Nat) : HasFlatRepr (K^[n]) Ks n := inferInstance
example (m n : Nat) : HasFlatRepr (K^[m, n]) Ks (m * n) := inferInstance
/-- The platform of complex code is the one of its real scalar (`Scalar/Platform.lean`). -/
example : HasPlatform R := inferInstance

end Generic

section Complex64Lengths

set_option synthInstance.maxHeartbeats 250

example (n : Nat) : HasFlatRepr (Complex64^[n]) (Buffer Complex64) n := inferInstance
example (m n : Nat) : HasFlatRepr (Complex64^[m, n]) (Buffer Complex64) (m * n) := inferInstance

end Complex64Lengths

end NumLean.Tests.ComplexModelDiamonds
