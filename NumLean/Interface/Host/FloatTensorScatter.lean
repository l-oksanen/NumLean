module

public import NumLean.Interface.Host.TensorScatter
public import NumLean.Scalar.Complex32.Storage
public import NumLean.Scalar.Complex64.Storage
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float64.Storage

/-!
# The ordered scatter-add of the float scalars

The instances `TensorScatterAddOps (Buffer K) K` of `K = Float32, Float64, Complex32, Complex64`:

* `instTensorScatterAddOpsBufferFloat32`, `…Float64`, `…Complex32`, `…Complex64`: each **is** the generic
  instance of `ArrayType` (`instTensorScatterAddOpsOfArrayType`, NumLean's loop), under a name of its own and at
  default priority;
* `instLawfulTensorScatterAddOpsBufferFloat32`, …: the exact law `LawfulTensorScatterAddOps` (the result is
  `Vector.tensorScatterAdd`, the additions into one destination in the order of the indices) of each.

The names exist so that the code that runs can be replaced: a program that imports `Scalar/Model/Float.lean`
(every program that imports `NumLean`) runs `KernelLang.Host.tensorScatterAddOpsAuto32` and
`tensorScatterAddOpsAuto64` in the place of the instances of `Float32` and `Float64`, and their complex
counterparts in the place of those of `Complex32` and `Complex64` (`@[csimp]`,
`Kernel/Host/ScatterAddCode.lean`): NumLean's loop for small calls, under the interpreter of Lean and where the
compiled launch does not apply, the compiled ordered scatter-add otherwise. The two are equal to the generic
instance (`KernelLang.Host.Lemmas.tensorScatterAddOpsAuto32_eq`): the compiled launch adds the contributions to
a destination in the order of the indices, so no bit of a result changes and the exact law holds. The complex
scalars run the same dispatch on the real and on the imaginary parts of their storage
(`KernelLang.Host.Cx.tensorScatterAddOpsAuto32`, `…64`). There are no theorems here.
-/

@[expose] public section

namespace NumLean

/-- The ordered scatter-add of `Float32` tensors: the generic instance, named. -/
instance instTensorScatterAddOpsBufferFloat32 : TensorScatterAddOps (Buffer Float32) Float32 :=
  instTensorScatterAddOpsOfArrayType

/-- The ordered scatter-add of `Float64` tensors: the generic instance, named. -/
instance instTensorScatterAddOpsBufferFloat64 : TensorScatterAddOps (Buffer Float64) Float64 :=
  instTensorScatterAddOpsOfArrayType

/-- The ordered scatter-add of `Complex32` tensors: the generic instance, named. -/
instance instTensorScatterAddOpsBufferComplex32 : TensorScatterAddOps (Buffer Complex32) Complex32 :=
  instTensorScatterAddOpsOfArrayType

/-- The ordered scatter-add of `Complex64` tensors: the generic instance, named. -/
instance instTensorScatterAddOpsBufferComplex64 : TensorScatterAddOps (Buffer Complex64) Complex64 :=
  instTensorScatterAddOpsOfArrayType

/-- The exact law of the ordered scatter-add of `Float32`. -/
instance instLawfulTensorScatterAddOpsBufferFloat32 : LawfulTensorScatterAddOps (Buffer Float32) Float32 where
  toVector_tensorScatterAdd := ArrayType.toVector_tensorScatterAdd

/-- The exact law of the ordered scatter-add of `Float64`. -/
instance instLawfulTensorScatterAddOpsBufferFloat64 : LawfulTensorScatterAddOps (Buffer Float64) Float64 where
  toVector_tensorScatterAdd := ArrayType.toVector_tensorScatterAdd

/-- The exact law of the ordered scatter-add of `Complex32`. -/
instance instLawfulTensorScatterAddOpsBufferComplex32 : LawfulTensorScatterAddOps (Buffer Complex32) Complex32 where
  toVector_tensorScatterAdd := ArrayType.toVector_tensorScatterAdd

/-- The exact law of the ordered scatter-add of `Complex64`. -/
instance instLawfulTensorScatterAddOpsBufferComplex64 : LawfulTensorScatterAddOps (Buffer Complex64) Complex64 where
  toVector_tensorScatterAdd := ArrayType.toVector_tensorScatterAdd

end NumLean
