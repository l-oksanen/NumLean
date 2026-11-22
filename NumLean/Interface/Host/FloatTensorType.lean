module

public import NumLean.Interface.Host.TensorType
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float64.Storage

/-!
# The data movement of the real float scalars

The instances `TensorType (Buffer Float32)` and `TensorType (Buffer Float64)`:
`instTensorTypeBufferFloat32`, `instTensorTypeBufferFloat64`, each **the** generic instance of `ArrayType`
(`Internal.instTensorTypeKs`, NumLean's loops) under a name of its own, at default priority.

The names exist so that the code that runs can be replaced: a program that imports `Scalar/Model/Float.lean`
(every program that imports `NumLean`) runs `KernelLang.Host.tensorTypeAuto32` and `tensorTypeAuto64` in their
place (`@[csimp]`, `Kernel/Host/CopyCode.lean`): the same structure with `copySlice` by the compiled launch where
it serves (`KernelLang.Host.copySliceAuto`). The two are equal (`KernelLang.Host.Lemmas.tensorTypeAuto32_eq`): the
laws of `TensorType` are exact, so no bit of a result changes. There are no theorems here.
-/

@[expose] public section

namespace NumLean

/-- The data movement of `Float32` tensors: the generic instance, named. -/
instance instTensorTypeBufferFloat32 : TensorType (Buffer Float32) := Internal.instTensorTypeKs

/-- The data movement of `Float64` tensors: the generic instance, named. -/
instance instTensorTypeBufferFloat64 : TensorType (Buffer Float64) := Internal.instTensorTypeKs

end NumLean
