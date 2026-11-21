module

public import NumLean.Interface.Host.TensorAlgebra
public import NumLean.Scalar.Complex32
public import NumLean.Scalar.Complex32.Storage
public import NumLean.Scalar.Complex64
public import NumLean.Scalar.Complex64.Storage

/-!
# The tensor algebra of the complex float scalars

The instances `TensorRingOps (Buffer Complex64) Complex64` and `TensorRingOps (Buffer Complex32) Complex32`:

* `instTensorRingOpsBufferComplex64`, `instTensorRingOpsBufferComplex32`: each **is** the generic instance of
  `ArrayType` (`instTensorRingOpsOfArrayType`, NumLean's loops), under a name of its own and at default priority.

The names exist so that the code that runs can be replaced: a program that imports `Scalar/Model/Float.lean`
(every program that imports `NumLean`) runs `KernelLang.Host.Cx.tensorRingOpsAuto64` and `tensorRingOpsAuto32`
in their place (`@[csimp]`, the theorems `Lemmas.instTensorRingOpsBufferComplex64_eq_auto` and
`Lemmas.instTensorRingOpsBufferComplex32_eq_auto` there): the generic loops for small operands and under the
interpreter of Lean, the compiled kernels otherwise. The two are equal to the generic instance
(`KernelLang.Host.Cx.Lemmas.tensorRingOpsAuto64_eq_generic`), so nothing changes for the logic and no bit of a
result changes. Float-backed storage has no exact lawful instance, only the rounding-error laws
(`LawfulRoundingComplexTensorRingOps`, `Rounding/Instances.lean`). There are no theorems here.
-/

@[expose] public section

namespace NumLean

/-- The tensor algebra of `Complex64` tensors: the generic instance, named. Default priority, so it is chosen
over the low-priority generic instance, to which it unfolds. -/
instance instTensorRingOpsBufferComplex64 : TensorRingOps (Buffer Complex64) Complex64 :=
  instTensorRingOpsOfArrayType

/-- The tensor algebra of `Complex32` tensors: the generic instance, named. Default priority, so it is chosen
over the low-priority generic instance, to which it unfolds. -/
instance instTensorRingOpsBufferComplex32 : TensorRingOps (Buffer Complex32) Complex32 :=
  instTensorRingOpsOfArrayType

end NumLean
