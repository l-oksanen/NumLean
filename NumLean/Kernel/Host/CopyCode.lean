module

public import NumLean.Kernel.Host.CopyAuto

/-!
# The code of the data movement of `Float32` and `Float64`

The instances `instTensorTypeBufferFloat32`, `instTensorTypeBufferFloat64` (`Interface/Host/FloatTensorType.lean`)
are, for the logic, NumLean's generic `TensorType`; **the code that runs** for them in this module and in every
module that imports it is `KernelLang.Host.tensorTypeAuto32`, `tensorTypeAuto64` (`Host/CopyAuto.lean`: `copySlice`
by the compiled launch where it serves), by the two `@[csimp]` theorems below. The two are equal
(`KernelLang.Host.Lemmas.tensorTypeAuto32_eq`, below), so no bit of a result depends on the replacement.
`Scalar/Model/Float.lean` imports this file, so every program that imports `NumLean` runs the dispatch.

Theorems: `KernelLang.Host.Lemmas.tensorTypeAuto32_eq`, `tensorTypeAuto64_eq`. Proof obligations kept here, both
`@[csimp]`: `Lemmas.instTensorTypeBufferFloat32_eq_auto`, `Lemmas.instTensorTypeBufferFloat64_eq_auto`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- The data movement of `Float32` of the host is the instance of `Float32` (the generic instance). -/
theorem Lemmas.tensorTypeAuto32_eq : tensorTypeAuto32 = instTensorTypeBufferFloat32 := by
  unfold tensorTypeAuto32 tensorTypeAuto
  show _ = Internal.instTensorTypeKs
  unfold Internal.instTensorTypeKs
  congr
  funext r m n shape src srcMap dst dstMap hdst
  exact Lemmas.copySliceAuto_eq _ _ src srcMap dst dstMap hdst

/-- The data movement of `Float64` of the host is the instance of `Float64` (the generic instance). -/
theorem Lemmas.tensorTypeAuto64_eq : tensorTypeAuto64 = instTensorTypeBufferFloat64 := by
  unfold tensorTypeAuto64 tensorTypeAuto
  show _ = Internal.instTensorTypeKs
  unfold Internal.instTensorTypeKs
  congr
  funext r m n shape src srcMap dst dstMap hdst
  exact Lemmas.copySliceAuto_eq _ _ src srcMap dst dstMap hdst

end NumLean.KernelLang.Host

namespace NumLean

/-- **The code of the data movement of `Float32` is the dispatch** `KernelLang.Host.tensorTypeAuto32`. -/
@[csimp] theorem Lemmas.instTensorTypeBufferFloat32_eq_auto :
    @instTensorTypeBufferFloat32 = @KernelLang.Host.tensorTypeAuto32 :=
  KernelLang.Host.Lemmas.tensorTypeAuto32_eq.symm

/-- **The code of the data movement of `Float64` is the dispatch** `KernelLang.Host.tensorTypeAuto64`. -/
@[csimp] theorem Lemmas.instTensorTypeBufferFloat64_eq_auto :
    @instTensorTypeBufferFloat64 = @KernelLang.Host.tensorTypeAuto64 :=
  KernelLang.Host.Lemmas.tensorTypeAuto64_eq.symm

end NumLean
