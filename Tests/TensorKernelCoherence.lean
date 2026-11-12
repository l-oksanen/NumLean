module

public import NumLean
public meta import NumLean

/-! Coherence of the low-priority generic `TensorKernelOps` instance with `RealModelOps`: the kernel
parent of the model is the `Buffer` instance at `Float64`/`Float32` and the generic instance at `ℝ`. -/

open NumLean

example : (RealModelOps.toTensorKernelOps : TensorKernelOps (Buffer Float64) Float64) =
    instTensorKernelOpsBuffer := rfl
example : (RealModelOps.toTensorKernelOps : TensorKernelOps (Buffer Float32) Float32) =
    instTensorKernelOpsBuffer := rfl
example : (RealModelOps.toTensorKernelOps : TensorKernelOps (Array ℝ) ℝ) =
    instTensorKernelOpsOfArrayType := rfl

example : LawfulTensorKernelOps (Buffer Float64) Float64 := inferInstance
example : LawfulTensorKernelOps (Buffer Float32) Float32 := inferInstance
example : LawfulTensorKernelOps (Array ℝ) ℝ := inferInstance
