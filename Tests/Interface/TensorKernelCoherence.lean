module

public import NumLean
public meta import NumLean

/-! The instances of `TensorKernelOps` found at the scalars: the `Buffer` instance at
`Float64`/`Float32` and the generic instance at `ℝ`. The models (`RealModelOps`) do not carry the
element-wise kernels: a generic `[RealModelOps R Rs]` does not give `TensorKernelOps Rs R`. -/

open NumLean

example : (inferInstance : TensorKernelOps (Buffer Float64) Float64) =
    instTensorKernelOpsBuffer := rfl
example : (inferInstance : TensorKernelOps (Buffer Float32) Float32) =
    instTensorKernelOpsBuffer := rfl
example : (inferInstance : TensorKernelOps (Array ℝ) ℝ) =
    instTensorKernelOpsOfArrayType := rfl

example : LawfulTensorKernelOps (Buffer Float64) Float64 := inferInstance
example : LawfulTensorKernelOps (Buffer Float32) Float32 := inferInstance
example : LawfulTensorKernelOps (Array ℝ) ℝ := inferInstance
