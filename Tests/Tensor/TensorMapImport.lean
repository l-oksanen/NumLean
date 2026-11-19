module

public import NumLean.Tensor.Operations
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Scalar.Internal.Float64.RealModel
public import NumLean.Scalar.Internal.Real.RealModel

/-!
# `Tensor.map` with only `NumLean.Tensor.Operations` and the scalar models imported

`NumLean.Tensor.Operations` imports `NumLean.Kernel`, so `compile_kernel` as a default
argument works in a module that does not import `NumLean`.
-/

@[expose] public section

namespace NumLean.Tests.TensorMapImport

open NumLean

def mapFloat64 (x : Float64^[5]) : Float64^[5] := x.map fun v => 2 * ROps.sin v + ROps.exp v

noncomputable def mapReal (x : ℝ^[5]) : ℝ^[5] := x.map fun v => 2 * ROps.sin v + ROps.exp v

end NumLean.Tests.TensorMapImport
