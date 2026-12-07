/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Operations
public import NumLean.Tensor.OperationsLemmas
public import NumLean.Scalar.Model
public import NumLean.Kernel.Host.MapAuto

/-!
# `Tensor.map` with `NumLean.Tensor.Operations`, the scalar models and the float instance imported

`NumLean.Tensor.Operations` imports `NumLean.Interface.MapExpr`, so `compile_map` as a default
argument works in a module that does not import `NumLean`. At `Float64` the map needs the instance
`TensorKernelOps (Buffer Float64) Float64`, whose one declaration is in `NumLean/Kernel/Host/Ops/MapMax.lean`.
-/

@[expose] public section

namespace NumLean.Tests.TensorMapImport

open NumLean

def mapFloat64 (x : Float64^[5]) : Float64^[5] := x.map fun v => 2 * ROps.sin v + ROps.exp v

noncomputable def mapReal (x : ℝ^[5]) : ℝ^[5] := x.map fun v => 2 * ROps.sin v + ROps.exp v

end NumLean.Tests.TensorMapImport
