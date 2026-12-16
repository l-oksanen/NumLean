/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Map.Compile
public meta import NumLean.Kernel.Map.Compile
public import NumLean.Kernel.Host.Model

/-!
# `Tensor.map` with the module of the maps and the scalar models imported

`NumLean.Kernel.Map.Compile` is the import of a module that writes maps and does not import `NumLean`: the tactic
`compile_map` runs while the call site is elaborated, so it is a `meta` import too.
-/

@[expose] public section

namespace NumLean.Tests.TensorMapImport

open NumLean

def mapFloat64 (x : Float64^[5]) : Float64^[5] := x.map fun v => 2 * ROps.sin v + ROps.exp v

noncomputable def mapReal (x : ℝ^[5]) : ℝ^[5] := x.map fun v => 2 * ROps.sin v + ROps.exp v

end NumLean.Tests.TensorMapImport
