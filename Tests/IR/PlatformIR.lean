/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Meta.CodegenCheck
public meta import NumLean
public meta import NumLean.Meta.CodegenCheck

/-!
# IR of `Platform.select`

`Platform.select` is `@[macro_inline]`: where the scalar is known (`Float64`) the compiled code has no test
of the platform and no code of the `gpu` branch; in code generic in the model it is a read of the
dictionary and a branch to the code of both. Checked on the final IR (`NumLean.CodegenCheck`):

* `sumKnown` (at `Float64`) does not call `gpuOnlySum`, the `gpu` branch, and its family mentions no
  `HasPlatform` and no `Platform`;
* `sumGeneric` (generic in the model) calls both branches, `cpuOnlySum` and `gpuOnlySum`;
* `mapKnown` (a `Tensor.map` in each branch, at `Float64`) runs the map of the `cpu` branch as `mapOutside` runs
  the same map outside a selection: `map_code` compiles a member for each map (`mapKnown.map_1`,
  `mapKnown.map_2`), and the code calls the member of the `cpu` branch (`mapKnown.map_1.host64`), as `mapOutside`
  calls its own (`mapOutside.map_1.host64`), with the loop below the floor of the tuning table. The member of the
  `gpu` branch (`mapKnown.map_2`) and its function (`Float.cos`, as `ElementaryCalls.cos64`) are not in the code. (The two families are not
  compared needle by needle: the compiler shares the specialisations of equal terms and names them after the first
  declaration.)
* `ofSel64` (`ofSelG` at `Float64`: code generic in the model, `@[jit_precompile Float64]`, a `Tensor.ofFnK` in each
  branch) calls the typed launch of the `cpu` site (`ofSelG.ofFnK_1.launch64`, which finds the body compiled with the module),
  and has no code of the `gpu` site (`ofSelG.ofFnK_2`, `ofSelG.jitOfFn_2`) and no test of the platform;
* `mapSel64` (`mapSelG` at `Float64`: a `Tensor.map` in each branch, generic in the model) runs the map of the
  `cpu` branch by the instance of the scalar: the loop below the floor of the tuning key `map`, the JIT's
  `Host.Jit.mapJit` above it (a map is not a site of `@[jit_precompile]`: its kernel is compiled at its first
  launch), and no test of the platform.
-/

namespace NumLean.Tests.PlatformIR

open NumLean NumLean.CodegenCheck

/-- The `gpu` branch: a sum right to left. -/
@[noinline] def gpuOnlySum {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R :=
  (List.finRange n).foldr (fun i s => x[i] + s) 0

/-- The `cpu` branch: `Tensor.sum`. -/
@[noinline] def cpuOnlySum {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R :=
  x.sum

/-- The selection at a known scalar. -/
@[noinline] def sumKnown (x : Float64^[1024]) : Float64 :=
  Platform.select Float64 (cpu := cpuOnlySum x) (gpu := gpuOnlySum x)

/-- The selection generic in the model. -/
@[noinline] def sumGeneric {R Rs : Type} [RealModelOps R Rs] (x : R^[1024]) : R :=
  Platform.select R (cpu := cpuOnlySum x) (gpu := gpuOnlySum x)

/-- The map outside a selection. -/
@[noinline] def mapOutside (x : Float64^[1024]) : Float64^[1024] :=
  x.map fun v => ROps.sin v * 3 + ROps.exp v

/-- A map in each branch at a known scalar. -/
@[noinline] def mapKnown (x : Float64^[1024]) : Float64^[1024] :=
  Platform.select Float64
    (cpu := x.map fun v => ROps.sin v * 2 + ROps.exp v)
    (gpu := x.map fun v => ROps.cos v * 2 + ROps.exp v)

/-- A `Tensor.ofFnK` in each branch, generic in the model, precompiled at `Float64`. -/
@[jit_precompile Float64]
def ofSelG {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R^[n] :=
  Platform.select R
    (cpu := Tensor.ofFnK fun i => x[i] * x[i] + x[i])
    (gpu := Tensor.ofFnK fun i => x[i] + x[i])

/-- `ofSelG` at `Float64`. -/
@[noinline] def ofSel64 (x : Float64^[1024]) : Float64^[1024] := ofSelG x

/-- A `Tensor.map` in each branch, generic in the model. -/
def mapSelG {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R^[n] :=
  Platform.select R
    (cpu := x.map fun v => v * v + v)
    (gpu := x.map fun v => v + v)

/-- `mapSelG` at `Float64`. -/
@[noinline] def mapSel64 (x : Float64^[1024]) : Float64^[1024] := mapSelG x

run_meta do
  assertIRHas ``sumKnown ["cpuOnlySum"] (family := true)
  assertIRLacks ``sumKnown ["gpuOnlySum", "HasPlatform", "NumLean.Platform."] (family := true)
  assertIRHas ``sumGeneric ["cpuOnlySum", "gpuOnlySum", "NumLean.Platform.gpu"] (family := true)
  assertIRHas ``mapKnown ["Buffer.mapUIdx.loop", "ElementaryCalls.sin64", "ElementaryCalls.exp64"] (family := true)
  assertIRHas ``mapOutside ["mapOutside.map_1.host64", "Buffer.mapUIdx.loop"] (family := true)
  assertIRHas ``mapKnown ["mapKnown.map_1.host64"]
  assertIRLacks ``mapKnown ["mapKnown.map_2", "Float.cos", "ElementaryCalls.cos64", "NumLean.Platform."] (family := true)
  assertIRHas ``ofSel64 ["ofSelG.jitOfFn_1", "ofSelG.ofFnK_1.launch64"] (family := true)
  assertIRLacks ``ofSel64 ["ofSelG.ofFnK_2", "ofSelG.jitOfFn_2", "NumLean.Platform."] (family := true)
  assertIRHas ``mapSel64 ["Buffer.mapUIdx.loop", "Host.Jit.mapJit"] (family := true)
  assertIRLacks ``mapSel64 ["NumLean.Platform."] (family := true)

end NumLean.Tests.PlatformIR
