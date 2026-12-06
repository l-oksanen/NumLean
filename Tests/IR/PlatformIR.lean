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
* `mapKnown` (a `Tensor.map` in each branch, at `Float64`) compiles the map of the `cpu` branch as the same map
  outside a selection (`mapOutside`, a different constant so that the compiler does not share the two families):
  the same needles (the loop, the scalar function, the launch of a compiled member, the tree) are present in both
  or absent in both; and the function of the `gpu` branch (`Float.cos`) is not in the code.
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

run_meta do
  assertIRHas ``sumKnown ["cpuOnlySum"] (family := true)
  assertIRLacks ``sumKnown ["gpuOnlySum", "HasPlatform", "NumLean.Platform."] (family := true)
  assertIRHas ``sumGeneric ["cpuOnlySum", "gpuOnlySum", "NumLean.Platform.gpu"] (family := true)
  assertIRHas ``mapKnown ["Buffer.mapUIdx.loop", "Float.sin", "Float.exp"] (family := true)
  for needle in ["Buffer.mapUIdx.loop", "Buffer.ofUFn.loop", "Float.sin", "Compiled", "MapExpr", "app ", "pap "] do
    let outside ← countIn ``mapOutside needle
    let known ← countIn ``mapKnown needle
    unless (outside == 0) == (known == 0) do
      throwError "`{needle}`: {outside} times in the map outside a selection, {known} times in the branch"
  assertIRLacks ``mapKnown ["Float.cos", "NumLean.Platform."] (family := true)

end NumLean.Tests.PlatformIR
