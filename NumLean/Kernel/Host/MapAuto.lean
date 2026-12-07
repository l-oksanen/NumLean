/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.MapMax
public import NumLean.Kernel.Host.Tuning.Built

/-!
# `TensorKernelOps` of the host: the instances of `Float32` and `Float64`

The one instance of `TensorKernelOps (Buffer Float64) Float64` and of `TensorKernelOps (Buffer Float32) Float32`
(`instTensorKernelOpsF64`, `instTensorKernelOpsF32`):

* `tensorMap`, `tensorZip`: the loops of `Buffer` (`Buffer.tensorMap`, `Buffer.tensorZip`). A map whose function
  has compiled code runs that code instead: the code is found at the call by instance search (`MapCode₁`,
  `MapCode₂`, `Host/MapCode.lean`) and launched by `Host.mapRunFn₁`, `Host.mapRunFn₂` (`Host/Ops/Map.lean`);
* `tensorMapMax`: `Host.mapMaxAuto` (`Host/Ops/MapMax.lean`): the compiled fold of the maximum of the library for
  the trees of `maxEntry` and `minEntry`, from the floor of the tuning key `mapMax` on; the loop otherwise. The
  instance is resolved where the scalar is concrete, so a generic `maxEntry`, `softmax`, `logSumExp` called at
  `Float64` runs the compiled fold;
* `tensorMapSum`: the loop of the generic instance (`ArrayType.tensorMapSum`).

The instances are lawful with the laws of the generic loops (`instLawfulTensorKernelOpsF64`, `…F32`,
`Host/MapAutoLemmas.lean`): no bit changes.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- The construction of the instance `TensorKernelOps (Buffer Float64) Float64`: the maps of the `Buffer` instance,
`tensorMapMax` with the compiled folds of the library (`mapMaxAuto`). -/
@[instance_reducible] def Internal.tensorKernelOpsF64 : TensorKernelOps (Buffer Float64) Float64 where
  tensorMap f _ _ _ := Buffer.tensorMap f
  tensorZip f _ _ _ := Buffer.tensorZip f
  tensorMapMax f k _ _ := mapMaxAuto (HasFamilyCode.family (fam := maxVar64) (R := Float64))
    (HasFamilyCode.family (fam := maxNeg64) (R := Float64)) (Tuning.current.f64.floor .mapMax) f k
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f

/-- The construction of the instance `TensorKernelOps (Buffer Float32) Float32`. -/
@[instance_reducible] def Internal.tensorKernelOpsF32 : TensorKernelOps (Buffer Float32) Float32 where
  tensorMap f _ _ _ := Buffer.tensorMap f
  tensorZip f _ _ _ := Buffer.tensorZip f
  tensorMapMax f k _ _ := mapMaxAuto (HasFamilyCode.family (fam := maxVar32) (R := Float32))
    (HasFamilyCode.family (fam := maxNeg32) (R := Float32)) (Tuning.current.f32.floor .mapMax) f k
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f

/-- **The element-wise maps of `Float64` on the host, with the compiled folds of the maximum of the library**: the
one instance of `TensorKernelOps (Buffer Float64) Float64`. -/
instance instTensorKernelOpsF64 : TensorKernelOps (Buffer Float64) Float64 :=
  Internal.tensorKernelOpsF64

/-- **The element-wise maps of `Float32` on the host, with the compiled folds of the maximum of the library**: the
one instance of `TensorKernelOps (Buffer Float32) Float32`. -/
instance instTensorKernelOpsF32 : TensorKernelOps (Buffer Float32) Float32 :=
  Internal.tensorKernelOpsF32

end NumLean.KernelLang.Host
