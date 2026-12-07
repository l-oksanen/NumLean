/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.MapMax
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Host.Jit.Map

/-!
# `TensorKernelOps` of the host: the instances of `Float32` and `Float64`

The one instance of `TensorKernelOps (Buffer Float64) Float64` and of `TensorKernelOps (Buffer Float32) Float32`
(`instTensorKernelOpsF64`, `instTensorKernelOpsF32`):

* `tensorMap`, `tensorZip`: logically the loops of `Buffer` (`Buffer.tensorMap`, `Buffer.tensorZip`); their compiled
  code runs the kernel of the tree by the JIT from the floor of the tuning keys `map` and `zip` on (`Host.Jit.mapB`,
  `zipB`, `Kernel/Host/Jit/Map.lean`): generic code that maps at these scalars reaches compiled code. A map whose
  function has compiled code runs that code instead: the code is found at the call by instance search (`MapCode₁`,
  `MapCode₂`, `Host/MapCode.lean`) and launched by `Host.mapRunFn₁`, `Host.mapRunFn₂` (`Host/Ops/Map.lean`);
* `tensorMapMax`: `Host.mapMaxAuto` (`Host/Ops/MapMax.lean`): the compiled fold of the maximum of the library for
  the trees of `maxEntry` and `minEntry`, from the floor of the tuning key `mapMax` on; the loop otherwise. The
  instance is resolved where the scalar is concrete, so a generic `maxEntry`, `softmax`, `logSumExp` called at
  `Float64` runs the compiled fold;
* `tensorMapSum`: the loop of the generic instance (`ArrayType.tensorMapSum`);
* `hostScalar`: the certificate of the host scalar (`hostScalar64`, `hostScalar32`, `TensorKernelOps.hostScalar`).

The instances are lawful with the laws of the generic loops (`instLawfulTensorKernelOpsF64`, `…F32`,
`Host/MapAutoLemmas.lean`): no bit changes.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The floor of the tuning key `map` at `Float64`**, a constant: the table is a literal of the build
(`Tuning.current`), so the floor is read once, at initialization, and a map compares its size with a value it
loads (`Host.Jit.mapBImpl`, and `map_code`'s `mapRunFn₁`, which compare with the same constant: the compiler shares
the comparison). Not inlined: a constant, not a lookup at every call. -/
@[noinline] def mapFloor64 : Nat := Tuning.current.f64.floor .map

/-- The floor of the tuning key `zip` at `Float64`, a constant (see `mapFloor64`). -/
@[noinline] def zipFloor64 : Nat := Tuning.current.f64.floor .zip

/-- The floor of the tuning key `map` at `Float32`, a constant (see `mapFloor64`). -/
@[noinline] def mapFloor32 : Nat := Tuning.current.f32.floor .map

/-- The floor of the tuning key `zip` at `Float32`, a constant (see `mapFloor64`). -/
@[noinline] def zipFloor32 : Nat := Tuning.current.f32.floor .zip

/-- The construction of the instance `TensorKernelOps (Buffer Float64) Float64`: the maps of the `Buffer` instance,
`tensorMapMax` with the compiled folds of the library (`mapMaxAuto`), and the certificate of the host scalar
(`hostScalar64`). -/
@[instance_reducible] def Internal.tensorKernelOpsF64 : TensorKernelOps (Buffer Float64) Float64 where
  tensorMap f k params hk := Jit.mapB hostScalar64 mapFloor64 f k params hk
  tensorZip f k params hk := Jit.zipB hostScalar64 zipFloor64 f k params hk
  tensorMapMax f k _ _ := mapMaxAuto (HasFamilyCode.family (fam := maxVar64) (R := Float64))
    (HasFamilyCode.family (fam := maxNeg64) (R := Float64)) (Tuning.current.f64.floor .mapMax) f k
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f
  hostScalar := some hostScalar64

/-- The construction of the instance `TensorKernelOps (Buffer Float32) Float32`. -/
@[instance_reducible] def Internal.tensorKernelOpsF32 : TensorKernelOps (Buffer Float32) Float32 where
  tensorMap f k params hk := Jit.mapB hostScalar32 mapFloor32 f k params hk
  tensorZip f k params hk := Jit.zipB hostScalar32 zipFloor32 f k params hk
  tensorMapMax f k _ _ := mapMaxAuto (HasFamilyCode.family (fam := maxVar32) (R := Float32))
    (HasFamilyCode.family (fam := maxNeg32) (R := Float32)) (Tuning.current.f32.floor .mapMax) f k
  tensorMapSum f _ _ _ := ArrayType.tensorMapSum f
  hostScalar := some hostScalar32

/-- **The element-wise maps of `Float64` on the host, with the compiled folds of the maximum of the library**: the
one instance of `TensorKernelOps (Buffer Float64) Float64`. -/
instance instTensorKernelOpsF64 : TensorKernelOps (Buffer Float64) Float64 :=
  Internal.tensorKernelOpsF64

/-- **The element-wise maps of `Float32` on the host, with the compiled folds of the maximum of the library**: the
one instance of `TensorKernelOps (Buffer Float32) Float32`. -/
instance instTensorKernelOpsF32 : TensorKernelOps (Buffer Float32) Float32 :=
  Internal.tensorKernelOpsF32

end NumLean.KernelLang.Host
