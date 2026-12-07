/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.MapAuto
public import NumLean.Kernel.Host.Ops.MapMaxLemmas

/-!
# `TensorKernelOps` of the host: the instances are lawful

`instLawfulTensorKernelOpsF64`, `instLawfulTensorKernelOpsF32`: `LawfulTensorKernelOps` for the instances of
`Host/MapAuto.lean`. The maps are those of the `Buffer` instance; the fold of the maximum is the fold of the law,
compiled or not (`Host.Lemmas.mapMaxAuto_eq`, `Host/Ops/MapMaxLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

attribute [local instance] Internal.tensorKernelOpsF64 Internal.tensorKernelOpsF32

/-- **Lawful at `Float64`**: the maps are those of the `Buffer` instance, the fold of the maximum is the fold of the
law compiled or not (`Host.Lemmas.mapMaxAuto_eq`). -/
instance instLawfulTensorKernelOpsF64 : LawfulTensorKernelOps (Buffer Float64) Float64 where
  toVector_tensorMap := by intros; exact Tensor.Lemmas.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.Lemmas.toVector_ofVector _
  tensorMapMax_eq_foldl f k params hk _ _ xs xmap := Lemmas.mapMaxAuto_eq _ _ _ f k params hk xs xmap
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

/-- **Lawful at `Float32`**. -/
instance instLawfulTensorKernelOpsF32 : LawfulTensorKernelOps (Buffer Float32) Float32 where
  toVector_tensorMap := by intros; exact Tensor.Lemmas.toVector_ofVector _
  toVector_tensorZip := by intros; exact Tensor.Lemmas.toVector_ofVector _
  tensorMapMax_eq_foldl f k params hk _ _ xs xmap := Lemmas.mapMaxAuto_eq _ _ _ f k params hk xs xmap
  tensorMapSum_eq_vector_tensorSum := by intros; rfl

end NumLean.KernelLang.Host
