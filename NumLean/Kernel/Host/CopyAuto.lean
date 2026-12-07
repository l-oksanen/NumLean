/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Interface.Host.Float
public import NumLean.Kernel.Host.Ops.CopyLemmas
public import NumLean.Kernel.Host.Tuning.Built
public import NumLean.Kernel.Host.Extern.Par
public import NumLean.Kernel.Host.Codes

/-!
# `TensorType` of the host

* `Host.tensorTypeAuto F thr : TensorType (Buffer R)`: NumLean's generic `TensorType` (`Internal.instTensorTypeKs`)
  with `copySlice` by the dispatch `Host.copySliceAuto F thr` (`Host/Ops/Copy.lean`), and its laws;
* `Host.tensorTypeAuto32`, `tensorTypeAuto64`: at `Float32`, `Float64`, the compiled members `updN.set.host32`,
  `updN.set.host64` and the floor of the key `copySlice` in the tuning tables of this build (`Host.Tuning.current`; by
  default the measured threshold `Host.Tuning.thresholdsOne .copySlice`, `Host/Tuning.lean`; the dispatch is
  equal to NumLean's loop for every threshold, so a tuning file changes its speed only). They are **the code** of
  the instances `instTensorTypeBufferFloat32`, `instTensorTypeBufferFloat64` (`Interface/Host/Float.lean`),
  attached by `@[csimp]` (`Kernel/Host/CsimpSwaps.lean`; the equality: `Host/CopyAutoLemmas.lean`).

The other methods (`copyGather`, `copySliceSelf`, `swapSliceSelf`) are NumLean's loops. The law of `copySlice` is
`Host.Lemmas.toVector_copySliceAuto` (`Host/Ops/CopyLemmas.lean`); there are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nb : Nat} [ByteRepr R nb]
  [NeZero nb] [HasDefaultFlatRepr R (Buffer R)]

/-- **The data movement of the host**: NumLean's generic `TensorType`, with `copySlice` by the compiled launch where
it serves. -/
@[instance_reducible, inline] def tensorTypeAuto (F : Family (fun r => (updN .set r).toKernel) R) (thr : Nat)
    (team : Nat → Nat := fun _ => 1) : TensorType (Buffer R) where
  copyGather := ArrayType.copyGather
  toVector_copyGather := ArrayType.toVector_copyGather
  copySlice src srcMap dst dstMap hdst := copySliceAuto F thr src srcMap dst dstMap hdst team
  toVector_copySlice src srcMap dst dstMap hdst :=
    Lemmas.toVector_copySliceAuto F thr src srcMap dst dstMap hdst (team := team)
  copySliceSelf := ArrayType.copySliceSelf
  toVector_copySliceSelf _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _
  swapSliceSelf := ArrayType.swapSliceSelf
  toVector_swapSliceSelf _ _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _

/-- **The data movement of `Float32` on the host.** The code of the instance `instTensorTypeBufferFloat32`. -/
@[instance_reducible] def tensorTypeAuto32 : TensorType (Buffer Float32) := tensorTypeAuto updN.set.host32
  (Tuning.current.f32.floor .copySlice) fun work =>
    teamPer (Tuning.current.f32.schedOf .axpy .fast).memory.floor
      (Tuning.current.f32.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

/-- **The data movement of `Float64` on the host.** The code of the instance `instTensorTypeBufferFloat64`. -/
@[instance_reducible] def tensorTypeAuto64 : TensorType (Buffer Float64) := tensorTypeAuto updN.set.host64
  (Tuning.current.f64.floor .copySlice) fun work =>
    teamPer (Tuning.current.f64.schedOf .axpy .fast).memory.floor
      (Tuning.current.f64.schedOf .axpy .fast).memory.max.word (Par.cap ()).toNat work

end NumLean.KernelLang.Host
