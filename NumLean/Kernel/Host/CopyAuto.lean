module

public import NumLean.Interface.Host.FloatTensorType
public import NumLean.Kernel.Host.CopyLemmas

/-!
# `TensorType` of the host

* `Host.tensorTypeAuto F thr : TensorType (Buffer R)`: NumLean's generic `TensorType` (`Internal.instTensorTypeKs`)
  with `copySlice` by the dispatch `Host.copySliceAuto F thr` (`Host/Copy.lean`), and its laws;
* `Host.tensorTypeAuto32`, `tensorTypeAuto64`: at `Float32`, `Float64`, the compiled members `copyN.host32`,
  `copyN.host64` and the measured thresholds `Host.copyThreshold32`, `copyThreshold64`. They are **the code** of
  the instances `instTensorTypeBufferFloat32`, `instTensorTypeBufferFloat64` (`Interface/Host/FloatTensorType.lean`),
  attached by `@[csimp]` (`Host/CopyCode.lean`).

The other methods (`copyGather`, `copySliceSelf`, `swapSliceSelf`) are NumLean's loops. The law of `copySlice` is
`Host.Lemmas.toVector_copySliceAuto` (`Host/CopyLemmas.lean`); there are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {nb : Nat} [ByteRepr R nb]
  [NeZero nb] [HasDefaultFlatRepr R (Buffer R)]

/-- **The data movement of the host**: NumLean's generic `TensorType`, with `copySlice` by the compiled launch where
it serves. -/
@[instance_reducible, inline] def tensorTypeAuto (F : Family (fun r => (copyN r).toKernel) R) (thr : Nat) :
    TensorType (Buffer R) where
  copyGather := ArrayType.copyGather
  toVector_copyGather := ArrayType.toVector_copyGather
  copySlice := copySliceAuto F thr
  toVector_copySlice := Lemmas.toVector_copySliceAuto F thr
  copySliceSelf := ArrayType.copySliceSelf
  toVector_copySliceSelf _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _
  swapSliceSelf := ArrayType.swapSliceSelf
  toVector_swapSliceSelf _ _ _ _ _ _ := Tensor.Lemmas.toVector_ofVector _

/-- The number of entries below which the `copySlice` of `Float32` runs NumLean's loop. -/
def copyThreshold32 : Nat := 512

/-- The number of entries below which the `copySlice` of `Float64` runs NumLean's loop. -/
def copyThreshold64 : Nat := 512

/-- **The data movement of `Float32` on the host.** The code of the instance `instTensorTypeBufferFloat32`. -/
@[instance_reducible] def tensorTypeAuto32 : TensorType (Buffer Float32) := tensorTypeAuto copyN.host32 copyThreshold32

/-- **The data movement of `Float64` on the host.** The code of the instance `instTensorTypeBufferFloat64`. -/
@[instance_reducible] def tensorTypeAuto64 : TensorType (Buffer Float64) := tensorTypeAuto copyN.host64 copyThreshold64

end NumLean.KernelLang.Host
