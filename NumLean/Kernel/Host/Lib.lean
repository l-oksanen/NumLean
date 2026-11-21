module

public import NumLean.Kernel.Host.Lib.Gemm
public import NumLean.Kernel.Host.Lib.Reduce
public import NumLean.Kernel.Host.Lib.Update
public import NumLean.Kernel.Host.Ops

/-!
# The kernels of the library, compiled on the host

Every kernel that an operation of `NumLean/Kernel/Ops/` launches (the operations behind `tensorRingOpsOfKernels`,
`Ring/TensorRingOps.lean`) has compiled code at `Float32` and `Float64`: `X.host32`, `X.host64`, a
`Host.Code` for a kernel and a `Host.Family` for a family indexed by the number of axes of a launch.

* `Host/Lib/Update.lean`: `axpyN`, `scatterOpK` (three families), `mulK`, `scatterK`, `scatterAddK`, `gerK`,
  `scalS`, `placeS`;
* `Host/Lib/Reduce.lean`: `sumLanes8`, `dotLanes8`, `sumLanesN8`, `dotLanesN8`, `gemvLanesN8`;
* `Host/Lib/Gemm.lean`: `gatherK`, `gemmBatch`, `Ops.gemmRegStd`, `sliceK`.

**The families** are compiled for the members `0, …, 6`. A launch of a member beyond the table runs the
semantics, with a message on standard error.

**How an operation uses them.** An operation of `Ops/` is written with the launches of `KernelOps`
(`(axpyN r).runInPlace …`); its compiled form is the same text with the launch replaced by the compiled one
(`axpyN.host64.runInPlaceS r …`, `Host/Front.lean`), and the two are equal by the theorems of
`Host/FrontLemmas.lean`. `Host/Ops.lean` has the first of these forms, over the codes `Host.LibCodes R`;
`Host.codes32` and `Host.codes64` here are the codes of the two scalars: `Host.Ops.axpyR Host.codes64 …` is
`Ops.axpyR` at `Float64`, compiled.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

/-- **The compiled code of the kernels of the library at `Float32`.** -/
def codes32 : LibCodes Float32 where
  axpyN := axpyN.host32
  scatterOpK := scatterOpK.host32
  mulK := mulK.host32
  scatterK := scatterK.host32
  scatterAddK := scatterAddK.host32
  gerK := gerK.host32
  scalS := scalS.host32
  placeS := placeS.host32
  sumLanes8 := sumLanes8.host32
  dotLanes8 := dotLanes8.host32
  sumLanesN8 := sumLanesN8.host32
  dotLanesN8 := dotLanesN8.host32
  gemvLanesN8 := gemvLanesN8.host32
  gatherK := gatherK.host32
  gemmBatch := gemmBatch.host32
  sliceK := sliceK.host32
  gemmRegStd := Ops.gemmRegStd.host32

/-- **The compiled code of the kernels of the library at `Float64`.** -/
def codes64 : LibCodes Float64 where
  axpyN := axpyN.host64
  scatterOpK := scatterOpK.host64
  mulK := mulK.host64
  scatterK := scatterK.host64
  scatterAddK := scatterAddK.host64
  gerK := gerK.host64
  scalS := scalS.host64
  placeS := placeS.host64
  sumLanes8 := sumLanes8.host64
  dotLanes8 := dotLanes8.host64
  sumLanesN8 := sumLanesN8.host64
  dotLanesN8 := dotLanesN8.host64
  gemvLanesN8 := gemvLanesN8.host64
  gatherK := gatherK.host64
  gemmBatch := gemmBatch.host64
  sliceK := sliceK.host64
  gemmRegStd := Ops.gemmRegStd.host64

end NumLean.KernelLang.Host
