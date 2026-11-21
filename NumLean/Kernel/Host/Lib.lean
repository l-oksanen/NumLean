module

public import NumLean.Kernel.Host.Lib.Gemm
public import NumLean.Kernel.Host.Lib.Reduce
public import NumLean.Kernel.Host.Lib.Update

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
`Host/FrontLemmas.lean`.
-/
