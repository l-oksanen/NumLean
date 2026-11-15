module

public import NumLean.Interface.Host.Internal.Array
public import NumLean.Interface.Host.Internal.Buffer
public import NumLean.Interface.Host.Internal.BufferTensorKernel
public import NumLean.Interface.Host.Internal.Complex64.NativeKernels
public import NumLean.Interface.Host.Internal.Complex64.NativeTensorAlgebra
public import NumLean.Interface.Host.Internal.Complex64.RealAction
public import NumLean.Interface.Host.Internal.Complex64.TensorAlgebra
public import NumLean.Interface.Host.Internal.LayoutWalk
public import NumLean.Interface.Host.Internal.StridedTensorAlgebra
public import NumLean.Interface.Host.Internal.StridedTensorKernel
public import NumLean.Interface.Host.Internal.StridedTensorType
public import NumLean.Interface.Host.Internal.TensorAlgebra
public import NumLean.Interface.Host.Internal.TensorKernel
public import NumLean.Interface.Host.Internal.TensorScatter
public import NumLean.Interface.Host.Internal.TensorType

/-!
# Host implementations of the `Interface/` classes

This file declares nothing; importing it brings every host instance of the classes of `Interface/`.
The files are in `Interface/Host/Internal/`.

**`ArrayType`** (`Interface/ArrayType.lean`):
* `ArrayType (Array K) K`: `Internal/Array.lean`; `Array K` is the specification storage (used at `ℝ`
  and for the exact laws).
* `ArrayType (Buffer K) K` for every `ByteRepr K`: `Internal/Buffer.lean`; every method is a direct
  `Buffer` function, `copyRange` is a `memcpy` (`Storage/BufferOps.lean`).

**Generic instances** for every `ArrayType Ks K` (all of them `low` priority, so that a
storage-specific instance wins). They run the strided walks of `Internal/LayoutWalk.lean`
(`Tensor.walk1`/`walk2`/`walk3`, `layoutCount`, `layoutContiguous`) on the packed payload:
* `TensorType Ks`: `Internal/TensorType.lean`, with the loops in `Internal/StridedTensorType.lean`.
* `TensorRingOps Ks K` (`[RingOps K] [Star K]`): `Internal/TensorAlgebra.lean`, loops in
  `Internal/StridedTensorAlgebra.lean`. The exact `LawfulTensorRingOps` instance is at `Array` storage only.
* `TensorScatterAddOps Ks K`: `Internal/TensorScatter.lean`; the lawful instance is at `Array` only,
  because the float accumulation order is observable.
* `TensorKernelOps Ks K` and `ComplexTensorKernelOps Ks K` with their lawful instances:
  `Internal/TensorKernel.lean`, loops in `Internal/StridedTensorKernel.lean`.

**Storage-specific instances**:
* `TensorKernelOps (Buffer K) K`: `Internal/BufferTensorKernel.lean`; the `Buffer` fast path, default
  priority over the generic one: a map or zip over a contiguous layout is `Buffer.mapInPlace` /
  `Buffer.zipWithInPlace`.
* `TensorRingOps (Buffer Complex64) Complex64`: `Internal/Complex64/TensorAlgebra.lean`; `tensorDot`,
  `tensorGemv`, `tensorGemm`, `tensorGemvNew` and `tensorGemmNew` run the C kernels of
  `c/complex64_tensor_ops.c` through `Internal/Complex64/NativeTensorAlgebra.lean` (bound in
  `Internal/Complex64/NativeKernels.lean`); default priority over the generic `low` instance, with the
  same logical bodies.
* The real action on `Complex64` tensors (`SMul Float64`, `Axpy Float64`, `Inner Float64`):
  `Internal/Complex64/RealAction.lean`, the native `realScal`/`realAxpy`/`realDot` kernels.

The laws of the host instances against floating-point rounding (`LawfulRoundingROps` and the
`LawfulRounding…` tensor classes) are in `Rounding/Instances.lean`.
-/

@[expose] public section
