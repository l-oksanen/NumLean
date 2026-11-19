module

public import NumLean.Interface.Host.Internal.Complex64.TensorAlgebra

/-!
# The native `Complex64` tensor algebra

The instance `TensorRingOps (Buffer Complex64) Complex64`: `tensorDot`, `tensorGemv`, `tensorGemm`
and the fresh-output versions run the C kernels of `c/complex64_tensor_ops.c`
(`Internal/Complex64/NativeTensorAlgebra.lean`).
-/

@[expose] public section

namespace NumLean

/-- The tensor algebra of `Complex64` tensors: the generic loops, with the native `dot`, `gemv`,
`gemm`, `gemvNew` and `gemmNew`. Default priority, so it is chosen over the low-priority generic
instance. -/
instance instTensorRingOpsBufferComplex64 : TensorRingOps (Buffer Complex64) Complex64 :=
  NumLean.Internal.instTensorRingOpsBufferComplex64

end NumLean

