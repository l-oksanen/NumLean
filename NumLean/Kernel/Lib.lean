module

public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.Gemm
public import NumLean.Kernel.Lib.GemmLemmas
public import NumLean.Kernel.Lib.IVec
public import NumLean.Kernel.Lib.IVecLemmas
public import NumLean.Kernel.Lib.Internal.GemmReg
public import NumLean.Kernel.Lib.Internal.GemmTiled
public import NumLean.Kernel.Lib.Internal.Reduce
public import NumLean.Kernel.Lib.Internal.Update
public import NumLean.Kernel.Lib.LinAlg
public import NumLean.Kernel.Lib.Reduce
public import NumLean.Kernel.Lib.ReduceLemmas
public import NumLean.Kernel.Lib.ReduceRun
public import NumLean.Kernel.Lib.UInt
public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.UpdateLemmas

/-!
# Lib: functions to call from kernels

Kernel functions with a specification, an implementation in the kernel notation and a proof (`LinAlg`: `matmul`,
`matvec`, `transpose`, `outer`, `eye`, `det`, `inv`), and primitives (`UInt`: unsigned integers with modular
arithmetic; `IVec`: small arrays of integers; `Fma`), and kernels with their proofs: the matrix product as a
work-group program (`Gemm`), the sum and the dot product as a fixed tree (`Reduce`).
-/
