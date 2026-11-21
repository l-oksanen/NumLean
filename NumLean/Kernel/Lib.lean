module

public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Lib.IVec
public import NumLean.Kernel.Lib.IVecLemmas
public import NumLean.Kernel.Lib.LinAlg
public import NumLean.Kernel.Lib.UInt

/-!
# Lib: functions to call from kernels

Kernel functions with a specification, an implementation in the kernel notation and a proof (`LinAlg`: `matmul`,
`matvec`, `transpose`, `outer`, `eye`, `det`, `inv`), and primitives (`UInt`: unsigned integers with modular
arithmetic; `IVec`: small arrays of integers; `Fma`).
-/
