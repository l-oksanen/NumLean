module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.Gather
public meta import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GemmBatch
public meta import NumLean.Kernel.Lib.GemmBatch
public import NumLean.Kernel.Lib.Slice
public meta import NumLean.Kernel.Lib.Slice
public import NumLean.Kernel.Ops.Gemm
public meta import NumLean.Kernel.Ops.Gemm

/-!
# The kernels of the matrix product of the library, compiled on the host

`@[kernel_extern]` on the kernels that `Ops.gemmNew` and `Ops.gemmR` launch besides the updates of
`Host/Lib/Update.lean`. Each gets `X.host32` and `X.host64` (`Host/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `gatherK r` | `Layout.gather` (the operands of every product) | the members `r = 0, …, 6` |
| `gemmBatch` | `Ops.gemmNewR` (a batch of small matrices) | |
| `Ops.gemmRegStd` (`gemmReg 16 16 2 2 4 4`) | `Ops.gemmNewFast`, `Ops.gemmPart` (one matrix, large matrices) | |
| `sliceK` | `sliceT` (`Ops.gemmNewLoop`) | |

`gatherK` and `gemmBatch` have a second build for a CPU with AVX-512 (`wide := "avx512f"`: loops over
contiguous entries, which the C compiler vectorises wider). `Ops.gemmRegStd` has not: its text loads vectors of
four scalars, and the second build of the same text was measured faster at `Float32` (40 against 31 GFLOP/s at
`1000 x 1000`) and slower at `Float64` (28 against 33); a kernel with wider vector loads is what such a CPU
needs.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6) (wide := "avx512f")] gatherK

attribute [kernel_extern (wide := "avx512f")] gemmBatch

attribute [kernel_extern] sliceK Ops.gemmRegStd

end NumLean.KernelLang
