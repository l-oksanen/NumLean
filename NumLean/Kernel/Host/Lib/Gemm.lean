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

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6)] gatherK

attribute [kernel_extern] gemmBatch sliceK Ops.gemmRegStd

end NumLean.KernelLang
