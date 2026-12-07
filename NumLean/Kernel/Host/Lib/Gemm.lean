/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.Gather
public meta import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.Gemm.Entry
public meta import NumLean.Kernel.Lib.Gemm.Entry

/-!
# The kernels of the matrix product of the library, compiled on the host

`@[kernel_extern]` on the gather and the batched product that the products by tiles of the host launch
(`Host.gemmNewByTiles`, `Host/Ops/Gemm.lean`) besides the tiles of `Host/Lib/GemmTile.lean` and the updates of
`Host/Lib/Update.lean`. Each gets `X.host32` and `X.host64` (`Host/Extern/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `gatherN r` | `Layout.gather` (the operands of every product) | the members `r = 0, …, 6` |
| `gemmBatch` | `Host.gemmNewByTiles` (a batch) | |

`gatherN` and `gemmBatch` have a second build for a CPU with AVX-512 (`wide := "avx512f"`: loops over
contiguous entries, which the C compiler vectorises wider).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] gatherN

attribute [kernel_extern (wide := "avx512f")] gemmBatch

end NumLean.KernelLang
