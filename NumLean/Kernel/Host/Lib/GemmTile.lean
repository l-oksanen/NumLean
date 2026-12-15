/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.Gemm.Entry
public meta import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Lib.Gemm.TileCP
public meta import NumLean.Kernel.Lib.Gemm.TileCP
public import NumLean.Kernel.Lib.Gemm.TileSizes
public meta import NumLean.Kernel.Lib.Gemm.TileSizes

/-!
# The kernels of the matrix product by tiles, compiled on the host

`@[kernel_extern]` on the closed instances of `gemmTileC` (`Lib/Gemm/TileC.lean`) and on `gemmEntryA`. Each gets
`X.host32` and `X.host64` (`Host/Extern/Attr.lean`).

| kernel | for | second build |
|---|---|---|
| `gemmTileC8x48`, `gemmTileC4x16` | `Float32` on a CPU with AVX-512 | `avx512f` |
| `gemmTileC8x24`, `gemmTileC4x8` | `Float64` on a CPU with AVX-512 | `avx512f` |
| `gemmTileC6x16` | `Float32` with 256-bit vectors | |
| `gemmTileC6x8` | `Float64` with 256-bit vectors | |
| `gemmEntryA` | a matrix smaller than a tile | |
| `gemmTileCP8x48`, `gemmTileCP4x16`, `gemmTileCP8x24`, `gemmTileCP4x8` | the same on packed panels of `B` | `avx512f` |
| `gemmTileCP6x16`, `gemmTileCP6x8` | the same on packed panels of `B` | |
| `gemmPackB48`, `gemmPackB24`, `gemmPackB16`, `gemmPackB8` | the panels (`gemmPackB`) | |

`gemmTileC8x48.cpu ()` (declared by the attribute for the second build) is whether the CPU that runs has AVX-512:
`Host/Ops/Gemm.lean` chooses the tiles by it.

Every kernel here but `gemmEntryA` is `parallel := true`: a launch may run its groups (tiles, or rows of panels)
on several threads (`Host/Extern/Par.lean`). Each tile and each panel row is stored by one group and computed by the
same code whatever thread runs it, so the product has the same bits for every team (`Host.Compiled.trustedCall`,
clause (7); the launches are independent, `Gemm.Lemmas.tileC_independent`, `tileCP_independent`,
`packB_independent`).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The tiles

The closed instances of `gemmTileC` that the host compiles. A tile is as many sums as a
CPU keeps in registers: `8 x 48` scalars of `Float32` are 24 vectors of 512 bits, of the 32 registers; `6 x 16`
are 12 vectors of 256 bits, of the 16. -/


attribute [kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw") (parallel := true)] gemmTileC8x48 gemmTileC4x16
  gemmTileC8x24 gemmTileC4x8

attribute [kernel_extern (parallel := true)] gemmTileC6x16 gemmTileC6x8

attribute [kernel_extern] gemmEntryA

/-! ### The tiles on packed panels of `B`, and the panels

The same tiles reading `B` from panels (`gemmTileCP`, `Lib/Gemm/TileCP.lean`), and the kernels that make the
panels (`gemmPackB`), one per width of a tile. -/



attribute [kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw") (parallel := true)] gemmTileCP8x48
  gemmTileCP4x16 gemmTileCP8x24 gemmTileCP4x8

attribute [kernel_extern (parallel := true)] gemmTileCP6x16 gemmTileCP6x8

attribute [kernel_extern (parallel := true)] gemmPackB48 gemmPackB24 gemmPackB16 gemmPackB8

end NumLean.KernelLang
