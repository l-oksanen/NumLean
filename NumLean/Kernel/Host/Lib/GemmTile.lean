module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.GemmTile
public meta import NumLean.Kernel.Lib.GemmTile

/-!
# The kernels of the matrix product by tiles, compiled on the host

`@[kernel_extern]` on the closed instances of `gemmTile` and `untileA` (`Lib/GemmTile.lean`) and on `gemmEntryA`.
Each gets `X.host32` and `X.host64` (`Host/Attr.lean`).

| kernel | for | second build |
|---|---|---|
| `gemmTile8x48`, `gemmTile4x16` | `Float32` on a CPU with AVX-512 | `avx512f` |
| `gemmTile8x24`, `gemmTile4x8` | `Float64` on a CPU with AVX-512 | `avx512f` |
| `gemmTile6x16` | `Float32` with 256-bit vectors | |
| `gemmTile6x8` | `Float64` with 256-bit vectors | |
| `untileA…` | the matrix from the tiles of each size | |
| `gemmEntryA` | a matrix smaller than a tile | |

`gemmTile8x48.cpu ()` (declared by the attribute for the second build) is whether the CPU that runs has AVX-512:
`Host/GemmFast.lean` chooses the tiles by it.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (wide := "avx512f")] gemmTile8x48 gemmTile4x16 gemmTile8x24 gemmTile4x8

attribute [kernel_extern] gemmTile6x16 gemmTile6x8

attribute [kernel_extern] untileA8x48 untileA4x16 untileA6x16 untileA8x24 untileA4x8 untileA6x8

attribute [kernel_extern] gemmEntryA

end NumLean.KernelLang
