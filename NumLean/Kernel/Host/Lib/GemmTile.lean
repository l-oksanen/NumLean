module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.Gemm.Entry
public meta import NumLean.Kernel.Lib.Gemm.Entry

/-!
# The kernels of the matrix product by tiles, compiled on the host

`@[kernel_extern]` on the closed instances of `gemmTileC` (`Lib/Gemm/TileC.lean`) and on `gemmEntryA`. Each gets
`X.host32` and `X.host64` (`Host/Attr.lean`).

| kernel | for | second build |
|---|---|---|
| `gemmTileC8x48`, `gemmTileC4x16` | `Float32` on a CPU with AVX-512 | `avx512f` |
| `gemmTileC8x24`, `gemmTileC4x8` | `Float64` on a CPU with AVX-512 | `avx512f` |
| `gemmTileC6x16` | `Float32` with 256-bit vectors | |
| `gemmTileC6x8` | `Float64` with 256-bit vectors | |
| `gemmEntryA` | a matrix smaller than a tile | |

`gemmTileC8x48.cpu ()` (declared by the attribute for the second build) is whether the CPU that runs has AVX-512:
`Host/GemmFast.lean` chooses the tiles by it.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The tiles

The closed instances of `gemmTileC` that the host compiles. A tile is as many sums as a
CPU keeps in registers: `8 x 48` scalars of `Float32` are 24 vectors of 512 bits, of the 32 registers; `6 x 16`
are 12 vectors of 256 bits, of the 16. -/

/-- Tiles of `8 x 48`: `Float32` in 512-bit vectors (three vectors a row). -/
def gemmTileC8x48 : Kernel := gemmTileC 8 48
/-- Tiles of `4 x 16`: `Float32` in 512-bit vectors, for the matrices without room for `8 x 48`. -/
def gemmTileC4x16 : Kernel := gemmTileC 4 16
/-- Tiles of `6 x 16`: `Float32` in 256-bit vectors. -/
def gemmTileC6x16 : Kernel := gemmTileC 6 16
/-- Tiles of `8 x 24`: `Float64` in 512-bit vectors (three vectors a row). -/
def gemmTileC8x24 : Kernel := gemmTileC 8 24
/-- Tiles of `4 x 8`: `Float64` in 512-bit vectors, for the matrices without room for `8 x 24`. -/
def gemmTileC4x8 : Kernel := gemmTileC 4 8
/-- Tiles of `6 x 8`: `Float64` in 256-bit vectors. -/
def gemmTileC6x8 : Kernel := gemmTileC 6 8

attribute [kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")] gemmTileC8x48 gemmTileC4x16 gemmTileC8x24
  gemmTileC4x8

attribute [kernel_extern] gemmTileC6x16 gemmTileC6x8

attribute [kernel_extern] gemmEntryA

end NumLean.KernelLang
