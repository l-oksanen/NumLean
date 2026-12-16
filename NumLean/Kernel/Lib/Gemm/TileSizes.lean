/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.Packed

/-!
# The tiles of the host: the closed instances of `gemmTileC`, `gemmTileCP` and `gemmPackB`

The constant kernels that the matrix product of the host launches (`Ops/GemmTiles.lean`), compiled with the library
(`Host/Precompiled.lean`), and **`GemmTile`**: one size of tile with its three kernels.

A tile is as many sums as a CPU keeps in registers: `8 x 48` scalars of `Float32` are 24 vectors of 512 bits, of the 32
registers; `6 x 16` are 12 vectors of 256 bits, of the 16.

| tile | scalar | vectors |
|---|---|---|
| `GemmTile.t8x48`, `t4x16` | `Float32` | 512 bits; the second for the matrices without room for the first |
| `GemmTile.t6x16` | `Float32` | 256 bits |
| `GemmTile.t8x24`, `t4x8` | `Float64` | 512 bits; the second for the matrices without room for the first |
| `GemmTile.t6x8` | `Float64` | 256 bits |

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The tiles -/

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

/-! ### The tiles on packed panels of `B`, and the panels -/

/-- `gemmTileC8x48` on packed panels. -/
def gemmTileCP8x48 : Kernel := gemmTileCP 8 48
/-- `gemmTileC4x16` on packed panels. -/
def gemmTileCP4x16 : Kernel := gemmTileCP 4 16
/-- `gemmTileC6x16` on packed panels. -/
def gemmTileCP6x16 : Kernel := gemmTileCP 6 16
/-- `gemmTileC8x24` on packed panels. -/
def gemmTileCP8x24 : Kernel := gemmTileCP 8 24
/-- `gemmTileC4x8` on packed panels. -/
def gemmTileCP4x8 : Kernel := gemmTileCP 4 8
/-- `gemmTileC6x8` on packed panels. -/
def gemmTileCP6x8 : Kernel := gemmTileCP 6 8

/-- The panels of `48` columns (`gemmTileCP8x48`). -/
def gemmPackB48 : Kernel := gemmPackB 48
/-- The panels of `24` columns (`gemmTileCP8x24`). -/
def gemmPackB24 : Kernel := gemmPackB 24
/-- The panels of `16` columns (`gemmTileCP4x16`, `gemmTileCP6x16`). -/
def gemmPackB16 : Kernel := gemmPackB 16
/-- The panels of `8` columns (`gemmTileCP4x8`, `gemmTileCP6x8`). -/
def gemmPackB8 : Kernel := gemmPackB 8

/-- **One size of tile with its kernels**: `gemmTileC tm tn`, the same tiles on packed panels of `B` (`gemmTileCP tm tn`), and
the kernel of the panels (`gemmPackB tn`), each as the constant that a launch finds the code of. -/
structure GemmTile where
  /-- The rows of a tile. -/
  tm : Nat
  /-- The columns of a tile. -/
  tn : Nat
  /-- A tile has a row. -/
  tm_pos : 0 < tm
  /-- A tile has a column. -/
  tn_pos : 0 < tn
  /-- The kernel of the tiles. -/
  code : Kernel
  /-- It is `gemmTileC`. -/
  code_eq : code = gemmTileC tm tn
  /-- The kernel of the tiles on packed panels of `B`. -/
  pcode : Kernel
  /-- It is `gemmTileCP`. -/
  pcode_eq : pcode = gemmTileCP tm tn
  /-- The kernel of the panels. -/
  pack : Kernel
  /-- It is `gemmPackB`. -/
  pack_eq : pack = gemmPackB tn

namespace GemmTile

/-- The tiles of `8 x 48`. -/
def t8x48 : GemmTile := ⟨8, 48, by decide, by decide, gemmTileC8x48, rfl, gemmTileCP8x48, rfl, gemmPackB48, rfl⟩
/-- The tiles of `4 x 16`. -/
def t4x16 : GemmTile := ⟨4, 16, by decide, by decide, gemmTileC4x16, rfl, gemmTileCP4x16, rfl, gemmPackB16, rfl⟩
/-- The tiles of `6 x 16`. -/
def t6x16 : GemmTile := ⟨6, 16, by decide, by decide, gemmTileC6x16, rfl, gemmTileCP6x16, rfl, gemmPackB16, rfl⟩
/-- The tiles of `8 x 24`. -/
def t8x24 : GemmTile := ⟨8, 24, by decide, by decide, gemmTileC8x24, rfl, gemmTileCP8x24, rfl, gemmPackB24, rfl⟩
/-- The tiles of `4 x 8`. -/
def t4x8 : GemmTile := ⟨4, 8, by decide, by decide, gemmTileC4x8, rfl, gemmTileCP4x8, rfl, gemmPackB8, rfl⟩
/-- The tiles of `6 x 8`. -/
def t6x8 : GemmTile := ⟨6, 8, by decide, by decide, gemmTileC6x8, rfl, gemmTileCP6x8, rfl, gemmPackB8, rfl⟩

end GemmTile

end NumLean.KernelLang
