/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Register
public import NumLean.Kernel.Lib.Gemm.TileSizes
public meta import NumLean.Kernel.Host.Jit.Precompile
public meta import NumLean.Kernel.Lib.Gemm.TileSizes

/-!
# The kernels of the matrix product, compiled with the library

The tiles, the panels and the kernels by entries of the matrix product of a real scalar. `Kernel/Host/Precompiled.lean` says what this list is for and which targets a kernel gets. There are no definitions and no
theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The matrix product (`Ops/GemmTiles.lean`)

The tiles for 512-bit vectors are launched only where the CPU has them; those for 256-bit vectors where it has not, at the
targets such a CPU runs. -/

attribute [jit_precompile Float32 (target "avx512f")] gemmTileC8x48 gemmTileC4x16 gemmTileCP8x48 gemmTileCP4x16
attribute [jit_precompile Float64 (target "avx512f")] gemmTileC8x24 gemmTileC4x8 gemmTileCP8x24 gemmTileCP4x8
attribute [jit_precompile Float32] gemmTileC6x16 gemmTileCP6x16
attribute [jit_precompile Float64] gemmTileC6x8 gemmTileCP6x8
attribute [jit_precompile Float32 (target "avx512f", "avx2,fma", "default")] gemmPackB48 gemmPackB16
attribute [jit_precompile Float64 (target "avx512f", "avx2,fma", "default")] gemmPackB24 gemmPackB8
attribute [jit_precompile Float32, Float64 (target "avx512f", "avx2,fma", "default")] gemmEntryA.built gemmBatch.built

end NumLean.KernelLang
