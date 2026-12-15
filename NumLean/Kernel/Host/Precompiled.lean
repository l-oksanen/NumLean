/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Jit.Register
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.Gemm.TileSizes
public import NumLean.Kernel.Lib.GerRows
public import NumLean.Kernel.Lib.Reduce.Chunk
public import NumLean.Kernel.Lib.Reduce.Col
public import NumLean.Kernel.Lib.ScatterRed
public import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.Update.Layout
public meta import NumLean.Kernel.Host.Jit.Precompile
public meta import NumLean.Kernel.Lib.Gather
public meta import NumLean.Kernel.Lib.Gemm.TileSizes
public meta import NumLean.Kernel.Lib.GerRows
public meta import NumLean.Kernel.Lib.Reduce.Chunk
public meta import NumLean.Kernel.Lib.Reduce.Col
public meta import NumLean.Kernel.Lib.ScatterRed
public meta import NumLean.Kernel.Lib.Update
public meta import NumLean.Kernel.Lib.Update.Layout

/-!
# The kernels of the tensor algebra, compiled with the library

The operations of `Kernel/Ops/` launch through `KernelOps`, on the host the JIT. The kernels that the tensor algebra of the host
launches are compiled here, when the library is built, at `Float32` and `Float64` (`@[jit_precompile]`,
`Host/Jit/Precompile.lean`): a program needs no C compiler for them, and their first launch compiles nothing. The text is the one
the JIT would compile, so nothing but the time of the first launch depends on this list: a kernel that is missing here (a layout of
more than six normalised axes) is compiled at run time.

Every kernel is built for the default target and for `avx2,fma`; those whose loops gain from vectors of 512 bits also for
`avx512f` (`docs/performance/host.md`). The families are listed for the ranks `0` to `6`, the number of axes after the
normalisation.

There are no definitions and no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-! ### The updates (`Ops/Update.lean`) -/

attribute [jit_precompile Float32, Float64 (op := .axpy) (r := 0, 1, 2, 3, 4, 5, 6) (rowMajor := false)
  (target "avx512f", "avx2,fma", "default")] updN
attribute [jit_precompile Float32, Float64 (op := .set, .mul) (r := 0, 1, 2, 3, 4, 5, 6) (rowMajor := false)] updN
attribute [jit_precompile Float32, Float64 (op := .set, .xpby) (r := 0, 1, 2, 3, 4, 5, 6) (rowMajor := true)] updN

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6)] scalN

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6) (target "avx512f", "avx2,fma", "default")] axpySelfN

attribute [jit_precompile Float32, Float64 (target "avx512f", "avx2,fma", "default")] scalS

/-! ### The ordered scatter-add (`Ops/ScatterAdd.lean`) -/

attribute [jit_precompile Float32, Float64 (p := 0, 1, 2, 3, 4, 5, 6)] scatterRedN

/-! ### The reductions (`Ops/Reduce.lean`) -/

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6) (target "avx512f", "avx2,fma", "default")] sumChunkN4
attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6) (target "avx512f", "avx2,fma", "default")] dotChunkN4

/-! ### The matrix-vector product and the rank-one update (`Ops/Gemv.lean`, `Ops/Ger.lean`) -/

attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6)] gatherN.built

attribute [jit_precompile Float32, Float64 (target "avx512f", "avx2,fma", "default")] gemvMatChunk4 gemvMatSet4
attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6) (target "avx512f", "avx2,fma", "default")] gemvChunkN4
attribute [jit_precompile Float32, Float64] gemvCol32

attribute [jit_precompile Float32, Float64 (target "avx512f", "avx2,fma", "default")] gerRowsK gerColsK
attribute [jit_precompile Float32, Float64 (r := 0, 1, 2, 3, 4, 5, 6)] gerN.built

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
