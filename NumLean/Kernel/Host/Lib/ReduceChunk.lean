/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.Reduce.Chunk
public meta import NumLean.Kernel.Lib.Reduce.Chunk

/-!
# The reductions for the host, compiled

`@[kernel_extern]` on the kernels of `Lib/Reduce/Chunk.lean` that the operations of `Ops/Reduce.lean` launch.
Each gets `X.host32` and `X.host64` (`Host/Extern/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `sumChunkN4 r` | `Ops.sumByChunks` | the members `r = 0, …, 6` |
| `dotChunkN4 r` | `Ops.dotByChunks` | `r = 0, …, 6` |
| `gemvChunkN4 r` | `Ops.gemvRowsByChunks` (`gemvByChunks`, `gemvNewByChunks`) | `r = 0, …, 6` |

A family is a table of the members `0, …, 6` of the number `r` of axes of the layout; a launch over more axes
runs the semantics.

Every member has a second build for AVX-512 (`wide := "avx512f"`), which a CPU with it runs: a block of `16`
entries of `Float32` is one register. The wider build is faster for operands larger than the cache of a core; the
sizes that fit it are as fast with either.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6) (wide := "avx512f")] sumChunkN4 dotChunkN4

-- the rows of a matrix-vector product are independent groups: on several threads (`Host.MatCodes.team`)
attribute [kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] gemvChunkN4

end NumLean.KernelLang
