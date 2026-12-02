module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.Reduce.Chunk
public meta import NumLean.Kernel.Lib.Reduce.Chunk

/-!
# The rows of a matrix through any layout, compiled

`@[kernel_extern]` on the kernels of `Lib/Reduce/Chunk.lean` that the operations of
`Ops/Gemv.lean` launch, each under its two names:

| constant | launched by | compiled | launched for |
|---|---|---|---|
| `gemvMatChunk4` | `Ops.gemvRowsMat` | with a second build for AVX-512 (`wide := "avx512f"`) | `ac = 1` and `xs = 1` (consecutive memory) |
| `gemvMatChunk4Narrow` | `Ops.gemvRowsMat` | without it | the other strides |
| `gemvMatSet4` | `Ops.gemvNewMat`, `Ops.gemvSetMat` | with a second build for AVX-512 | `ac = 1` and `xs = 1` |
| `gemvMatSet4Narrow` | `Ops.gemvNewMat`, `Ops.gemvSetMat` | without it | the other strides |

Each gets `X.host32` and `X.host64` (`Host/Extern/Attr.lean`), `parallel := true`: a launch may run its groups (the rows)
on several threads (`Host.MatCodes.team`), the rows being independent (`Reduce.Lemmas.gemvMatChunk_independent`,
`gemvMatSet_independent`). The two constants of a pair are the same kernel
(`gemvMatChunk 4`, `gemvMatSet 4`), so the two compiled codes compute the same; the second ones (`…Narrow`, for
the build without the wide vectors) are declared here, the first ones are the kernels that the operations of
`Ops/Gemv.lean` launch (`Lib/Reduce/Chunk.lean`).

**Why two.** In the loop for consecutive memory a block of `16` entries is one or two vector loads, and the
build for AVX-512 runs it with 512-bit registers. In the general loop the `16` entries of a block are apart, and
from the build for AVX-512 the C compiler loads them with gather instructions (and, without AVX-512DQ, computes
their 64-bit positions with emulated vector multiplications); the build without it loads them one by one with
positions it adds up, which is faster: measured on a CPU with AVX-512 (`Float64`, the transpose of a
`288 x 288` matrix), 43 us with the gathers and 34 us without; a strided sub-matrix of `1000 x 1000`, 617 us
and 311 us.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- `gemvMatChunk4` again, as a second constant: the same kernel, compiled without the build for wide vectors. -/
def gemvMatChunk4Narrow : Kernel := gemvMatChunk 4

/-- `gemvMatSet4` again, as a second constant: the same kernel, compiled without the build for wide vectors. -/
def gemvMatSet4Narrow : Kernel := gemvMatSet 4

attribute [kernel_extern (wide := "avx512f") (parallel := true)] gemvMatChunk4

attribute [kernel_extern (parallel := true)] gemvMatChunk4Narrow

attribute [kernel_extern (wide := "avx512f") (parallel := true)] gemvMatSet4

attribute [kernel_extern (parallel := true)] gemvMatSet4Narrow

end NumLean.KernelLang
