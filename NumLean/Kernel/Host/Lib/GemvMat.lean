module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.GemvMat
public meta import NumLean.Kernel.Lib.GemvMat

/-!
# The rows of a matrix through any layout, compiled

`@[kernel_extern]` on the kernel of `Lib/GemvMat.lean` that `Ops.gemvRowsMat` launches, under its two names:

| constant | compiled | launched for |
|---|---|---|
| `gemvMatChunk4` | with a second build for AVX-512 (`wide := "avx512f"`) | `ac = 1` and `xs = 1` (consecutive memory) |
| `gemvMatChunk4N` | without it | the other strides |

Each gets `X.host32` and `X.host64` (`Host/Attr.lean`). The two constants are the same kernel
(`gemvMatChunk 4`), so the two compiled codes compute the same.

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

attribute [kernel_extern (wide := "avx512f")] gemvMatChunk4

attribute [kernel_extern] gemvMatChunk4N

end NumLean.KernelLang
