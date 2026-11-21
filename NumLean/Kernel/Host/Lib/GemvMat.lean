module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.GemvMat
public meta import NumLean.Kernel.Lib.GemvMat

/-!
# The rows of a matrix through any layout, compiled

`@[kernel_extern]` on `gemvMatChunk4` (`Lib/GemvMat.lean`), the kernel that `Ops.gemvRowsM` launches: it gets
`gemvMatChunk4.host32` and `gemvMatChunk4.host64` (`Host/Attr.lean`), with a second build for AVX-512
(`wide := "avx512f"`), as the reductions of `Host/Lib/ReduceChunk.lean` have.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (wide := "avx512f")] gemvMatChunk4

end NumLean.KernelLang
