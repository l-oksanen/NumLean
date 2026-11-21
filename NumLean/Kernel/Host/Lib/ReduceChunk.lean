module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.ReduceChunk
public meta import NumLean.Kernel.Lib.ReduceChunk

/-!
# The reductions for the host, compiled

`@[kernel_extern]` on the kernels of `Lib/ReduceChunk.lean` that the operations of `Ops/ReduceChunk.lean` launch.
Each gets `X.host32` and `X.host64` (`Host/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `sumChunkN4 r` | `Ops.sumC` | the members `r = 0, …, 6` |
| `dotChunkN4 r` | `Ops.dotC` | `r = 0, …, 6` |
| `gemvChunkN4 r` | `Ops.gemvRowsC` (`gemvC`, `gemvNewC`) | `r = 0, …, 6` |

A family is a table of the members `0, …, 6` of the number `r` of axes of the layout; a launch over more axes
runs the semantics.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6)] sumChunkN4 dotChunkN4 gemvChunkN4

end NumLean.KernelLang
