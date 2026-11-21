module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.ReduceN
public meta import NumLean.Kernel.Lib.ReduceN
public import NumLean.Kernel.Lib.ReduceRun
public meta import NumLean.Kernel.Lib.ReduceRun

/-!
# The reduction kernels of the library, compiled on the host

`@[kernel_extern]` on the work-group programs that the reductions of `NumLean/Kernel/Ops/` launch. Each gets
`X.host32` and `X.host64` (`Host/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `sumLanes8`, `dotLanes8` | `sumPartials`, `dotPartials` (the second launch of `Ops.sumR`, `Ops.dotR`) | |
| `sumLanesN8 r` | `Ops.sumPartialsR` (`sumR`) | the members `r = 0, …, 6` |
| `dotLanesN8 r` | `Ops.dotPartialsR` (`dotR`) | `r = 0, …, 6` |
| `gemvLanesN8 r` | `Ops.gemvRows` (`gemvR`, `gemvNewR`) | `r = 0, …, 6` |

A family is a table of the members `0, …, 6` of the number `r` of axes of the layout; a launch over more axes
runs the semantics (`Host/Lib/Update.lean`).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern] sumLanes8 dotLanes8

attribute [kernel_extern (members := 6)] sumLanesN8 dotLanesN8 gemvLanesN8

end NumLean.KernelLang
