module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.GerN
public meta import NumLean.Kernel.Lib.GerN
public import NumLean.Kernel.Lib.ScatterN
public meta import NumLean.Kernel.Lib.ScatterN
public import NumLean.Kernel.Lib.ScatterOpN
public meta import NumLean.Kernel.Lib.ScatterOpN
public import NumLean.Kernel.Lib.Update
public meta import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.UpdateN
public meta import NumLean.Kernel.Lib.UpdateN

/-!
# The update kernels of the library, compiled on the host

`@[kernel_extern]` on the store kernels that the operations of `NumLean/Kernel/Ops/` launch in place or into an
output. Each gets `X.host32` and `X.host64` (`Host/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `axpyN r` | `Host.Ops.axpy` (`Ops.axpy`) | the members `r = 0, …, 6` |
| `scatterOpK .scal r` | `Host.Ops.scal` (`Ops.scal`) | `scatterOpK.scal`, `r = 0, …, 6` |
| `mulK r` | `Host.Ops.mul` (`Ops.mul`) | `r = 0, …, 6` |
| `scatterK r`, `scatterAddK r` | `Ops.scatterR`, `Ops.scatterAddR` (`scatterOpt`) | `r = 0, …, 6` |
| `gerK r` | `Ops.gerGathered` | `r = 0, …, 6` |
| `scalS` | `Ops.scalAll` | |

**A family indexed by the number `r` of normalised axes of a launch** is a table of the members `0, …, 6`
(`Host.Family`); a launch over more axes runs the semantics, with the message of `Host.semantics`. The number is
the rank of the launch after `Axes.normOf` (axes of extent 1 dropped, chained axes merged), so two contiguous
layouts of any rank launch the member `1`.

`axpyN` and `scalS` have a second build for a CPU with AVX-512 (`wide := "avx512f"`), chosen when the CPU that
runs has it: the package is compiled without `-march=native`, and the loop of a contiguous update is vectorised
wider there.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6) (wide := "avx512f")] axpyN

/-- `scatterOpK .scal r`: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6)] def scatterOpK.scal (r : Nat) : StoreKernel := scatterOpK .scal r

attribute [kernel_extern (members := 6)] mulK scatterK scatterAddK gerK

attribute [kernel_extern (wide := "avx512f")] scalS

end NumLean.KernelLang
