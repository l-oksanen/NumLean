module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.ScatterRed
public meta import NumLean.Kernel.Lib.ScatterRed

/-!
# The ordered scatter-add, compiled on the host

`@[kernel_extern]` on the family `scatterRedN` (`Lib/ScatterRed.lean`), which `Ops.scatterAddRed`
(`Ops/ScatterAdd.lean`) launches in place: `scatterRedN.host32` and `scatterRedN.host64` (`Host/Extern/Attr.lean`),
tables of the members `p = 0, …, 6` (`p` is the number of axes along which the destination moves, after the
normalisation of the axes).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6) (parallel := true)] scatterRedN

end NumLean.KernelLang
