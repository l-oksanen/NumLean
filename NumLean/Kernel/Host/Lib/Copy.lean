module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.Copy
public meta import NumLean.Kernel.Lib.Copy

/-!
# Copies through layouts, compiled on the host

`@[kernel_extern]` on the family `copyN` (`Lib/Copy.lean`), which `Ops.copySliceR` launches in place:
`copyN.host32` and `copyN.host64` (`Host/Attr.lean`), tables of the members `r = 0, …, 6` (`r` is the number of
normalised axes of the launch).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6)] copyN

end NumLean.KernelLang
