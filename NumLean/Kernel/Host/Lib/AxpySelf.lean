module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.AxpySelfN
public meta import NumLean.Kernel.Lib.AxpySelfN

/-!
# The update of a buffer from itself, compiled on the host

`@[kernel_extern]` on the family `axpySelfN` (`Lib/AxpySelfN.lean`), which `Ops.axpySelfD` launches in place:
`axpySelfN.host32` and `axpySelfN.host64` (`Host/Attr.lean`), tables of the members `r = 0, …, 6` (`r` is the
number of normalised axes of the launch; two contiguous layouts of any rank launch the member `1`).

As `axpyN`, the family has a second build for a CPU with AVX-512 (`wide := "avx512f"`), chosen when the CPU that
runs has it: the loop of a contiguous update is vectorised wider there.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6) (wide := "avx512f")] axpySelfN

end NumLean.KernelLang
