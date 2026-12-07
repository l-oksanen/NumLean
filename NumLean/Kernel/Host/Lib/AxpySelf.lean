/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.Update.Layout
public meta import NumLean.Kernel.Lib.Update.Layout

/-!
# The update of a buffer from itself, compiled on the host

`@[kernel_extern]` on the family `axpySelfN` (`Lib/Update/Layout.lean`), which `Ops.axpySelf` launches in place:
`axpySelfN.host32` and `axpySelfN.host64` (`Host/Extern/Attr.lean`), tables of the members `r = 0, …, 6` (`r` is the
number of normalised axes of the launch; two contiguous layouts of any rank launch the member `1`).

As `updN.axpy`, the family has a second build for a CPU with AVX-512 (`wide := "avx512f"`), chosen when the CPU that
runs has it: the loop of a contiguous update is vectorised wider there.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

attribute [kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] axpySelfN

end NumLean.KernelLang
