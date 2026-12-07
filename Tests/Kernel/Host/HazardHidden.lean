/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Run-time code behind a definition whose body this module does not expose

A helper of `Tests/Kernel/Host/Forged.lean`. `hiddenOne` is `0` for the logic and `1` for compiled code (an
`implemented_by` of its own); `hidden` is `hiddenOne` behind a public definition that is not `@[expose]`d, so a
`module` that imports this one sees `hidden` as an axiom and its body not at all. `@[kernel_extern]` must refuse a
kernel that reaches it (`Host.Attr.runtimeHazards`): the interpreter computes `1` from the compiled code, while a
file that sees the body (any file that is not a `module`) proves `hidden = 0` by `rfl`.
-/

public section

namespace NumLean.Tests.KernelLang.Host.HazardHidden

/-- The run-time body of `hiddenOne`. -/
def hiddenOneImpl : Int := 1

/-- `0` for the logic, `1` for compiled code. -/
@[implemented_by hiddenOneImpl]
def hiddenOne : Int := 0

/-- `hiddenOne`, behind a body that this module does not expose. -/
def hidden : Int := hiddenOne

end NumLean.Tests.KernelLang.Host.HazardHidden
