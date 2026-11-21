module

public import NumLean.Meta.CodegenCheck
public meta import NumLean.Meta.CodegenCheck
public import NumLean.Kernel.Host.Lib.Update
public meta import NumLean.Kernel.Host.Lib.Update

/-!
# The code of a launch on the operands themselves

Checks on the Lean IR (`NumLean/Meta/CodegenCheck.lean`) of the launches `X.launch<p>`, `X.launchIn<p>` that
`@[kernel_extern]` writes (`NumLean/Kernel/Host/Attr.lean`), at `Float64`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.CodegenCheck

/-- `y := a * y` on every entry, by the launch of `scalS` in place on its operands. -/
@[noinline] def directScal {n : Nat} (a : Float64) (y : Float64^[n]) : Float64^[n] :=
  scalS.launchIn64 a 0 1 y n

/-- `y := a x + y` through two layouts of one axis, by the launch of `axpyN 1` in place on its operands. -/
@[noinline] def directAxpy {n m : Nat} (a : Float64) (ox sx oy sy : Int) (x : @& Float64^[n]) (y : Float64^[m])
    (e : Nat) : Float64^[m] :=
  axpyN.m1.launchIn64 a ox sx oy sy y x e

end NumLean.Tests.KernelLang.Host
