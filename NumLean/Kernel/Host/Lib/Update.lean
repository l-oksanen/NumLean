/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr
public import NumLean.Kernel.Lib.Update
public meta import NumLean.Kernel.Lib.Update
public import NumLean.Kernel.Lib.Update.Layout
public meta import NumLean.Kernel.Lib.Update.Layout

/-!
# The update kernels of the library, compiled on the host

`@[kernel_extern]` on the store kernels that the operations of `NumLean/Kernel/Ops/` launch in place. Each gets
`X.host32` and `X.host64` (`Host/Extern/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `updN op r` | `Host.Ops.update` (`Ops.axpy`, `Ops.mul`, `Ops.copySlice`) | `updN.axpy`, `updN.mul`, `updN.set`, each the members `r = 0, …, 6` |
| `updN op r true` (row-major operand) | `Host.Ops.scatterOp` (`Ops.scatterSet`, `Ops.scatterXpby`) | `updN.setRow`, `updN.xpbyRow`, the members `r = 0, …, 6` |
| `scalN r` | `Host.Ops.scal` (`Ops.scal`) | `r = 0, …, 6` |
| `gerN r` | `Ops.gerGathered` | `r = 0, …, 6` |
| `scalS` | `Ops.scalAll` | |

**A family indexed by the number `r` of normalised axes of a launch** is a table of the members `0, …, 6`
(`Host.Family`); a launch over more axes runs the semantics through `Host.semantics` (a stop of the program unless `NUMLEAN_ALLOW_SEMANTICS=1`). The number is
the rank of the launch after `Axes.normOf` (axes of extent 1 dropped, chained axes merged), so two contiguous
layouts of any rank launch the member `1`. The one kernel `updN op` is compiled once per update `op`: the C of a
member is the loop of that update, with nothing to choose at run time.

`updN.axpy` and `scalS` have a second build for a CPU with AVX-512 (`wide := "avx512f"`), chosen when the CPU that
runs has it: the package is compiled without `-march=native`, and the loop of a contiguous update is vectorised
wider there.

Every kernel here is `parallel := true`: its groups (one per entry) are independent (`Update.Lemmas.updN_independent`,
`scalN_independent`, `gerN_independent`, `scalS_independent`), and a launch through a layout runs them on the team
of `Host.LibCodes.team` (the launches on the operands, `X.launchIn<p>`, run them on the calling thread).

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- `updN .axpy r`: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] def updN.axpy (r : Nat) : StoreKernel := updN .axpy r

/-- `updN .mul r`: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (parallel := true)] def updN.mul (r : Nat) : StoreKernel := updN .mul r

/-- `updN .set r`: the family that `@[kernel_extern]` compiles (`copySlice`). -/
@[kernel_extern (members := 6) (parallel := true)] def updN.set (r : Nat) : StoreKernel := updN .set r

/-- `updN .set r true`: the family that `@[kernel_extern]` compiles (the scatter of a product, row-major). -/
@[kernel_extern (members := 6) (parallel := true)] def updN.setRow (r : Nat) : StoreKernel := updN .set r true

/-- `updN .xpby r true`: the family that `@[kernel_extern]` compiles (the scatter-add of a product, row-major). -/
@[kernel_extern (members := 6) (parallel := true)] def updN.xpbyRow (r : Nat) : StoreKernel := updN .xpby r true

attribute [kernel_extern (members := 6) (parallel := true)] scalN gerN

attribute [kernel_extern (wide := "avx512f") (parallel := true)] scalS

end NumLean.KernelLang
