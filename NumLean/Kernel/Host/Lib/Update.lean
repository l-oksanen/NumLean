module

public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr
public import NumLean.Kernel.Lib.GerN
public meta import NumLean.Kernel.Lib.GerN
public import NumLean.Kernel.Lib.ScatterN
public meta import NumLean.Kernel.Lib.ScatterN
public import NumLean.Kernel.Lib.ScatterOpN
public meta import NumLean.Kernel.Lib.ScatterOpN
public import NumLean.Kernel.Lib.Slice
public meta import NumLean.Kernel.Lib.Slice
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
| `axpyN r` | `Ops.axpyR` | the members `r = 0, …, 6` |
| `scatterOpK op r` | `Ops.scatterOp` (`scalR`, `axpySelfR`) | `scatterOpK.axpy`, `scatterOpK.mul`, `scatterOpK.scal`, each `r = 0, …, 6`; `scatterOpK.host32 op`, `scatterOpK.host64 op` choose the family of `op` |
| `mulK r` | `Ops.mulR` | `r = 0, …, 6` |
| `scatterK r`, `scatterAddK r` | `Ops.scatterR`, `Ops.scatterAddR` (`gemmR`, `gemvR`) | `r = 0, …, 6` |
| `gerK r` | `Ops.gerR` | `r = 0, …, 6` |
| `scalS` | `Ops.scalAll` | |
| `placeS` | `placeT` (`Ops.gemmNewLoop`) | |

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

/-- `scatterOpK .axpy r`: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6)] def scatterOpK.axpy (r : Nat) : StoreKernel := scatterOpK .axpy r

/-- `scatterOpK .mul r`: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6)] def scatterOpK.mul (r : Nat) : StoreKernel := scatterOpK .mul r

/-- `scatterOpK .scal r`: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6)] def scatterOpK.scal (r : Nat) : StoreKernel := scatterOpK .scal r

/-- The family `scatterOpK op` with its compiled members at `Float32`. -/
def scatterOpK.host32 (op : Update.Op) : Host.Family (fun r => (scatterOpK op r).toKernel) Float32 :=
  match op with
  | .axpy => scatterOpK.axpy.host32
  | .mul => scatterOpK.mul.host32
  | .scal => scatterOpK.scal.host32

/-- The family `scatterOpK op` with its compiled members at `Float64`. -/
def scatterOpK.host64 (op : Update.Op) : Host.Family (fun r => (scatterOpK op r).toKernel) Float64 :=
  match op with
  | .axpy => scatterOpK.axpy.host64
  | .mul => scatterOpK.mul.host64
  | .scal => scatterOpK.scal.host64

attribute [kernel_extern (members := 6)] mulK scatterK scatterAddK gerK

attribute [kernel_extern (wide := "avx512f")] scalS

attribute [kernel_extern] placeS

end NumLean.KernelLang
