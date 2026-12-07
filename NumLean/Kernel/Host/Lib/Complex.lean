/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib
public meta import NumLean.Kernel.Complex.Lib
public import NumLean.Kernel.Complex.Lib.Dense
public meta import NumLean.Kernel.Complex.Lib.Dense
public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr

/-!
# The complex kernels of the library, compiled on the host

`@[kernel_extern]` on every kernel that an operation of `NumLean/Kernel/Complex/Ops.lean` and
`Complex/Ops/Products.lean` launches: kernels on buffers of `real[2]`, compiled at `Float32` (for `Complex32`)
and at `Float64` (for `Complex64`). Each gets `X.host32` and `X.host64` (`Host/Extern/Attr.lean`).

| kernel | launched by | compiled |
|---|---|---|
| `cupdN op r` | `Ops.cupdFlat` (`caxpy`, `cmul`, `cscal`, and the last launch of every product) | `cupdN.axpy`, `cupdN.mul`, `cupdN.scal`, `cupdN.set`, `cupdN.add`, `cupdN.xpby`, each the members `r = 0, …, 6`; `cupdN.host32 op`, `cupdN.host64 op` choose the family of `op` |
| `cgatherN r` | `Cx.gather` (the operands of the products and of the reductions) | `r = 0, …, 6` |
| `couterK` | `Cx.outer` (`cger`) | |
| `cgemvK conjA` | `Ops.cgemvNewPairs` | `cgemvK.kN`, `cgemvK.kC`; `cgemvK.host32 conjA`, `cgemvK.host64 conjA` choose |
| `cgemmK conjA conjB` | `Ops.cgemmNewPairs` | `cgemmK.kNN`, `cgemmK.kCN`, `cgemmK.kNC`, `cgemmK.kCC`; `cgemmK.host32 conjA conjB`, `cgemmK.host64 conjA conjB` choose |
| `cdotK`, `csumK` | `Ops.cdot`, `Ops.csum` | |

**Nothing had to change in the kernels**: the integer analysis (`Kernel.bound`), the code generator
(`Kernel.codegenIssues`) and the analysis of the loads and stores (`Kernel.boundsWhen`) accept each of them as it
is written in `Complex/`. A `real[2]` parameter is two scalar arguments of the C, a buffer of `real[2]` is the
buffer of its `2 n` reals, a vector load of two scalars (`Expr.loadv`, the old element of an update in place) and
the store of a `real[2]` are two loads and two stores.

A family is a table of the members `0, …, 6` of the number `r` of normalised axes of a launch; a launch over more
axes runs the semantics through `Host.semantics` (a stop of the program unless `NUMLEAN_ALLOW_SEMANTICS=1`) (`Host/Lib/Update.lean`).

`cupdN`, `cgatherN` and `couterK` have a second build for a CPU with AVX-512 (`wide := "avx512f"`): loops over
contiguous entries, which the C compiler vectorises wider.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- `cupdN .axpy r` as a kernel: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] def cupdN.axpy (r : Nat) : Kernel := (cupdN .axpy r).toKernel

/-- `cupdN .mul r` as a kernel: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] def cupdN.mul (r : Nat) : Kernel := (cupdN .mul r).toKernel

/-- `cupdN .scal r` as a kernel: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] def cupdN.scal (r : Nat) : Kernel := (cupdN .scal r).toKernel

/-- `cupdN .set r` as a kernel: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] def cupdN.set (r : Nat) : Kernel := (cupdN .set r).toKernel

/-- `cupdN .add r` as a kernel: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] def cupdN.add (r : Nat) : Kernel := (cupdN .add r).toKernel

/-- `cupdN .xpby r` as a kernel: the family that `@[kernel_extern]` compiles. -/
@[kernel_extern (members := 6) (wide := "avx512f") (parallel := true)] def cupdN.xpby (r : Nat) : Kernel := (cupdN .xpby r).toKernel

/-- The family `cupdN op` with its compiled members at `Float32`. -/
def cupdN.host32 (op : Cx.Op) : Host.Family (fun r => (cupdN op r).toKernel) Float32 :=
  match op with
  | .axpy => cupdN.axpy.host32
  | .mul => cupdN.mul.host32
  | .scal => cupdN.scal.host32
  | .set => cupdN.set.host32
  | .add => cupdN.add.host32
  | .xpby => cupdN.xpby.host32

/-- The family `cupdN op` with its compiled members at `Float64`. -/
def cupdN.host64 (op : Cx.Op) : Host.Family (fun r => (cupdN op r).toKernel) Float64 :=
  match op with
  | .axpy => cupdN.axpy.host64
  | .mul => cupdN.mul.host64
  | .scal => cupdN.scal.host64
  | .set => cupdN.set.host64
  | .add => cupdN.add.host64
  | .xpby => cupdN.xpby.host64

attribute [kernel_extern (members := 6) (wide := "avx512f")] cgatherN

attribute [kernel_extern (wide := "avx512f")] couterK

attribute [kernel_extern] cdotK csumK

/-- `cgemvK false`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cgemvK.kN : ElemKernel (.vec 2) := cgemvK false

/-- `cgemvK true`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cgemvK.kC : ElemKernel (.vec 2) := cgemvK true

/-- The compiled code of `cgemvK conjA` at `Float32`. -/
def cgemvK.host32 (conjA : Bool) : Host.Code (cgemvK conjA).toKernel Float32 :=
  match conjA with
  | false => cgemvK.kN.host32
  | true => cgemvK.kC.host32

/-- The compiled code of `cgemvK conjA` at `Float64`. -/
def cgemvK.host64 (conjA : Bool) : Host.Code (cgemvK conjA).toKernel Float64 :=
  match conjA with
  | false => cgemvK.kN.host64
  | true => cgemvK.kC.host64

/-- `cgemmK false false`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cgemmK.kNN : ElemKernel (.vec 2) := cgemmK false false

/-- `cgemmK true false`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cgemmK.kCN : ElemKernel (.vec 2) := cgemmK true false

/-- `cgemmK false true`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cgemmK.kNC : ElemKernel (.vec 2) := cgemmK false true

/-- `cgemmK true true`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cgemmK.kCC : ElemKernel (.vec 2) := cgemmK true true

/-- The compiled code of `cgemmK conjA conjB` at `Float32`. -/
def cgemmK.host32 (conjA conjB : Bool) : Host.Code (cgemmK conjA conjB).toKernel Float32 :=
  match conjA, conjB with
  | false, false => cgemmK.kNN.host32
  | true, false => cgemmK.kCN.host32
  | false, true => cgemmK.kNC.host32
  | true, true => cgemmK.kCC.host32

/-- The compiled code of `cgemmK conjA conjB` at `Float64`. -/
def cgemmK.host64 (conjA conjB : Bool) : Host.Code (cgemmK conjA conjB).toKernel Float64 :=
  match conjA, conjB with
  | false, false => cgemmK.kNN.host64
  | true, false => cgemmK.kCN.host64
  | false, true => cgemmK.kNC.host64
  | true, true => cgemmK.kCC.host64

end NumLean.KernelLang
