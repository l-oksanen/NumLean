module

public import NumLean.Kernel.Complex.Lib.Strip
public meta import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Host.Attr
public meta import NumLean.Kernel.Host.Attr

/-!
# The kernels of the complex matrix product by strips, compiled on the host

`@[kernel_extern]` on closed instances of `cgemmStrip conjA conjB tn` and `cuntile tn`
(`Complex/Lib/Strip.lean`), for strips of `16` and of `32` entries of a row. Each gets `X.host32` and `X.host64`
(`Host/Attr.lean`), and a second build for a CPU with AVX-512.

| kernel | is | for |
|---|---|---|
| `cgemmStrip.s16nn`, `s16cn`, `s16nc`, `s16cc` | `cgemmStrip conjA conjB 16` | `Complex64` (16 pairs of `Float64` are four vectors of 512 bits), and `Complex32` for a product with fewer than 32 columns |
| `cgemmStrip.s32nn`, `s32cn`, `s32nc`, `s32cc` | `cgemmStrip conjA conjB 32` | `Complex32` (32 pairs of `Float32` are four vectors of 512 bits) |
| `cuntile.u16`, `cuntile.u32` | `cuntile 16`, `cuntile 32` | the product read from the strips |

`cgemmStrip.host32 conjA conjB` and `cgemmStrip.host64 conjA conjB` (for `16`), `cgemmStrip.wide32 conjA conjB`
(for `32`) choose the kernel of the two flags.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

/-- `cgemmStrip false false 16`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s16nn : ElemKernel (.mat 16 2) := cgemmStrip false false 16

/-- `cgemmStrip true false 16`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s16cn : ElemKernel (.mat 16 2) := cgemmStrip true false 16

/-- `cgemmStrip false true 16`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s16nc : ElemKernel (.mat 16 2) := cgemmStrip false true 16

/-- `cgemmStrip true true 16`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s16cc : ElemKernel (.mat 16 2) := cgemmStrip true true 16

/-- `cgemmStrip false false 32`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s32nn : ElemKernel (.mat 32 2) := cgemmStrip false false 32

/-- `cgemmStrip true false 32`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s32cn : ElemKernel (.mat 32 2) := cgemmStrip true false 32

/-- `cgemmStrip false true 32`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s32nc : ElemKernel (.mat 32 2) := cgemmStrip false true 32

/-- `cgemmStrip true true 32`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern (wide := "avx512f,avx512vl,avx512dq,avx512bw")]
def cgemmStrip.s32cc : ElemKernel (.mat 32 2) := cgemmStrip true true 32

/-- `cuntile 16`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cuntile.u16 : ElemKernel (.vec 2) := cuntile 16

/-- `cuntile 32`: the kernel that `@[kernel_extern]` compiles. -/
@[kernel_extern] def cuntile.u32 : ElemKernel (.vec 2) := cuntile 32

/-- The compiled code of `cgemmStrip conjA conjB 16` at `Float32`. -/
def cgemmStrip.host32 (conjA conjB : Bool) : Host.Code (cgemmStrip conjA conjB 16).toKernel Float32 :=
  match conjA, conjB with
  | false, false => cgemmStrip.s16nn.host32
  | true, false => cgemmStrip.s16cn.host32
  | false, true => cgemmStrip.s16nc.host32
  | true, true => cgemmStrip.s16cc.host32

/-- The compiled code of `cgemmStrip conjA conjB 16` at `Float64`. -/
def cgemmStrip.host64 (conjA conjB : Bool) : Host.Code (cgemmStrip conjA conjB 16).toKernel Float64 :=
  match conjA, conjB with
  | false, false => cgemmStrip.s16nn.host64
  | true, false => cgemmStrip.s16cn.host64
  | false, true => cgemmStrip.s16nc.host64
  | true, true => cgemmStrip.s16cc.host64

/-- The compiled code of `cgemmStrip conjA conjB 32` at `Float32`. -/
def cgemmStrip.wide32 (conjA conjB : Bool) : Host.Code (cgemmStrip conjA conjB 32).toKernel Float32 :=
  match conjA, conjB with
  | false, false => cgemmStrip.s32nn.host32
  | true, false => cgemmStrip.s32cn.host32
  | false, true => cgemmStrip.s32nc.host32
  | true, true => cgemmStrip.s32cc.host32

end NumLean.KernelLang
