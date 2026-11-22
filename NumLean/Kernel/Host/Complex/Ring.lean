module

public import NumLean.Kernel.Complex.TensorRingOps
public import NumLean.Kernel.Host.Complex.Ops
public import NumLean.Kernel.Host.Lib

/-!
# `TensorRingOps` of a complex scalar from the compiled kernels

`Host.Cx.tensorRingOps L : TensorRingOps Ks K`: the tensor algebra interface of NumLean
(`NumLean/Interface/TensorAlgebra.lean`) for a complex scalar `K` over its real scalar `R`, on a storage that can
be read as pairs (`PairStorage R K Rs Ks`), **every method a compiled operation** of `Host/Complex/Ops.lean` over
the codes `L : Host.CxCodes R`:

| method | compiled operation | the operation of `Complex/` it is |
|---|---|---|
| `tensorSum` | `Host.Ops.csumR L` | `Ops.csumR` |
| `tensorDot` | `Host.Ops.cdotR L` | `Ops.cdotR` |
| `tensorAxpy` | `Host.Ops.caxpyR L` | `Ops.caxpyR` |
| `tensorAxpySelf` | `Host.Ops.caxpySelfR L` | `Ops.caxpySelfR` |
| `tensorScal` | `Host.Ops.cscalR L` | `Ops.cscalR` |
| `tensorMul` | `Host.Ops.cmulR L` | `Ops.cmulR` |
| `tensorGemv` | `Host.Ops.cgemvR L` | `Ops.cgemvR` |
| `tensorGer` | `Host.Ops.cgerR L` | `Ops.cgerR` |
| `tensorGemm` | `Host.Ops.cgemmR L` | `Ops.cgemmR` |
| `tensorGemvNew` | `Host.Ops.cgemvNewR L` | `Ops.cgemvNewR` |
| `tensorGemmNew` | `Host.Ops.cgemmNewR L` | `Ops.cgemmNewR` |

* `Host.cxCodes32`, `Host.cxCodes64` (`Host/Lib.lean`): the compiled code of the complex kernels
  (`Host/Lib/Complex.lean`, `Host/Lib/ComplexStrip.lean`) at `Float32` (strips of 32 and of 16 entries) and
  `Float64` (strips of 16);
* `Host.Cx.tensorRingOps32 : TensorRingOps (Buffer Complex32) Complex32`, over `Host.cxCodes32`;
* `Host.Cx.tensorRingOps64 : TensorRingOps (Buffer Complex64) Complex64`, over `Host.cxCodes64`.

They are **definitions, not instances**: `Complex64` and `Complex32` have their `TensorRingOps`, and which one a
program uses is chosen per scalar. To use one locally: `attribute [local instance] Host.Cx.tensorRingOps64`.

The theorems are in `Host/Complex/RingLemmas.lean`: the compiled structure is `Cx.tensorRingOps` through any
instance of `KernelOps` (`Host.Cx.Lemmas.tensorRingOps_eq`), hence it has every law of `LawfulTensorRingOps`
(`Host.Cx.Lemmas.lawfulTensorRingOps`), it is NumLean's generic instance (`tensorRingOps_eq_generic`: the same
bits), and it has the rounding laws `LawfulRoundingComplexTensorRingOps`.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

namespace Cx

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]

/-- **The tensor algebra interface of a complex scalar, by compiled kernels**: every method a compiled operation
over the codes `L` (the table of the module docstring). Not an instance. -/
@[instance_reducible, inline] def tensorRingOps (L : CxCodes R) : TensorRingOps Ks K where
  tensorSum xs xmap := Ops.csumR L xs xmap
  tensorAxpy a xs xmap ys ymap hymap := Ops.caxpyR L a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := Ops.caxpySelfR L a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := Ops.cscalR L a xs xmap hxmap
  tensorDot xs xmap ys ymap := Ops.cdotR L xs xmap ys ymap
  tensorMul xs xmap ys ymap hymap := Ops.cmulR L xs xmap ys ymap hymap
  tensorGemv conjA alpha beta A amap x xmap y ymap hymap := Ops.cgemvR L conjA alpha beta A amap x xmap y ymap hymap
  tensorGer alpha x xmap y ymap A amap hamap := Ops.cgerR L alpha x xmap y ymap A amap hamap
  tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    Ops.cgemmR L conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew conjA alpha A amap x xmap := Ops.cgemvNewR L conjA alpha A amap x xmap
  tensorGemmNew conjA conjB alpha A amap B bmap := Ops.cgemmNewR L conjA conjB alpha A amap B bmap

/-- **The tensor algebra interface of `Complex32` on `Buffer Complex32`, by compiled kernels.** Not an
instance. -/
@[instance_reducible] def tensorRingOps32 : TensorRingOps (Buffer Complex32) Complex32 :=
  tensorRingOps (R := Float32) cxCodes32

/-- **The tensor algebra interface of `Complex64` on `Buffer Complex64`, by compiled kernels.** Not an
instance. -/
@[instance_reducible] def tensorRingOps64 : TensorRingOps (Buffer Complex64) Complex64 :=
  tensorRingOps (R := Float64) cxCodes64

end Cx

end NumLean.KernelLang.Host
