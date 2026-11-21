module

public import NumLean.Interface.TensorAlgebra
public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Complex.Internal.ProductsSpec
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Complex.Ops.Products

/-!
# The complex kernels as `TensorRingOps`

`Cx.tensorRingOps` collects the complex operations of `Complex/Ops.lean` and `Complex/Ops/Products.lean` into
NumLean's interface `TensorRingOps Ks K` for a complex scalar `K` over its real scalar `R`, whose storage can be
read as pairs (`PairStorage R K Rs Ks`) and whose reals run kernels (`KernelOps R`). `Cx.lawfulTensorRingOps`
proves **every law of `LawfulTensorRingOps`** for it, for every complex scalar that computes on pairs
(`ComplexPairArith`: `Complex64`, `Complex32`, `ℂ`): each method computes NumLean's `Vector` specification,
in the float models too, because the kernels do the operations of the specification in its order and fuse
nothing.

Both are **definitions, not instances**: `Complex64` and `Complex32` have their `TensorRingOps` (the generic
instance under the names of `Interface/Host/ComplexTensorAlgebra.lean`), and the code that runs for them is the
dispatch `Host.Cx.tensorRingOpsAuto64`, `tensorRingOpsAuto32` over the compiled form of this structure
(`Host/ComplexAuto.lean`, `Scalar/Model/Float.lean`). To use them locally:
`attribute [local instance] Cx.tensorRingOps`.

Proof obligation kept here: none (`Cx.lawfulTensorRingOps` is the theorem this file is for; its proofs are the
`toVector_…` theorems of `Complex/Internal/`).
-/

@[expose] public section

namespace NumLean.KernelLang.Cx

open NumLean.Tensor

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- **The complex kernels as NumLean's `TensorRingOps`** at the complex scalar `K`: every method is a launch of
kernels on buffers of `real[2]` over the storage of the tensor. -/
@[reducible] def tensorRingOps : TensorRingOps Ks K where
  tensorSum xs xmap := Ops.csumR xs xmap
  tensorAxpy a xs xmap ys ymap hymap := Ops.caxpyR a xs xmap ys ymap hymap
  tensorAxpySelf a data srcMap dstMap hdst _ := Ops.caxpySelfR a data srcMap dstMap hdst
  tensorScal a xs xmap hxmap := Ops.cscalR a xs xmap hxmap
  tensorDot xs xmap ys ymap := Ops.cdotR xs xmap ys ymap
  tensorMul xs xmap ys ymap hymap := Ops.cmulR xs xmap ys ymap hymap
  tensorGemv conjA alpha beta A amap x xmap y ymap hymap := Ops.cgemvR conjA alpha beta A amap x xmap y ymap hymap
  tensorGer alpha x xmap y ymap A amap hamap := Ops.cgerR alpha x xmap y ymap A amap hamap
  tensorGemm conjA conjB alpha beta A amap B bmap C cmap hcmap :=
    Ops.cgemmR conjA conjB alpha beta A amap B bmap C cmap hcmap
  tensorGemvNew conjA alpha A amap x xmap := Ops.cgemvNewR conjA alpha A amap x xmap
  tensorGemmNew conjA conjB alpha A amap B bmap := Ops.cgemmNewR conjA conjB alpha A amap B bmap

/-- **The complex kernels satisfy every law of `LawfulTensorRingOps`**: each method computes its `Vector`
specification, for every complex scalar that computes on pairs, floats included. -/
theorem lawfulTensorRingOps [ComplexPairArith R K] :
    @LawfulTensorRingOps Ks K _ _ _ _ (tensorRingOps (R := R)) :=
  letI : TensorRingOps Ks K := tensorRingOps (R := R)
  { tensorSum_eq_vector_tensorSum := fun xs xmap => Ops.Lemmas.csumR_eq_vector_tensorSum xs xmap
    toVector_tensorAxpy := fun a xs xmap ys ymap hymap => Ops.Lemmas.toVector_caxpyR a xs xmap ys ymap hymap
    toVector_tensorAxpySelf := fun a data srcMap dstMap hdst h =>
      Ops.Lemmas.toVector_caxpySelfR a data srcMap dstMap hdst h
    toVector_tensorScal := fun a xs xmap hxmap => Ops.Lemmas.toVector_cscalR a xs xmap hxmap
    tensorDot_eq_vector_tensorDot := fun xs xmap ys ymap => Ops.Lemmas.cdotR_eq_vector_tensorDot xs xmap ys ymap
    toVector_tensorMul := fun xs xmap ys ymap hymap => Ops.Lemmas.toVector_cmulR xs xmap ys ymap hymap
    toVector_tensorGemv := fun conjA alpha beta A amap x xmap y ymap hymap =>
      Ops.Lemmas.toVector_cgemvR conjA alpha beta A amap x xmap y ymap hymap
    toVector_tensorGer := fun alpha x xmap y ymap A amap hamap =>
      Ops.Lemmas.toVector_cgerR alpha x xmap y ymap A amap hamap
    toVector_tensorGemm := fun conjA conjB alpha beta A amap B bmap C cmap hcmap =>
      Ops.Lemmas.toVector_cgemmR conjA conjB alpha beta A amap B bmap C cmap hcmap
    toVector_tensorGemvNew := fun conjA alpha A amap x xmap =>
      Ops.Lemmas.toVector_cgemvNewR conjA alpha A amap x xmap
    toVector_tensorGemmNew := fun conjA conjB alpha A amap B bmap =>
      Ops.Lemmas.toVector_cgemmNewR conjA conjB alpha A amap B bmap }

end NumLean.KernelLang.Cx
