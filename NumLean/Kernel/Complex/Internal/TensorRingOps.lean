/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Complex.Internal.ProductsSpec
public import NumLean.Kernel.Complex.Ops.StripsLemmas
public import NumLean.Kernel.Complex.TensorRingOps
public import NumLean.Kernel.Ring.Internal.Lawful

/-!
# The exact-order complex kernels as `TensorRingOps`: the proof of the laws

* `Cx.Internal.lawfulTensorRingOps`: **every law of `LawfulTensorRingOps`** for the exact-order structure
  `Cx.tensorRingOps` (`Cx.Lemmas.lawfulTensorRingOps`, `Complex/TensorRingOpsLemmas.lean`): the `toVector_…`
  theorems of `Complex/Internal/Ops.lean` and `Complex/Internal/ProductsSpec.lean`;
* `Cx.Internal.tensorRingOps_eq_generic`: hence it is NumLean's generic instance.

Apart from the laws of the structure by lanes (`Complex/Internal/TensorRingOpsLanes.lean`), which need the
rounding instances, so that the compiled host structure (`Host/Complex/RingLemmas.lean`) can use it.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Internal

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- **The complex kernels satisfy every law of `LawfulTensorRingOps`**: each method computes its `Vector`
specification, for every complex scalar that computes on pairs, floats included. -/
theorem lawfulTensorRingOps [ComplexPairArith R K] :
    @LawfulTensorRingOps Ks K _ _ _ _ (tensorRingOps (R := R)) :=
  letI : TensorRingOps Ks K := tensorRingOps (R := R)
  { tensorSum_eq_vector_tensorSum := fun xs xmap => Ops.Internal.csum_eq_vector_tensorSum xs xmap
    toVector_tensorAxpy := fun a xs xmap ys ymap hymap => Ops.Internal.toVector_caxpy a xs xmap ys ymap hymap
    toVector_tensorAxpySelf := fun a data srcMap dstMap hdst h =>
      Ops.Internal.toVector_caxpySelf a data srcMap dstMap hdst h
    toVector_tensorScal := fun a xs xmap hxmap => Ops.Internal.toVector_cscal a xs xmap hxmap
    tensorDot_eq_vector_tensorDot := fun xs xmap ys ymap => Ops.Internal.cdot_eq_vector_tensorDot xs xmap ys ymap
    toVector_tensorMul := fun xs xmap ys ymap hymap => Ops.Internal.toVector_cmul xs xmap ys ymap hymap
    toVector_tensorGemv := fun conjA alpha beta A amap x xmap y ymap hymap =>
      Ops.Internal.toVector_cgemv conjA alpha beta A amap x xmap y ymap hymap
    toVector_tensorGer := fun alpha x xmap y ymap A amap hamap =>
      Ops.Internal.toVector_cger alpha x xmap y ymap A amap hamap
    toVector_tensorGemm := fun conjA conjB alpha beta A amap B bmap C cmap hcmap =>
      Ops.Internal.toVector_cgemm conjA conjB alpha beta A amap B bmap C cmap hcmap
    toVector_tensorGemvNew := fun conjA alpha A amap x xmap =>
      Ops.Internal.toVector_cgemvNew conjA alpha A amap x xmap
    toVector_tensorGemmNew := fun conjA conjB alpha A amap B bmap =>
      Ops.Internal.toVector_cgemmNew conjA conjB alpha A amap B bmap }

/-- **The exact-order complex kernels are NumLean's generic instance**: the same tensors and scalars, bit for bit
on floats (two lawful structures are equal). -/
theorem tensorRingOps_eq_generic [ComplexPairArith R K] :
    (tensorRingOps (R := R) : TensorRingOps Ks K) = instTensorRingOpsOfArrayType :=
  TensorRingOps.Internal.eq_of_lawful _ _ (lawfulTensorRingOps (R := R) (K := K) (Ks := Ks))
    TensorRingOps.Internal.lawfulOfArrayType

/-- The structure by strips is `Cx.tensorRingOps`: the same tensors, for any strips. -/
theorem tensorRingOpsStrips_eq (strips : List Strip) (vstrips : List VStrip) :
    (tensorRingOpsStrips (R := R) strips vstrips : TensorRingOps Ks K) = tensorRingOps (R := R) := by
  simp only [tensorRingOpsStrips, tensorRingOps, Ops.Lemmas.cgemvByStrips_eq, Ops.Lemmas.cgemmByStrips_eq,
    Ops.Lemmas.cgemvNewByStrips_eq, Ops.Lemmas.cgemmNewByStrips_eq]
  rfl

end Cx.Internal

end NumLean.KernelLang
