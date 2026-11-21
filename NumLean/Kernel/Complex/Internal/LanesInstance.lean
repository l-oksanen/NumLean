module

public import NumLean.Kernel.Complex.Instance
public import NumLean.Kernel.Complex.Internal.LanesGemmOps
public import NumLean.Kernel.Complex.Internal.LanesRounding
public import NumLean.Kernel.Complex.Lanes
public import NumLean.Kernel.Host.Internal.ComplexRing
public import NumLean.Kernel.Ring.Internal.AddZeroExact
public import NumLean.Kernel.Ring.Internal.Lawful
public import NumLean.Rounding.Instances
public import NumLean.Rounding.Internal.ComplexHost

/-!
# The complex kernels by lanes as `TensorRingOps`: the proofs of the laws

The proofs of the theorems of `Complex/LanesLemmas.lean`.

* `Cx.Internal.lawfulRoundingComplexTensorRingOps_exact`: the exact-order structure `Cx.tensorRingOps` satisfies
  the rounding law (it is NumLean's generic instance, which does);
* `Cx.Internal.lawfulRoundingComplexTensorRingOpsLanes`: **the rounding law for `Cx.tensorRingOpsLanes`**: the
  fields of the sum, the dot product and the matrix-vector products from `Complex/Internal/LanesRounding.lean`,
  the others from the exact-order structure, whose methods they are;
* `Ops.Internal.csumL_eq_tensorSum`, …: over `ℂ` the lane operations are NumLean's methods (the rounding bounds
  with unit roundoff `0`);
* `Cx.Internal.tensorRingOpsLanes_complex_eq`: over `ℂ` the structure is every lawful `TensorRingOps`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Cx.Internal

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

/-- **The exact-order complex kernels are NumLean's generic instance**: the same tensors and scalars, bit for bit
on floats (two lawful structures are equal). -/
theorem tensorRingOps_eq_generic [ComplexPairArith R K] :
    (tensorRingOps (R := R) : TensorRingOps Ks K) = instTensorRingOpsOfArrayType :=
  TensorRingOps.Internal.eq_of_lawful _ _ (lawfulTensorRingOps (R := R) (K := K) (Ks := Ks))
    TensorRingOps.Internal.lawfulOfArrayType

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K]

/-- **The exact-order complex kernels satisfy the rounding law** `LawfulRoundingComplexTensorRingOps`: they are
the generic instance. -/
theorem lawfulRoundingComplexTensorRingOps_exact :
    @LawfulRoundingComplexTensorRingOps Ks K R _ _ _ _ _ (tensorRingOps (R := R)) :=
  tensorRingOps_eq_generic (R := R) (Ks := Ks) (K := K) ▸ ArrayType.lawfulRoundingComplexTensorRingOps

/-- **The rounding law of the complex kernels by lanes**: `LawfulRoundingComplexTensorRingOps Ks K` for
`Cx.tensorRingOpsLanes`, every field as the class states it, where adding a zero is exact. -/
theorem lawfulRoundingComplexTensorRingOpsLanes (h0 : AddZeroExact R) :
    @LawfulRoundingComplexTensorRingOps Ks K R _ _ _ _ _ (tensorRingOpsLanes (R := R)) :=
  have L := lawfulRoundingComplexTensorRingOps_exact (R := R) (K := K) (Ks := Ks)
  letI : TensorRingOps Ks K := tensorRingOpsLanes (R := R)
  { tensorSum_error_le := fun {_ _ shape} xs xmap =>
      Ops.Lemmas.csumL_error_le h0 _ (Internal.reduceGroups_pos shape.numel) xs xmap
    tensorDot_error_le := fun {_ _ _ shape} xs xmap ys ymap =>
      Ops.Lemmas.cdotL_error_le h0 _ (Internal.reduceGroups_pos shape.numel) xs xmap ys ymap
    tensorScal_error_le := fun a xs xmap hxmap i => L.tensorScal_error_le a xs xmap hxmap i
    tensorMul_error_le := fun xs xmap ys ymap hymap i => L.tensorMul_error_le xs xmap ys ymap hymap i
    tensorAxpy_error_le := fun a xs xmap ys ymap hymap i => L.tensorAxpy_error_le a xs xmap ys ymap hymap i
    tensorAxpySelf_error_le := fun a data srcMap dstMap hdst h i =>
      L.tensorAxpySelf_error_le a data srcMap dstMap hdst h i
    tensorGer_error_le := fun alpha x xmap y ymap A amap hamap i j =>
      L.tensorGer_error_le alpha x xmap y ymap A amap hamap i j
    tensorGemv_error_le := fun conjA alpha beta A amap x xmap y ymap hymap i =>
      Ops.Lemmas.cgemvL_error_le h0 conjA alpha beta A amap x xmap y ymap hymap i
    tensorGemm_error_le := fun conjA conjB alpha beta A amap B bmap C cmap hcmap b i j => by
      intro N u γ μ κ out
      have e : out = (Ops.cgemmR conjA conjB alpha beta A amap B bmap C cmap hcmap).atLayout cmap
          (b.prod (i.prod j)) :=
        congrArg (fun T => T.atLayout cmap (b.prod (i.prod j)))
          (Ops.Lemmas.cgemmL_eq_cgemmR (R := R) conjA conjB alpha beta A amap B bmap C cmap hcmap)
      rw [e]
      exact L.tensorGemm_error_le conjA conjB alpha beta A amap B bmap C cmap hcmap b i j
    tensorGemvNew_error_le := fun conjA alpha A amap x xmap i =>
      Ops.Lemmas.cgemvNewL_error_le h0 conjA alpha A amap x xmap i
    tensorGemmNew_error_le := fun conjA conjB alpha A amap B bmap b i j => by
      intro N u γ μ κ out
      have e : out = (Ops.cgemmNewR conjA conjB alpha A amap B bmap)[IndexType.toFin (b.prod (i.prod j))] :=
        congrArg (fun T => T[IndexType.toFin (b.prod (i.prod j))])
          (Ops.Lemmas.cgemmNewL_eq_cgemmNewR (R := R) conjA conjB alpha A amap B bmap)
      rw [e]
      exact L.tensorGemmNew_error_le conjA conjB alpha A amap B bmap b i j }

end Cx.Internal

end NumLean.KernelLang
