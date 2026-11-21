module

public import NumLean.Kernel.Host.GemmFastLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Ring.TensorRingOpsLemmas

/-!
# `TensorRingOps` from the compiled kernels: the laws

* `Host.Lemmas.tensorRingOps_eq`: **the structure of the compiled kernels is the structure of the kernels**,
  `Host.tensorRingOps L = tensorRingOpsOfKernels`, for any codes `L` and through any instance of `KernelOps R`
  (every instance computes the reference semantics, and so does the compiled code: field by field, from the
  theorems of `Host/OpsLemmas.lean`);
* `Host.Lemmas.tensorRingOps32_eq`, `tensorRingOps64_eq`: the two structures of the host, for every
  `KernelOps Float32`, `KernelOps Float64`;
* `Host.Lemmas.lawfulRoundingTensorRingOps`: `LawfulRoundingTensorRingOps Rs R` for `Host.tensorRingOps L`, for a
  real scalar with `LawfulRoundingROps` where adding a zero is exact (the hypotheses of
  `KernelLang.Lemmas.lawfulRoundingTensorRingOps`);
* **`Host.Lemmas.lawfulRoundingTensorRingOps32`, `lawfulRoundingTensorRingOps64`**: the rounding laws of the two
  structures of the host (from `KernelLang.Lemmas.lawfulRoundingTensorRingOps_float32`, `_float64` by the
  equality).
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Lemmas

open NumLean.Tensor

/-- **The tensor algebra by compiled kernels is the tensor algebra by kernels**, for any codes and through any
instance of `KernelOps R`. -/
theorem tensorRingOps_eq {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ops : KernelOps R] (L : TileCodes R) :
    (tensorRingOps L : TensorRingOps Rs R) = tensorRingOpsOfKernels := by
  have hg : ∀ {an bn cn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
      (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn])
      (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn))
      (hc : cmap.Injective),
      gemmTileR L alpha beta A amap B bmap C cmap hc
        = KernelLang.Ops.gemmR alpha beta A amap B bmap C cmap hc (zeros _) :=
    fun alpha beta A amap B bmap C cmap hc => Lemmas.gemmTileR_eq L alpha beta A amap B bmap C cmap hc (zeros _)
  simp only [tensorRingOps, tensorRingOpsOfKernels, Ops.Lemmas.sumR_eq, Ops.Lemmas.dotR_eq, Ops.Lemmas.axpyR_eq,
    Ops.Lemmas.axpySelfR_eq, Ops.Lemmas.scalR_eq, Ops.Lemmas.mulR_eq, Ops.Lemmas.gemvR_eq, Ops.Lemmas.gerR_eq,
    hg, Ops.Lemmas.gemvNewR_eq, Lemmas.gemmNewTile_eq, KernelLang.Ops.Lemmas.gemmNew_eq]

/-- **`Host.tensorRingOps32` is the tensor algebra by kernels on `Float32`**, for every `KernelOps Float32` (the
interpreter, a backend). -/
theorem tensorRingOps32_eq (ops : KernelOps Float32) :
    tensorRingOps32 = @tensorRingOpsOfKernels Float32 (Buffer Float32) _ _ _ _ _ ops :=
  tensorRingOps_eq tiles32

/-- **`Host.tensorRingOps64` is the tensor algebra by kernels on `Float64`**, for every `KernelOps Float64` (the
interpreter, a backend). -/
theorem tensorRingOps64_eq (ops : KernelOps Float64) :
    tensorRingOps64 = @tensorRingOpsOfKernels Float64 (Buffer Float64) _ _ _ _ _ ops :=
  tensorRingOps_eq tiles64

/-- **The rounding laws of the tensor algebra by compiled kernels**: `LawfulRoundingTensorRingOps Rs R` for
`Host.tensorRingOps L`, for a real scalar with `LawfulRoundingROps` where adding a zero is exact. -/
theorem lawfulRoundingTensorRingOps {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ToReal R] [LawfulRoundingROps R]
    (h0 : AddZeroExact R) (L : TileCodes R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOps L) :=
  tensorRingOps_eq (ops := instKernelOpsDefault) L ▸ KernelLang.Lemmas.lawfulRoundingTensorRingOps h0

/-- **The rounding laws of the tensor algebra by compiled kernels on `Float32`.** -/
theorem lawfulRoundingTensorRingOps32 :
    @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ tensorRingOps32 :=
  tensorRingOps32_eq instKernelOpsDefault ▸ KernelLang.Lemmas.lawfulRoundingTensorRingOps_float32 instKernelOpsDefault

/-- **The rounding laws of the tensor algebra by compiled kernels on `Float64`.** -/
theorem lawfulRoundingTensorRingOps64 :
    @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ tensorRingOps64 :=
  tensorRingOps64_eq instKernelOpsDefault ▸ KernelLang.Lemmas.lawfulRoundingTensorRingOps_float64 instKernelOpsDefault

end NumLean.KernelLang.Host.Lemmas
