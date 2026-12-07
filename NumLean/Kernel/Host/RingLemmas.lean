/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Ops.DirectLemmas
public import NumLean.Kernel.Host.Ops.GemmLemmas
public import NumLean.Kernel.Host.Ops.GemvLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.Ops.ReduceLemmas
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Ring.TensorRingOpsLemmas
public import NumLean.Kernel.Ring.ReduceDenseLemmas

/-!
# `TensorRingOps` of the host: the laws

* `Host.Lemmas.tensorRingOps_eq`: **the compiled structure is the specification**,
  `Host.tensorRingOps K = Host.tensorRingOpsSpec`, for any codes and through any instance of `KernelOps R`
  (every instance computes the reference semantics, and so does the compiled code: field by field, from the
  theorems of `Host/Ops/DirectLemmas.lean`, `Host/Ops/GemvLemmas.lean`, `Host/Ops/GemmLemmas.lean`);
* `Host.Lemmas.tensorRingOps32_eq`, `tensorRingOps64_eq`: the two structures of the host, for every
  `KernelOps Float32`, `KernelOps Float64`;
* `Host.Lemmas.tensorRingOpsSpec_real_eq`: **over `ℝ` the specification is every lawful `TensorRingOps`** (field
  by field, from the theorems `…_eq_tensor…` of `NumLean/Kernel/Ops/*Lemmas.lean`);
* `Host.Lemmas.lawfulRoundingTensorRingOpsSpec`: `LawfulRoundingTensorRingOps Rs R` for the specification, every
  field as the class states it, for a real scalar with `LawfulRoundingROps` where adding a zero is exact, from the
  bounds of the operations (`Ring/RoundingLemmas.lean`, `Ring/ReduceDenseLemmas.lean`): `axpy_error_le`,
  `axpySelf_error_le`, `scal_error_le`, `mul_error_le`, `gerByEntry_error_le` (the five methods it shares with
  `tensorRingOpsByLanes`), `sumByChunksDense_error_le`, `dotByChunksDense_error_le`, `gemvByChunks_error_le`,
  `gemvNewByChunks_error_le`, `gemm_error_le`, `gemmNew_error_le`;
  `Host.Lemmas.lawfulRoundingTensorRingOps`: the same for `Host.tensorRingOps K`;
* **`Host.Lemmas.lawfulRoundingTensorRingOps32`, `lawfulRoundingTensorRingOps64`**: the rounding laws of the two
  structures of the host.

The compiled structure is not the device structure `tensorRingOpsByLanes` on floats: its four reductions add in
the order of the host (`Ops.sumByChunksDense`, …), not in the lanes of a device. Both satisfy the same rounding
laws.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Lemmas

open NumLean.Tensor

/-- **The tensor algebra by compiled kernels is its specification** `Host.tensorRingOpsSpec`, for any codes and
through any instance of
`KernelOps R`. -/
theorem tensorRingOps_eq {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ops : KernelOps R] [Direct R] (K : RealCodes R) :
    (tensorRingOps K : TensorRingOps Rs R) = tensorRingOpsSpec := by
  have hg : ∀ {an bn cn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
      (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn])
      (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (Cm : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn))
      (hc : cmap.Injective),
      gemmByTiles K.gemm alpha beta A amap B bmap Cm cmap hc
        = KernelLang.Ops.gemm alpha beta A amap B bmap Cm cmap hc :=
    fun alpha beta A amap B bmap Cm cmap hc => Lemmas.gemmByTiles_eq K.gemm alpha beta A amap B bmap Cm cmap hc
  simp only [tensorRingOps, tensorRingOpsSpec, Ops.Lemmas.sumByChunksDirect_eq, Ops.Lemmas.dotByChunksDirect_eq,
    Ops.Lemmas.axpyDirect_eq, Ops.Lemmas.scalDirect_eq, Ops.Lemmas.mulDirect_eq, Ops.Lemmas.axpySelfDirect_eq,
    Ops.Lemmas.gerByRowsDirect_eq, ← KernelLang.Ops.Lemmas.gerByEntry_eq_gerByRows, Ops.Lemmas.gemvByChunks_eq,
    Ops.Lemmas.gemvNewByChunks_eq, hg, Lemmas.gemmNewByTiles_eq]
  rfl

/-- **`Host.tensorRingOps32` is the specification on `Float32`**, for every `KernelOps Float32` (the interpreter, a
backend). -/
theorem tensorRingOps32_eq (ops : KernelOps Float32) :
    tensorRingOps32 = @tensorRingOpsSpec Float32 (Buffer Float32) _ _ _ _ _ ops :=
  tensorRingOps_eq realCodes32

/-- **`Host.tensorRingOps64` is the specification on `Float64`**, for every `KernelOps Float64` (the interpreter, a
backend). -/
theorem tensorRingOps64_eq (ops : KernelOps Float64) :
    tensorRingOps64 = @tensorRingOpsSpec Float64 (Buffer Float64) _ _ _ _ _ ops :=
  tensorRingOps_eq realCodes64

section Real

open NumLean.KernelLang.Ops.Lemmas

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ` the specification is every lawful `TensorRingOps`**: equal to it, field by field (the theorems
`…_eq_tensor…` of the operations of `Kernel/Ops/`). -/
theorem tensorRingOpsSpec_real_eq [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    (tensorRingOpsSpec : TensorRingOps Rs ℝ) = inst := by
  have hstar : ∀ x : ℝ, star x = x := fun _ => rfl
  refine TensorRingOps.Lemmas.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap; exact sumByChunksDense_eq_tensorSum xs xmap
  · funext r m n shape a xs xmap ys ymap hymap; exact axpy_eq_tensorAxpy_real a xs xmap ys ymap hymap
  · funext r n shape a data srcMap dstMap hdst h; exact axpySelf_eq_tensorAxpySelf a data srcMap dstMap hdst h
  · funext r n shape a xs xmap hxmap; exact scal_eq_tensorScal a xs xmap hxmap
  · funext r m n shape xs xmap ys ymap; exact dotByChunksDense_eq_tensorDot hstar xs xmap ys ymap
  · funext r m n shape xs xmap ys ymap hymap; exact mul_eq_tensorMul xs xmap ys ymap hymap
  · funext an xn yn ra rc rows cols conjA alpha beta A amap x xmap y ymap hymap
    exact gemvByChunks_eq_tensorGemv conjA alpha beta A amap x xmap y ymap hymap
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact gerByEntry_eq_tensorGer alpha x xmap y ymap A amap hamap
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact (gemm_eq_tensorGemm alpha beta A amap B bmap C cmap hcmap).trans
      (TensorRingOps.tensorGemm_conj_eq hstar conjA conjB alpha beta A amap B bmap C cmap hcmap).symm
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact gemvNewByChunks_eq_tensorGemvNew conjA alpha A amap x xmap
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap
    exact (gemmNew_eq_tensorGemmNew alpha A amap B bmap).trans
      (TensorRingOps.tensorGemmNew_conj_eq hstar conjA conjB alpha A amap B bmap).symm

end Real

section Rounding

open NumLean.KernelLang.Ops.Lemmas

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [ToReal R] [LawfulRoundingROps R]

/-- **The rounding laws of the specification**, as the class states them, for a real scalar with
`LawfulRoundingROps` where adding a zero is exact: every field is the bound of the operation the method is
(`Ring/RoundingLemmas.lean`, `Ring/ReduceDenseLemmas.lean`). -/
theorem lawfulRoundingTensorRingOpsSpec [KernelOps R] (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ tensorRingOpsSpec :=
  letI : TensorRingOps Rs R := tensorRingOpsSpec
  { tensorSum_error_le := sumByChunksDense_error_le h0
    tensorDot_error_le := dotByChunksDense_error_le h0
    tensorScal_error_le := scal_error_le
    tensorMul_error_le := mul_error_le
    tensorAxpy_error_le := axpy_error_le
    tensorAxpySelf_error_le := axpySelf_error_le
    tensorGer_error_le := gerByEntry_error_le
    tensorGemv_error_le := fun _ => gemvByChunks_error_le h0
    tensorGemm_error_le := fun _ _ alpha beta A amap B bmap C cmap hcmap =>
      gemm_error_le alpha beta A amap B bmap C cmap hcmap
    tensorGemvNew_error_le := fun _ => gemvNewByChunks_error_le h0
    tensorGemmNew_error_le := fun _ _ alpha A amap B bmap => gemmNew_error_le alpha A amap B bmap }

/-- **The rounding laws of the tensor algebra by compiled kernels**: `LawfulRoundingTensorRingOps Rs R` for
`Host.tensorRingOps K`, for a real scalar with `LawfulRoundingROps` where adding a zero is exact. -/
theorem lawfulRoundingTensorRingOps [Direct R] (h0 : AddZeroExact R) (K : RealCodes R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOps K) :=
  tensorRingOps_eq (ops := instKernelOpsDefault) K ▸ lawfulRoundingTensorRingOpsSpec h0

end Rounding

/-- **The rounding laws of the tensor algebra by compiled kernels on `Float32`.** -/
theorem lawfulRoundingTensorRingOps32 :
    @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ tensorRingOps32 :=
  lawfulRoundingTensorRingOps AddZeroExact.of_ieeeBinary realCodes32

/-- **The rounding laws of the tensor algebra by compiled kernels on `Float64`.** -/
theorem lawfulRoundingTensorRingOps64 :
    @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ tensorRingOps64 :=
  lawfulRoundingTensorRingOps AddZeroExact.of_ieeeBinary realCodes64

end NumLean.KernelLang.Host.Lemmas
