module

public import NumLean.Kernel.Host.DirectLemmas
public import NumLean.Kernel.Host.GemmFastLemmas
public import NumLean.Kernel.Host.GemvMatLemmas
public import NumLean.Kernel.Host.OpsLemmas
public import NumLean.Kernel.Host.ReduceFastLemmas
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Ring.ReduceChunkLemmas
public import NumLean.Kernel.Ring.TensorRingOpsLemmas

/-!
# `TensorRingOps` from the compiled kernels: the laws

* `Host.Lemmas.tensorRingOps_eq`: **the structure of the compiled kernels is the model**,
  `Host.tensorRingOps T C = Host.tensorRingOpsModel`, for any codes and through any instance of `KernelOps R`
  (every instance computes the reference semantics, and so does the compiled code: field by field, from the
  theorems of `Host/OpsLemmas.lean`, `Host/ReduceFastLemmas.lean`, `Host/GemmFastLemmas.lean`);
* `Host.Lemmas.tensorRingOps32_eq`, `tensorRingOps64_eq`: the two structures of the host, for every
  `KernelOps Float32`, `KernelOps Float64`;
* `Host.Lemmas.tensorRingOpsModel_real_eq`: **over `ℝ` the model is every lawful `TensorRingOps`** (field by
  field, from the theorems `…_eq_tensor…` of `NumLean/Kernel/Ops/`);
* `Host.Lemmas.lawfulRoundingTensorRingOpsModel`: `LawfulRoundingTensorRingOps Rs R` for the model, every field
  as the class states it, for a real scalar with `LawfulRoundingROps` where adding a zero is exact;
  `Host.Lemmas.lawfulRoundingTensorRingOps`: the same for `Host.tensorRingOps T C`;
* **`Host.Lemmas.lawfulRoundingTensorRingOps32`, `lawfulRoundingTensorRingOps64`**: the rounding laws of the two
  structures of the host.

The compiled structure is not `tensorRingOpsOfKernels` on floats: its four reductions add in the order of the
host (`Ops/ReduceChunk.lean`), not in the lanes of a device. Both satisfy the same rounding laws.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Lemmas

open NumLean.Tensor

/-- **The tensor algebra by compiled kernels is the model**, for any codes and through any instance of
`KernelOps R`. -/
theorem tensorRingOps_eq {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [ops : KernelOps R] [Direct R] (T : TileCodes R) (C : ChunkCodes R)
    (X : XCodes R) : (tensorRingOps T C X : TensorRingOps Rs R) = tensorRingOpsModel := by
  have hg : ∀ {an bn cn : Nat} {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}
      (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn])
      (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (Cm : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn))
      (hc : cmap.Injective),
      gemmTileR T alpha beta A amap B bmap Cm cmap hc
        = KernelLang.Ops.gemmR alpha beta A amap B bmap Cm cmap hc (zeros _) :=
    fun alpha beta A amap B bmap Cm cmap hc => Lemmas.gemmTileR_eq T alpha beta A amap B bmap Cm cmap hc (zeros _)
  simp only [tensorRingOps, tensorRingOpsModel, Ops.Lemmas.sumCP_eq, Ops.Lemmas.dotCP_eq, Ops.Lemmas.axpyRP_eq,
    Ops.Lemmas.scalRP_eq, Ops.Lemmas.mulRP_eq, Ops.Lemmas.axpySelfDP_eq, Ops.Lemmas.gerDP_eq,
    Ops.Lemmas.axpySelfD_eq, Ops.Lemmas.gerD_eq, Ops.Lemmas.sumC_eq, Ops.Lemmas.dotC_eq, Ops.Lemmas.axpyR_eq,
    Ops.Lemmas.scalR_eq, Ops.Lemmas.mulR_eq, Ops.Lemmas.gemvM_eq,
    hg, Ops.Lemmas.gemvNewM_eq, Lemmas.gemmNewTile_eq, KernelLang.Ops.Lemmas.gemmNew_eq]

/-- **`Host.tensorRingOps32` is the model on `Float32`**, for every `KernelOps Float32` (the interpreter, a
backend). -/
theorem tensorRingOps32_eq (ops : KernelOps Float32) :
    tensorRingOps32 = @tensorRingOpsModel Float32 (Buffer Float32) _ _ _ _ _ ops :=
  tensorRingOps_eq tiles32 chunkCodes32 xcodes32

/-- **`Host.tensorRingOps64` is the model on `Float64`**, for every `KernelOps Float64` (the interpreter, a
backend). -/
theorem tensorRingOps64_eq (ops : KernelOps Float64) :
    tensorRingOps64 = @tensorRingOpsModel Float64 (Buffer Float64) _ _ _ _ _ ops :=
  tensorRingOps_eq tiles64 chunkCodes64 xcodes64

section Real

open NumLean.KernelLang.Ops.Lemmas

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ` the model is every lawful `TensorRingOps`**: equal to it, field by field. -/
theorem tensorRingOpsModel_real_eq [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    (tensorRingOpsModel : TensorRingOps Rs ℝ) = inst := by
  have hstar : ∀ x : ℝ, star x = x := fun _ => rfl
  refine TensorRingOps.Internal.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap
    exact sumC_eq_tensorSum xs xmap _
  · funext r m n shape a xs xmap ys ymap hymap
    exact axpyR_eq_tensorAxpy_real a xs xmap ys ymap hymap
  · funext r n shape a data srcMap dstMap hdst h
    exact axpySelfR_eq_tensorAxpySelf a data srcMap dstMap hdst h
  · funext r n shape a xs xmap hxmap
    exact scalR_eq_tensorScal a xs xmap hxmap
  · funext r m n shape xs xmap ys ymap
    exact dotC_eq_tensorDot hstar xs xmap ys ymap _
  · funext r m n shape xs xmap ys ymap hymap
    exact mulR_eq_tensorMul xs xmap ys ymap hymap
  · funext an xn yn ra rc rows cols conjA alpha beta A amap x xmap y ymap hymap
    exact (gemvC_eq_tensorGemv alpha beta A amap x xmap y ymap hymap _).trans
      (TensorRingOps.tensorGemv_conj_eq hstar conjA alpha beta A amap x xmap y ymap hymap).symm
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact gerR_eq_tensorGer alpha x xmap y ymap A amap hamap
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact (gemmR_eq_tensorGemm alpha beta A amap B bmap C cmap hcmap _).trans
      (TensorRingOps.tensorGemm_conj_eq hstar conjA conjB alpha beta A amap B bmap C cmap hcmap).symm
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact gemvNewC_eq_tensorGemvNew conjA alpha A amap x xmap _
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap
    exact (gemmNew_eq alpha A amap B bmap _).trans ((gemmNewR_eq_tensorGemmNew alpha A amap B bmap).trans
      (TensorRingOps.tensorGemmNew_conj_eq hstar conjA conjB alpha A amap B bmap).symm)

end Real

section Rounding

open NumLean.KernelLang.Ops.Internal NumLean.KernelLang.Internal

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [ToReal R] [LawfulRoundingROps R]

/-- **The rounding laws of the model**, as the class states them, for a real scalar with `LawfulRoundingROps`
where adding a zero is exact. -/
theorem lawfulRoundingTensorRingOpsModel [KernelOps R] (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ tensorRingOpsModel :=
  letI : TensorRingOps Rs R := tensorRingOpsModel
  { tensorSum_error_le := fun xs xmap => sumC_error_le h0 xs xmap _
    tensorDot_error_le := fun xs xmap ys ymap => dotC_error_le h0 xs xmap ys ymap _
    tensorScal_error_le := fun a xs xmap hxmap i => scalR_error_le a xs xmap hxmap i
    tensorMul_error_le := fun xs xmap ys ymap hymap i => mulR_error_le xs xmap ys ymap hymap i
    tensorAxpy_error_le := fun a xs xmap ys ymap hymap i => axpyR_error_le a xs xmap ys ymap hymap i
    tensorAxpySelf_error_le := fun a data srcMap dstMap hdst _ i => axpySelfR_error_le a data srcMap dstMap hdst i
    tensorGer_error_le := fun alpha x xmap y ymap A amap hamap i j =>
      gerR_error_le alpha x xmap y ymap A amap hamap i j
    tensorGemv_error_le := fun _ alpha beta A amap x xmap y ymap hymap i =>
      gemvC_error_le h0 alpha beta A amap x xmap y ymap hymap _ i
    tensorGemm_error_le := fun _ _ alpha beta A amap B bmap C cmap hcmap b i j =>
      gemmR_error_le alpha beta A amap B bmap C cmap hcmap _ b i j
    tensorGemvNew_error_le := fun _ alpha A amap x xmap i => gemvNewC_error_le h0 alpha A amap x xmap _ i
    tensorGemmNew_error_le := fun _ _ alpha A amap B bmap b i j => gemmNew_error_le alpha A amap B bmap _ b i j }

/-- **The rounding laws of the tensor algebra by compiled kernels**: `LawfulRoundingTensorRingOps Rs R` for
`Host.tensorRingOps T C`, for a real scalar with `LawfulRoundingROps` where adding a zero is exact. -/
theorem lawfulRoundingTensorRingOps [Direct R] (h0 : AddZeroExact R) (T : TileCodes R) (C : ChunkCodes R)
    (X : XCodes R) : @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOps T C X) :=
  tensorRingOps_eq (ops := instKernelOpsDefault) T C X ▸ lawfulRoundingTensorRingOpsModel h0

end Rounding

/-- **The rounding laws of the tensor algebra by compiled kernels on `Float32`.** -/
theorem lawfulRoundingTensorRingOps32 :
    @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ tensorRingOps32 :=
  lawfulRoundingTensorRingOps KernelLang.Lemmas.addZeroExact_of_ieeeBinary tiles32 chunkCodes32 xcodes32

/-- **The rounding laws of the tensor algebra by compiled kernels on `Float64`.** -/
theorem lawfulRoundingTensorRingOps64 :
    @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ tensorRingOps64 :=
  lawfulRoundingTensorRingOps KernelLang.Lemmas.addZeroExact_of_ieeeBinary tiles64 chunkCodes64 xcodes64

end NumLean.KernelLang.Host.Lemmas
