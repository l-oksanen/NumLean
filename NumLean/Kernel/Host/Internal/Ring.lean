module

public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Ring.ReduceChunkLemmas
public import NumLean.Kernel.Ring.TensorRingOpsLemmas

/-!
# `TensorRingOps` from the compiled kernels: over `ℝ` the model is every lawful structure, the proof

The proof of `Host.Lemmas.tensorRingOpsModel_real_eq` (`Host/RingLemmas.lean`): field by field, from the theorems
`…_eq_tensor…` of `NumLean/Kernel/Ops/`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor

open NumLean.KernelLang.Ops.Lemmas

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ` the model is every lawful `TensorRingOps`**: equal to it, field by field. -/
theorem Internal.tensorRingOpsModel_real_eq [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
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

end NumLean.KernelLang.Host
