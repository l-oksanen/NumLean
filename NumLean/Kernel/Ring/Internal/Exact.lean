module

public import NumLean.Kernel.Ops.AxpySelfLemmas
public import NumLean.Kernel.Ops.GerRowsLemmas
public import NumLean.Kernel.Ops.GemvDLemmas
public import NumLean.Kernel.Ops.GemmDLemmas
public import NumLean.Kernel.Ops.GerELemmas
public import NumLean.Kernel.Ops.OnceLemmas
public import NumLean.Kernel.Ops.ReduceDLemmas
public import NumLean.Kernel.Ring.Internal.Entries
public import NumLean.Scalar.Real

/-!
# Over `ℝ` the structure of the kernels is the lawful `TensorRingOps`

`Internal.tensorRingOpsOfKernels_real_eq`: over `ℝ`, `tensorRingOpsOfKernels` is equal, field by field, to every
`TensorRingOps Rs ℝ` that satisfies `LawfulTensorRingOps` (the theorems `…_eq_tensor…` of `NumLean/Kernel/Ops/`);
hence it satisfies the law itself (`Internal.lawfulTensorRingOps_real`).

* `TensorRingOps.Internal.ext`: two structures with the same methods are equal;
* `Ops.Internal.gemvNewR_eq_tensorGemvNew`: over `ℝ`, `gemvNewR` is NumLean's `tensorGemvNew` (the other
  operations have their theorem in `Ops/`).
-/

@[expose] public section

namespace NumLean

open Tensor

/-- Two `TensorRingOps` structures with the same methods are equal. -/
theorem TensorRingOps.Internal.ext {Ks K : Type} [RingOps K] [Star K] [ArrayType Ks K] [HasDefaultFlatRepr K Ks]
    (a b : TensorRingOps Ks K)
    (h1 : @TensorRingOps.tensorSum _ _ _ _ _ _ a = @TensorRingOps.tensorSum _ _ _ _ _ _ b)
    (h2 : @TensorRingOps.tensorAxpy _ _ _ _ _ _ a = @TensorRingOps.tensorAxpy _ _ _ _ _ _ b)
    (h3 : @TensorRingOps.tensorAxpySelf _ _ _ _ _ _ a = @TensorRingOps.tensorAxpySelf _ _ _ _ _ _ b)
    (h4 : @TensorRingOps.tensorScal _ _ _ _ _ _ a = @TensorRingOps.tensorScal _ _ _ _ _ _ b)
    (h5 : @TensorRingOps.tensorDot _ _ _ _ _ _ a = @TensorRingOps.tensorDot _ _ _ _ _ _ b)
    (h6 : @TensorRingOps.tensorMul _ _ _ _ _ _ a = @TensorRingOps.tensorMul _ _ _ _ _ _ b)
    (h7 : @TensorRingOps.tensorGemv _ _ _ _ _ _ a = @TensorRingOps.tensorGemv _ _ _ _ _ _ b)
    (h8 : @TensorRingOps.tensorGer _ _ _ _ _ _ a = @TensorRingOps.tensorGer _ _ _ _ _ _ b)
    (h9 : @TensorRingOps.tensorGemm _ _ _ _ _ _ a = @TensorRingOps.tensorGemm _ _ _ _ _ _ b)
    (h10 : @TensorRingOps.tensorGemvNew _ _ _ _ _ _ a = @TensorRingOps.tensorGemvNew _ _ _ _ _ _ b)
    (h11 : @TensorRingOps.tensorGemmNew _ _ _ _ _ _ a = @TensorRingOps.tensorGemmNew _ _ _ _ _ _ b) : a = b := by
  cases a
  cases b
  cases h1; cases h2; cases h3; cases h4; cases h5; cases h6; cases h7; cases h8; cases h9; cases h10; cases h11
  rfl

end NumLean

namespace NumLean.KernelLang

open NumLean.Tensor NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Lemmas

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ`, `gemvNewR` is NumLean's `tensorGemvNew`**, for layouts of any rank and every value of the
conjugation flag. -/
theorem Ops.Internal.gemvNewR_eq_tensorGemvNew [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ]
    {rr rc : Rank} {rows : Shape rr} {cols : Shape rc} {an xn : Nat} (conjA : Bool) (alpha : ℝ) (A : ℝ^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : ℝ^[xn]) (xmap : Layout cols h(xn)) (zero : ℝ^[rows.numel]) :
    gemvNewR alpha A amap x xmap zero = TensorRingOps.tensorGemvNew (Ks := Rs) conjA alpha A amap x xmap := by
  refine Tensor.Lemmas.ext fun g => ?_
  obtain ⟨t, rfl⟩ : ∃ t : FinHTuple rows, g = IndexType.toFin t :=
    ⟨IndexType.fromFin g, (IndexType.toFin_fromFin g).symm⟩
  unfold gemvNewR
  rw [TensorRingOps.getElem_tensorGemvNew, getElem_scalAll, gemvRows_real]
  simp [starIf]

/-- **Over `ℝ` the structure of the kernels is every lawful `TensorRingOps`**, field by field: the methods of
the kernels compute what the `Vector` specifications say. -/
theorem Internal.tensorRingOpsOfKernelsW_real_eq (wide : Bool) [inst : TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ] : (tensorRingOpsOfKernelsW wide : TensorRingOps Rs ℝ) = inst := by
  have hstar : ∀ x : ℝ, star x = x := fun _ => rfl
  refine TensorRingOps.Internal.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap
    exact sumD_eq_tensorSum _ (Internal.reduceGroups_pos _) xs xmap
  · funext r m n shape a xs xmap ys ymap hymap
    exact (Ops.Lemmas.axpyD_eq a xs xmap ys ymap hymap).trans (axpyR_eq_tensorAxpy_real a xs xmap ys ymap hymap)
  · funext r n shape a data srcMap dstMap hdst h
    exact (Ops.Lemmas.axpySelfD_eq a data srcMap dstMap hdst h).trans
      (axpySelfR_eq_tensorAxpySelf a data srcMap dstMap hdst h)
  · funext r n shape a xs xmap hxmap
    exact (Ops.Lemmas.scalD_eq a xs xmap hxmap).trans (scalR_eq_tensorScal a xs xmap hxmap)
  · funext r m n shape xs xmap ys ymap
    exact dotD_eq_tensorDot hstar _ (Internal.reduceGroups_pos _) xs xmap ys ymap
  · funext r m n shape xs xmap ys ymap hymap
    exact (Ops.Lemmas.mulD_eq xs xmap ys ymap hymap).trans (mulR_eq_tensorMul xs xmap ys ymap hymap)
  · funext an xn yn ra rc rows cols conjA alpha beta A amap x xmap y ymap hymap
    exact (Ops.Lemmas.gemvD_eq alpha beta A amap x xmap y ymap hymap (zeros _)).trans
      ((gemvR_eq_tensorGemv alpha beta A amap x xmap y ymap hymap _).trans
      (TensorRingOps.tensorGemv_conj_eq hstar conjA alpha beta A amap x xmap y ymap hymap).symm)
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact (Ops.Lemmas.gerDE_eq alpha x xmap y ymap A amap hamap).trans
      (gerR_eq_tensorGer alpha x xmap y ymap A amap hamap)
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact (Ops.Lemmas.gemmD_eq alpha beta A amap B bmap C cmap hcmap (zeros _) wide).trans
      ((gemmR_eq_tensorGemm alpha beta A amap B bmap C cmap hcmap _).trans
      (TensorRingOps.tensorGemm_conj_eq hstar conjA conjB alpha beta A amap B bmap C cmap hcmap).symm)
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact (Ops.Lemmas.gemvNewD_eq alpha A amap x xmap (zeros _)).trans
      (Ops.Internal.gemvNewR_eq_tensorGemvNew conjA alpha A amap x xmap _)
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap
    exact (Ops.Lemmas.gemmNewD_eq alpha A amap B bmap (zeros _) wide).trans <|
      (gemmNew_eq alpha A amap B bmap _).trans ((gemmNewR_eq_tensorGemmNew alpha A amap B bmap).trans
      (TensorRingOps.tensorGemmNew_conj_eq hstar conjA conjB alpha A amap B bmap).symm)

/-- **Over `ℝ` the structure of the kernels satisfies `LawfulTensorRingOps`**, on every storage that has a lawful
`TensorRingOps` (it is that structure). -/
theorem Internal.lawfulTensorRingOpsW_real (wide : Bool) [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    @LawfulTensorRingOps Rs ℝ _ _ _ _ (tensorRingOpsOfKernelsW wide) := by
  rw [Internal.tensorRingOpsOfKernelsW_real_eq]
  infer_instance

/-- **Over `ℝ` the structure of the kernels is every lawful `TensorRingOps`** (the tiles for 4 bytes). -/
theorem Internal.tensorRingOpsOfKernels_real_eq [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    (tensorRingOpsOfKernels : TensorRingOps Rs ℝ) = inst :=
  Internal.tensorRingOpsOfKernelsW_real_eq false

/-- **Over `ℝ` the structure of the kernels satisfies `LawfulTensorRingOps`** (the tiles for 4 bytes). -/
theorem Internal.lawfulTensorRingOps_real [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    @LawfulTensorRingOps Rs ℝ _ _ _ _ tensorRingOpsOfKernels :=
  Internal.lawfulTensorRingOpsW_real false

end NumLean.KernelLang
