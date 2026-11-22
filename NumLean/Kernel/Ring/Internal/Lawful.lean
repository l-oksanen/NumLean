module

public import NumLean.Kernel.Ops.AxpySelfLemmas
public import NumLean.Kernel.Ops.GerRowsLemmas
public import NumLean.Kernel.Ops.GemvDLemmas
public import NumLean.Kernel.Ops.GemmDLemmas
public import NumLean.Kernel.Ops.GerELemmas
public import NumLean.Kernel.Ops.OnceLemmas
public import NumLean.Kernel.Ring.Internal.AddZeroExact
public import NumLean.Kernel.Ring.Internal.RoundingD

/-!
# The structure of the kernels satisfies `LawfulRoundingTensorRingOps`

`Internal.lawfulRoundingTensorRingOps`: every field of `LawfulRoundingTensorRingOps Rs R`, for the structure
`tensorRingOpsOfKernels`, from the bound of the operation of `NumLean/Kernel/Ops/` the method is
(`Ring/Internal/Rounding.lean`, `Ring/Internal/RoundingReduce.lean`), for a real scalar with `LawfulRoundingROps`
where adding a zero is exact (`AddZeroExact`).
-/

@[expose] public section

namespace NumLean.KernelLang.Internal

open NumLean.Tensor NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Internal

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

/-- **The rounding laws of the tensor algebra by kernels**, as the class states them, for a real scalar with
`LawfulRoundingROps` where adding a zero is exact. -/
theorem lawfulRoundingTensorRingOpsW (wide : Bool) (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsOfKernelsW wide) :=
  letI : TensorRingOps Rs R := tensorRingOpsOfKernelsW wide
  { tensorSum_error_le := fun xs xmap => sumD_error_le h0 _ (reduceGroups_pos _) xs xmap
    tensorDot_error_le := fun xs xmap ys ymap => dotD_error_le h0 _ (reduceGroups_pos _) xs xmap ys ymap
    tensorScal_error_le := fun a xs xmap hxmap i => by
      have h1 := scalR_error_le a xs xmap hxmap i
      rw [← Ops.Lemmas.scalD_eq a xs xmap hxmap] at h1
      exact h1
    tensorMul_error_le := fun xs xmap ys ymap hymap i => by
      have h1 := mulR_error_le xs xmap ys ymap hymap i
      rw [← Ops.Lemmas.mulD_eq xs xmap ys ymap hymap] at h1
      exact h1
    tensorAxpy_error_le := fun a xs xmap ys ymap hymap i => by
      have h1 := axpyR_error_le a xs xmap ys ymap hymap i
      rw [← Ops.Lemmas.axpyD_eq a xs xmap ys ymap hymap] at h1
      exact h1
    tensorAxpySelf_error_le := fun a data srcMap dstMap hdst h i => by
      have h1 := axpySelfR_error_le a data srcMap dstMap hdst i
      rw [← Ops.Lemmas.axpySelfD_eq a data srcMap dstMap hdst h] at h1
      exact h1
    tensorGer_error_le := fun alpha x xmap y ymap A amap hamap i j =>
      by
        have h1 := gerR_error_le alpha x xmap y ymap A amap hamap i j
        rw [← Ops.Lemmas.gerDE_eq alpha x xmap y ymap A amap hamap] at h1
        exact h1
    tensorGemv_error_le := fun _ alpha beta A amap x xmap y ymap hymap i => by
      have h1 := gemvR_error_le h0 alpha beta A amap x xmap y ymap hymap (zeros _) i
      rw [← Ops.Lemmas.gemvD_eq alpha beta A amap x xmap y ymap hymap (zeros _)] at h1
      exact h1
    tensorGemm_error_le := fun _ _ alpha beta A amap B bmap C cmap hcmap b i j => by
      have h1 := gemmR_error_le alpha beta A amap B bmap C cmap hcmap (zeros _) b i j
      rw [← Ops.Lemmas.gemmD_eq alpha beta A amap B bmap C cmap hcmap (zeros _) wide] at h1
      exact h1
    tensorGemvNew_error_le := fun _ alpha A amap x xmap i => by
      have h1 := gemvNewR_error_le h0 alpha A amap x xmap (zeros _) i
      rw [← Ops.Lemmas.gemvNewD_eq alpha A amap x xmap (zeros _)] at h1
      exact h1
    tensorGemmNew_error_le := fun _ _ alpha A amap B bmap b i j => by
      have h1 := gemmNew_error_le alpha A amap B bmap (zeros _) b i j
      rw [← Ops.Lemmas.gemmNewD_eq alpha A amap B bmap (zeros _) wide] at h1
      exact h1 }

/-- **The rounding laws of the structure of the kernels** (the tiles for 4 bytes). -/
theorem lawfulRoundingTensorRingOps (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ tensorRingOpsOfKernels :=
  lawfulRoundingTensorRingOpsW false h0

end NumLean.KernelLang.Internal
