module

public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.GemvLemmas
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.UpdateLemmas
public import NumLean.Kernel.Ring.Internal.AddZeroExact
public import NumLean.Kernel.Ring.Internal.RoundingD

/-!
# The structure of the kernels satisfies `LawfulRoundingTensorRingOps`

`Internal.lawfulRoundingTensorRingOps`: every field of `LawfulRoundingTensorRingOps Rs R`, for the structure
`tensorRingOpsOfKernels wide`, from the bound of the operation of `NumLean/Kernel/Ops/` the method is: the bound of
its reference form (`Ring/Internal/Rounding.lean`, `Ring/Internal/RoundingReduce.lean`,
`Ring/Internal/RoundingD.lean`) through the equality of the operation with it (`Ops.Internal.scal_eq`, …), for a
real scalar with `LawfulRoundingROps` where adding a zero is exact (`AddZeroExact`).
-/

@[expose] public section

namespace NumLean.KernelLang.Internal

open NumLean.Tensor NumLean.KernelLang.Ops NumLean.KernelLang.Ops.Internal

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] [ToReal R] [LawfulRoundingROps R]

/-- **The rounding laws of the tensor algebra by kernels**, as the class states them, for a real scalar with
`LawfulRoundingROps` where adding a zero is exact, and either width of the tiles. -/
theorem lawfulRoundingTensorRingOps (wide : Bool) (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsOfKernels wide) :=
  letI : TensorRingOps Rs R := tensorRingOpsOfKernels wide
  { tensorSum_error_le := fun xs xmap => sumByLanes_error_le h0 _ (reduceGroups_pos _) xs xmap
    tensorDot_error_le := fun xs xmap ys ymap => dotByLanes_error_le h0 _ (reduceGroups_pos _) xs xmap ys ymap
    tensorScal_error_le := fun a xs xmap hxmap i => by
      have h1 := scalRef_error_le a xs xmap hxmap i
      rw [← scal_eq a xs xmap hxmap] at h1
      exact h1
    tensorMul_error_le := fun xs xmap ys ymap hymap i => by
      have h1 := mulRef_error_le xs xmap ys ymap hymap i
      rw [← mul_eq xs xmap ys ymap hymap] at h1
      exact h1
    tensorAxpy_error_le := fun a xs xmap ys ymap hymap i => by
      have h1 := axpyRef_error_le a xs xmap ys ymap hymap i
      rw [← axpy_eq a xs xmap ys ymap hymap] at h1
      exact h1
    tensorAxpySelf_error_le := fun a data srcMap dstMap hdst h i => by
      have h1 := axpySelfRef_error_le a data srcMap dstMap hdst i
      rw [← axpySelf_eq a data srcMap dstMap hdst h] at h1
      exact h1
    tensorGer_error_le := fun alpha x xmap y ymap A amap hamap i j => by
      have h1 := gerGathered_error_le alpha x xmap y ymap A amap hamap i j
      rw [← Ops.Lemmas.gerByEntry_eq alpha x xmap y ymap A amap hamap] at h1
      exact h1
    tensorGemv_error_le := fun _ alpha beta A amap x xmap y ymap hymap i => by
      have h1 := gemvRef_error_le h0 alpha beta A amap x xmap y ymap hymap (Tensor.replicate 0) i
      rw [← gemvByLanes_eq alpha beta A amap x xmap y ymap hymap (Tensor.replicate 0)] at h1
      exact h1
    tensorGemm_error_le := fun _ _ alpha beta A amap B bmap C cmap hcmap b i j => by
      have h1 := gemmRef_error_le alpha beta A amap B bmap C cmap hcmap b i j
      rw [← gemm_eq alpha beta A amap B bmap C cmap hcmap wide] at h1
      exact h1
    tensorGemvNew_error_le := fun _ alpha A amap x xmap i => by
      have h1 := gemvNewRef_error_le h0 alpha A amap x xmap (Tensor.replicate 0) i
      rw [← gemvNewByLanes_eq alpha A amap x xmap (Tensor.replicate 0)] at h1
      exact h1
    tensorGemmNew_error_le := fun _ _ alpha A amap B bmap b i j => by
      have h1 := gemmNewRef_error_le alpha A amap B bmap b i j
      rw [← gemmNew_eq alpha A amap B bmap wide] at h1
      exact h1 }

end NumLean.KernelLang.Internal
