module

public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.GemvLemmas
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.ReduceLemmas
public import NumLean.Kernel.Ops.UpdateLemmas
public import NumLean.Kernel.Ring.TensorRingOps
public import NumLean.Kernel.Ring.RoundingLemmas
public import NumLean.Rounding.ScalarInstances
public import NumLean.Scalar.Real

/-!
# `TensorRingOps` from the kernels: the laws

The theorems about `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`), in the namespace `KernelLang.Lemmas`.

* `reduceGroups_pos`: the number of groups of the reductions is positive.

## Exact models

* `tensorRingOpsOfKernels_real_eq`: **over `ℝ` the structure is equal to every `TensorRingOps Rs ℝ` that
  satisfies `LawfulTensorRingOps`**, for either width of the tiles (field by field, from the theorems
  `…_eq_tensor…` of `NumLean/Kernel/Ops/*Lemmas.lean`, which are stated over `ℝ`);
* `lawfulTensorRingOps_real`: hence it satisfies `LawfulTensorRingOps` there.

On floats the kernels fuse and reorder, and `LawfulTensorRingOps` does not hold.

## Rounding

* `lawfulRoundingTensorRingOps`: **`LawfulRoundingTensorRingOps Rs R` for the structure**, every field as the
  class states it, for either width of the tiles and every `KernelOps` (the interpreter, a backend), for a real
  scalar with `LawfulRoundingROps R` and `AddZeroExact R` (`NumLean/Rounding/Scalar.lean`; it holds for IEEE
  floats, `AddZeroExact.of_ieeeBinary`, and for exact models, `AddZeroExact.of_unitRoundoff_eq_zero`).

Every field is the bound of the operation the method is (`Ring/RoundingLemmas.lean`, namespace `Ops.Lemmas`):
`sumByLanes_error_le`, `dotByLanes_error_le` (with `reduceGroups_pos`), `scal_error_le`, `mul_error_le`,
`axpy_error_le`, `axpySelf_error_le`, `gerByEntry_error_le`, `gemvByLanes_error_le`, `gemm_error_le`,
`gemvNewByLanes_error_le`, `gemmNew_error_le`.

The hypothesis `AddZeroExact R` (a finite sum with an operand of value `0` has the value of the other operand) is
needed by four fields, `tensorSum`, `tensorDot`, `tensorGemv`, `tensorGemvNew`: their kernels add `2 ^ 8` lane sums
per group by a halving tree whatever the number of entries, so with few entries a value goes through more
additions than the `N - 1` the bounds of the class count; the additions beyond are additions of a zero. In
`LawfulRoundingROps` only `0 + a` with the literal `0` is exact. The other seven fields need `LawfulRoundingROps`
only.
-/

@[expose] public section

namespace NumLean.KernelLang.Lemmas

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

/-- The number of groups of the reductions is positive. -/
theorem reduceGroups_pos (n : Nat) (one : Nat := 2 ^ 15) : 0 < reduceGroups n one := by
  unfold reduceGroups
  split
  · exact Nat.one_pos
  · exact Nat.lt_min.mpr ⟨by decide, Nat.lt_of_lt_of_le (by decide) (Nat.le_max_left _ _)⟩

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ` the structure of the kernels is every lawful `TensorRingOps`**, for either width of the tiles:
equal to it, field by field (the methods of the kernels compute what the `Vector` specifications say). -/
theorem tensorRingOpsOfKernels_real_eq (wide : Bool := false) [inst : TensorRingOps Rs ℝ]
    [LawfulTensorRingOps Rs ℝ] : (tensorRingOpsOfKernels wide : TensorRingOps Rs ℝ) = inst := by
  have hstar : ∀ x : ℝ, star x = x := fun _ => rfl
  refine TensorRingOps.Lemmas.ext _ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · funext r n shape xs xmap; exact sumByLanes_eq_tensorSum _ (reduceGroups_pos _) xs xmap
  · funext r m n shape a xs xmap ys ymap hymap; exact axpy_eq_tensorAxpy_real a xs xmap ys ymap hymap
  · funext r n shape a data srcMap dstMap hdst h; exact axpySelf_eq_tensorAxpySelf a data srcMap dstMap hdst h
  · funext r n shape a xs xmap hxmap; exact scal_eq_tensorScal a xs xmap hxmap
  · funext r m n shape xs xmap ys ymap; exact dotByLanes_eq_tensorDot hstar _ (reduceGroups_pos _) xs xmap ys ymap
  · funext r m n shape xs xmap ys ymap hymap; exact mul_eq_tensorMul xs xmap ys ymap hymap
  · funext an xn yn ra rc rows cols conjA alpha beta A amap x xmap y ymap hymap
    exact gemvByLanes_eq_tensorGemv conjA alpha beta A amap x xmap y ymap hymap wide
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact gerByEntry_eq_tensorGer alpha x xmap y ymap A amap hamap
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact (gemm_eq_tensorGemm alpha beta A amap B bmap C cmap hcmap wide).trans
      (TensorRingOps.tensorGemm_conj_eq hstar conjA conjB alpha beta A amap B bmap C cmap hcmap).symm
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact gemvNewByLanes_eq_tensorGemvNew conjA alpha A amap x xmap wide
  · funext an bn rb ri rj rk bs is js ks conjA conjB alpha A amap B bmap
    exact (gemmNew_eq_tensorGemmNew alpha A amap B bmap wide).trans
      (TensorRingOps.tensorGemmNew_conj_eq hstar conjA conjB alpha A amap B bmap).symm

/-- **Over `ℝ` the structure of the kernels satisfies `LawfulTensorRingOps`**, for either width of the tiles, on
every storage that has a lawful `TensorRingOps` (it is that structure). -/
theorem lawfulTensorRingOps_real (wide : Bool := false) [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    @LawfulTensorRingOps Rs ℝ _ _ _ _ (tensorRingOpsOfKernels wide) := by
  rw [tensorRingOpsOfKernels_real_eq wide]
  infer_instance

end Real

/-- **The rounding laws of the tensor algebra by kernels**: `LawfulRoundingTensorRingOps Rs R` for the structure
`tensorRingOpsOfKernels wide`, every field as the class states it, for either width of the tiles and every
`KernelOps` (the interpreter, a backend), for a real scalar with `LawfulRoundingROps` where adding a zero is exact
(`AddZeroExact.of_ieeeBinary` for `Float32` and `Float64`). -/
theorem lawfulRoundingTensorRingOps {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] [ToReal R]
    [LawfulRoundingROps R] (wide : Bool := false) (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsOfKernels wide) :=
  letI : TensorRingOps Rs R := tensorRingOpsOfKernels wide
  { tensorSum_error_le := fun xs xmap => sumByLanes_error_le h0 _ (reduceGroups_pos _) xs xmap
    tensorDot_error_le := fun xs xmap ys ymap => dotByLanes_error_le h0 _ (reduceGroups_pos _) xs xmap ys ymap
    tensorScal_error_le := scal_error_le
    tensorMul_error_le := mul_error_le
    tensorAxpy_error_le := axpy_error_le
    tensorAxpySelf_error_le := axpySelf_error_le
    tensorGer_error_le := gerByEntry_error_le
    tensorGemv_error_le := fun _ alpha beta A amap x xmap y ymap hy =>
      gemvByLanes_error_le h0 alpha beta A amap x xmap y ymap hy wide
    tensorGemm_error_le := fun _ _ alpha beta A amap B bmap C cmap hcmap =>
      gemm_error_le alpha beta A amap B bmap C cmap hcmap wide
    tensorGemvNew_error_le := fun _ alpha A amap x xmap => gemvNewByLanes_error_le h0 alpha A amap x xmap wide
    tensorGemmNew_error_le := fun _ _ alpha A amap B bmap => gemmNew_error_le alpha A amap B bmap wide }

end NumLean.KernelLang.Lemmas
