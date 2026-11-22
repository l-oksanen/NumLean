module

public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.GemmLemmas
public import NumLean.Kernel.Ops.GemvLemmas
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.ReduceLemmas
public import NumLean.Kernel.Ops.UpdateLemmas
public import NumLean.Kernel.Ring.TensorRingOps
public import NumLean.Kernel.Ring.ReduceBound
public import NumLean.Kernel.Ring.Internal.Lawful
public import NumLean.Rounding.ScalarInstances
public import NumLean.Scalar.Real

/-!
# `TensorRingOps` from the kernels: the laws

The theorems about `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`), in the namespace `KernelLang.Lemmas`;
the proofs of the rounding laws are in `Ring/Internal/`.

## Exact models

* `tensorRingOpsOfKernels_real_eq`: **over `ℝ` the structure is equal to every `TensorRingOps Rs ℝ` that
  satisfies `LawfulTensorRingOps`**, for either width of the tiles (field by field, from the theorems
  `…_eq_tensor…` of `NumLean/Kernel/Ops/*Lemmas.lean`, which are stated over `ℝ`);
* `lawfulTensorRingOps_real`: hence it satisfies `LawfulTensorRingOps` there.

On floats the kernels fuse and reorder, and `LawfulTensorRingOps` does not hold.

## Rounding

* `lawfulRoundingTensorRingOps`: **`LawfulRoundingTensorRingOps Rs R` for the structure**, every field as the
  class states it, for either width of the tiles and every `KernelOps` (the interpreter, a backend), for a real
  scalar with `LawfulRoundingROps R` and `AddZeroExact R`;
* `addZeroExact_of_ieeeBinary`, `addZeroExact_of_unitRoundoff_eq_zero`: the hypothesis holds for IEEE floats
  (`Float32`, `Float64`) and for exact models.

The hypothesis `AddZeroExact R` (a finite sum with an operand of value `0` has the value of the other operand) is
needed by four fields, `tensorSum`, `tensorDot`, `tensorGemv`, `tensorGemvNew`: their kernels add `2 ^ 8` lane sums
per group by a halving tree whatever the number of entries, so with few entries a value goes through more
additions than the `N - 1` the bounds of the class count; the additions beyond are additions of a zero. In
`LawfulRoundingROps` only `0 + a` with the literal `0` is exact. The other seven fields need `LawfulRoundingROps`
only.

The bounds field by field (namespace `Ops.Internal`, `Ring/Internal/Rounding.lean`,
`Ring/Internal/RoundingReduce.lean`, `Ring/Internal/RoundingD.lean`), each with the statement of the field of the
class: on the reference form of the operation of `NumLean/Kernel/Ops/`, carried to the operation by their
equality (`Ops.Internal.scal_eq`, `mul_eq`, `axpy_eq`, `axpySelf_eq`, `gemvByLanes_eq`, `gemvNewByLanes_eq`,
`gemm_eq`, `gemmNew_eq`, `Ops.Lemmas.gerByEntry_eq`):

| field | theorem | the entry the kernel stores | hypotheses |
|---|---|---|---|
| `tensorScal_error_le` | `scalRef_error_le` | `a * x` | `LawfulRoundingROps` |
| `tensorMul_error_le` | `mulRef_error_le` | `y * x` | `LawfulRoundingROps` |
| `tensorAxpy_error_le` | `axpyRef_error_le` | `fma a x y` | `LawfulRoundingROps` |
| `tensorAxpySelf_error_le` | `axpySelfRef_error_le` | `fma a x y` | `LawfulRoundingROps` |
| `tensorGer_error_le` | `gerGathered_error_le` | `fma (α * x) y A` | `LawfulRoundingROps` |
| `tensorGemm_error_le` | `gemmRef_error_le` | `α * fmaSum` or `fma β c (α * fmaSum)` | `LawfulRoundingROps` |
| `tensorGemmNew_error_le` | `gemmNewRef_error_le` | `α * fmaSum` | `LawfulRoundingROps` |
| `tensorSum_error_le` | `sumByLanes_error_le` (`sumRef_error_le`, `sumPartialsRef_one_error_le`) | lanes `acc + x`, the tree, one or two launches | and `AddZeroExact` |
| `tensorDot_error_le` | `dotByLanes_error_le` (`dotRef_error_le`, `dotPartialsRef_one_error_le`) | lanes `fma x y acc`, the tree, one or two launches | and `AddZeroExact` |
| `tensorGemv_error_le` | `gemvRef_error_le` | `α * row` or `fma β y (α * row)`, `row` the tree of fused lanes | and `AddZeroExact` |
| `tensorGemvNew_error_le` | `gemvNewRef_error_le` | `α * row` | and `AddZeroExact` |

`sumRef_error_le` and `dotRef_error_le` hold for every number of groups `G > 0`. Behind the last four:
`Reduce.Internal.SumBound.add`, `DotBound.add` (an addition keeps the invariant of a padded sum),
`Reduce.Internal.tree_bound_sum`, `lanes_tree_bound`, `groups_bound` (the tree, the lanes, the two launches),
`Ops.Internal.gemvRowsRef_dotBound` (a row of `gemvRowsRef`).
-/

@[expose] public section

namespace NumLean.KernelLang.Lemmas

open NumLean.Tensor NumLean.KernelLang.Ops.Lemmas

/-- The number of groups of the reductions is positive. -/
theorem reduceGroups_pos (n : Nat) : 0 < reduceGroups n := Internal.reduceGroups_pos n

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
    exact gemvByLanes_eq_tensorGemv conjA alpha beta A amap x xmap y ymap hymap
  · funext an xn yn rr rc rows cols alpha x xmap y ymap A amap hamap
    exact gerByEntry_eq_tensorGer alpha x xmap y ymap A amap hamap
  · funext an bn cn rb ri rj rk bs is js ks conjA conjB alpha beta A amap B bmap C cmap hcmap
    exact (gemm_eq_tensorGemm alpha beta A amap B bmap C cmap hcmap wide).trans
      (TensorRingOps.tensorGemm_conj_eq hstar conjA conjB alpha beta A amap B bmap C cmap hcmap).symm
  · funext an xn ra rc rows cols conjA alpha A amap x xmap
    exact gemvNewByLanes_eq_tensorGemvNew conjA alpha A amap x xmap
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

/-- **Adding a zero is exact on IEEE floats** (`Float32`, `Float64`). -/
theorem addZeroExact_of_ieeeBinary {F : Type} [ROps F] [IEEEBinary F] : AddZeroExact F :=
  Internal.addZeroExact_of_ieeeBinary

/-- **Adding a zero is exact where every addition is**: a scalar with unit roundoff `0` (the exact models). -/
theorem addZeroExact_of_unitRoundoff_eq_zero {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R]
    (hu : unitRoundoff R = 0) : AddZeroExact R :=
  Internal.addZeroExact_of_unitRoundoff_eq_zero hu

/-- **The rounding laws of the tensor algebra by kernels**: `LawfulRoundingTensorRingOps Rs R` for the structure
`tensorRingOpsOfKernels wide`, every field as the class states it, for either width of the tiles and every
`KernelOps` (the interpreter, a backend), for a real scalar with `LawfulRoundingROps` where adding a zero is exact
(`addZeroExact_of_ieeeBinary` for `Float32` and `Float64`). -/
theorem lawfulRoundingTensorRingOps {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] [ToReal R]
    [LawfulRoundingROps R] (wide : Bool := false) (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsOfKernels wide) :=
  Internal.lawfulRoundingTensorRingOps wide h0

end NumLean.KernelLang.Lemmas
