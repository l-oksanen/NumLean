module

public import NumLean.Kernel.Ring.TensorRingOps
public import NumLean.Kernel.Ring.ReduceBound
public import NumLean.Kernel.Ring.Internal.Exact
public import NumLean.Kernel.Ring.Internal.Lawful
public import NumLean.Rounding.ScalarInstances

/-!
# `TensorRingOps` from the kernels: the laws

The theorems about `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`), in the namespace `KernelLang.Lemmas`;
the proofs are in `Ring/Internal/`.

## Exact models

* `tensorRingOpsOfKernels_real_eq`: **over `ℝ` the structure is equal to every `TensorRingOps Rs ℝ` that
  satisfies `LawfulTensorRingOps`** (field by field, from the theorems `…_eq_tensor…` of `NumLean/Kernel/Ops/`,
  which are stated over `ℝ`);
* `lawfulTensorRingOps_real`: hence it satisfies `LawfulTensorRingOps` there.

On floats the kernels fuse and reorder, and `LawfulTensorRingOps` does not hold.

## Rounding

* `lawfulRoundingTensorRingOps`: **`LawfulRoundingTensorRingOps Rs R` for the structure**, every field as the
  class states it, for a real scalar with `LawfulRoundingROps R` and `AddZeroExact R`;
* `addZeroExact_of_ieeeBinary`, `addZeroExact_of_unitRoundoff_eq_zero`: the hypothesis holds for IEEE floats and
  for exact models;
* `lawfulRoundingTensorRingOps_float64`, `lawfulRoundingTensorRingOps_float32`: the class for `Float64` on
  `Buffer Float64` and `Float32` on `Buffer Float32`, for every `KernelOps` of them (the interpreter, a backend).

The hypothesis `AddZeroExact R` (a finite sum with an operand of value `0` has the value of the other operand) is
needed by four fields, `tensorSum`, `tensorDot`, `tensorGemv`, `tensorGemvNew`: their kernels add `2 ^ 8` lane sums
per group by a halving tree whatever the number of entries, so with few entries a value goes through more
additions than the `N - 1` the bounds of the class count; the additions beyond are additions of a zero. In
`LawfulRoundingROps` only `0 + a` with the literal `0` is exact. The other seven fields need `LawfulRoundingROps`
only.

The bounds field by field, on the operations of `NumLean/Kernel/Ops/` (namespace `Ops.Internal`,
`Ring/Internal/Rounding.lean` and `Ring/Internal/RoundingReduce.lean`), each with the statement of the field of
the class:

| field | theorem | the entry the kernel stores | hypotheses |
|---|---|---|---|
| `tensorScal_error_le` | `scalR_error_le` | `a * x` | `LawfulRoundingROps` |
| `tensorMul_error_le` | `mulR_error_le` | `y * x` | `LawfulRoundingROps` |
| `tensorAxpy_error_le` | `axpyR_error_le` | `fma a x y` | `LawfulRoundingROps` |
| `tensorAxpySelf_error_le` | `axpySelfR_error_le` | `fma a x y` | `LawfulRoundingROps` |
| `tensorGer_error_le` | `gerR_error_le` | `fma (α * x) y A` | `LawfulRoundingROps` |
| `tensorGemm_error_le` | `gemmR_error_le` | `α * fmaSum` or `fma β c (α * fmaSum)` | `LawfulRoundingROps` |
| `tensorGemmNew_error_le` | `gemmNew_error_le`, `gemmNewR_error_le` | `α * fmaSum` | `LawfulRoundingROps` |
| `tensorSum_error_le` | `sumR_error_le` | lanes `acc + x`, the tree, two launches | and `AddZeroExact` |
| `tensorDot_error_le` | `dotR_error_le` | lanes `fma x y acc`, the tree, two launches | and `AddZeroExact` |
| `tensorGemv_error_le` | `gemvR_error_le` | `α * row` or `fma β y (α * row)`, `row` the tree of fused lanes | and `AddZeroExact` |
| `tensorGemvNew_error_le` | `gemvNewR_error_le` | `α * row` | and `AddZeroExact` |

`sumR_error_le` and `dotR_error_le` hold for every number of groups `G > 0`. Behind the last four:
`Reduce.Internal.SumBound.add`, `DotBound.add` (an addition keeps the invariant of a padded sum),
`Reduce.Internal.tree_bound_sum`, `lanes_tree_bound`, `groups_bound` (the tree, the lanes, the two launches),
`Ops.Internal.gemvRows_dotBound` (a row of `gemvRows`).
-/

@[expose] public section

namespace NumLean.KernelLang.Lemmas

open NumLean.Tensor

/-- The number of groups of the reductions is positive. -/
theorem reduceGroups_pos (n : Nat) : 0 < reduceGroups n := Internal.reduceGroups_pos n

section Real

variable {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [HasDefaultFlatRepr ℝ Rs]
  [ArrayType Rs ℝ] [KernelOps ℝ]

/-- **Over `ℝ` the structure of the kernels is every lawful `TensorRingOps`**: equal to it, field by field. -/
theorem tensorRingOpsOfKernels_real_eq [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    (tensorRingOpsOfKernels : TensorRingOps Rs ℝ) = inst :=
  Internal.tensorRingOpsOfKernels_real_eq

/-- **Over `ℝ` the structure of the kernels satisfies `LawfulTensorRingOps`**, on every storage that has a lawful
`TensorRingOps`. -/
theorem lawfulTensorRingOps_real [TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    @LawfulTensorRingOps Rs ℝ _ _ _ _ tensorRingOpsOfKernels :=
  Internal.lawfulTensorRingOps_real

/-- **Over `ℝ` the structure of the kernels, for either width of the tiles, is every lawful `TensorRingOps`.** -/
theorem tensorRingOpsOfKernelsW_real_eq (wide : Bool) [inst : TensorRingOps Rs ℝ] [LawfulTensorRingOps Rs ℝ] :
    (tensorRingOpsOfKernelsW wide : TensorRingOps Rs ℝ) = inst :=
  Internal.tensorRingOpsOfKernelsW_real_eq wide

end Real

/-- **Adding a zero is exact on IEEE floats** (`Float32`, `Float64`). -/
theorem addZeroExact_of_ieeeBinary {F : Type} [ROps F] [IEEEBinary F] : AddZeroExact F :=
  Internal.addZeroExact_of_ieeeBinary

/-- **Adding a zero is exact where every addition is**: a scalar with unit roundoff `0` (the exact models). -/
theorem addZeroExact_of_unitRoundoff_eq_zero {R : Type} [ROps R] [ToReal R] [LawfulRoundingROps R]
    (hu : unitRoundoff R = 0) : AddZeroExact R :=
  Internal.addZeroExact_of_unitRoundoff_eq_zero hu

/-- **The rounding laws of the tensor algebra by kernels**: `LawfulRoundingTensorRingOps Rs R` for the structure
`tensorRingOpsOfKernels`, every field as the class states it, for a real scalar with `LawfulRoundingROps` where
adding a zero is exact. -/
theorem lawfulRoundingTensorRingOps {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] [ToReal R]
    [LawfulRoundingROps R] (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ tensorRingOpsOfKernels :=
  Internal.lawfulRoundingTensorRingOps h0

/-- **The rounding laws of the tensor algebra by kernels, the tiles of the matrix products for either width**:
`LawfulRoundingTensorRingOps Rs R` for `tensorRingOpsOfKernelsW wide`, every `wide`. -/
theorem lawfulRoundingTensorRingOpsW {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] [ToReal R]
    [LawfulRoundingROps R] (wide : Bool) (h0 : AddZeroExact R) :
    @LawfulRoundingTensorRingOps Rs R _ _ _ _ (tensorRingOpsOfKernelsW wide) :=
  Internal.lawfulRoundingTensorRingOpsW wide h0

/-- **The rounding laws of the tensor algebra by kernels on `Float64`**, for every `KernelOps Float64` (the
interpreter, a backend). -/
theorem lawfulRoundingTensorRingOps_float64 (ops : KernelOps Float64) :
    @LawfulRoundingTensorRingOps (Buffer Float64) Float64 _ _ _ _ (@tensorRingOpsOfKernels Float64 (Buffer Float64) _ _ _ _ _ ops) :=
  Internal.lawfulRoundingTensorRingOps Internal.addZeroExact_of_ieeeBinary

/-- **The rounding laws of the tensor algebra by kernels on `Float32`**, for every `KernelOps Float32` (the
interpreter, a backend). -/
theorem lawfulRoundingTensorRingOps_float32 (ops : KernelOps Float32) :
    @LawfulRoundingTensorRingOps (Buffer Float32) Float32 _ _ _ _ (@tensorRingOpsOfKernels Float32 (Buffer Float32) _ _ _ _ _ ops) :=
  Internal.lawfulRoundingTensorRingOps Internal.addZeroExact_of_ieeeBinary

end NumLean.KernelLang.Lemmas
