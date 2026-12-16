/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.TensorRingOpsLanes

/-!
# The complex kernels as `TensorRingOps`: the laws

The theorems about `Cx.tensorRingOps` and `Cx.tensorRingOpsLanes` (`Complex/TensorRingOps.lean`), in the namespace
`Cx.Lemmas`; the proofs are in `Complex/Internal/TensorRingOps.lean`, `Complex/Internal/TensorRingOpsLanes.lean`,
`Complex/Internal/LanesRounding.lean` and `Complex/Internal/LanesBound.lean`.

## The exact-order structure

* `lawfulTensorRingOps`: **`Cx.tensorRingOps` satisfies every law of `LawfulTensorRingOps`**: each method computes
  its `Vector` specification, for every complex scalar that computes on pairs (`ComplexPairArith`: `Complex64`,
  `Complex32`, `ℂ`), floats included;
* `tensorRingOpsStrips_eq`: the structure by strips (`Cx.tensorRingOpsStrips`) is equal to it;
* `lawfulRoundingComplexTensorRingOps_exact`: hence it satisfies the rounding law (it is NumLean's generic
  instance).

## The structure by lanes: rounding

* `lawfulRoundingComplexTensorRingOpsLanes`: **`LawfulRoundingComplexTensorRingOps Ks K` for the structure**,
  every field as the class states it, for a complex scalar `K` that computes on pairs (`ComplexPairArith R K`)
  with `LawfulRoundingRCOps K` over a real scalar `R` with `LawfulRoundingROps R` and `AddZeroExact R`;
* `lawfulRoundingComplexTensorRingOpsLanes_complex64`, `lawfulRoundingComplexTensorRingOpsLanes_complex32`: the
  class for `Complex64` on `Buffer Complex64` over `Float64` and for `Complex32` on `Buffer Complex32` over
  `Float32`, for every `KernelOps` of the real scalar (the interpreter, a backend).

The hypothesis `AddZeroExact R` (`NumLean/Rounding/Scalar.lean`: a finite sum with an operand of value `0` has
the value of the other operand; IEEE floats and the exact models have it) is needed by the four fields whose kernels add
`2 ^ 8` lane values per group by a halving tree whatever the number of entries: with few entries most lanes are
empty and the tree adds zeros.

The bounds field by field, on the operations (namespace `Ops.Lemmas`, `Complex/Internal/LanesRounding.lean`), each
with the statement of the field of the class:

| field | theorem | what the kernel computes |
|---|---|---|
| `tensorSum_error_le` | `csumByLanes_error_le` | lanes `Cx.add acc x`, the tree, two launches (`Cx.reduce2`) |
| `tensorDot_error_le` | `cdotByLanes_error_le` | lanes `Cx.muladd acc (conj x) y`, the tree, two launches |
| `tensorGemvNew_error_le` | `cgemvNewByLanes_error_le` | `alpha * row`, `row` the tree over the lanes `Cx.muladd acc (op A) x` |
| `tensorGemv_error_le` | `cgemvByLanes_error_le` | `alpha * row`, or `alpha * row + beta * y` |
| `tensorGemm_error_le`, `tensorGemmNew_error_le` | from the exact-order structure, by `cgemmByTiles_eq_cgemm`, `cgemmNewByTiles_eq_cgemmNew` | the left fold of `cgemmK` |
| the same, with `fused` | `cgemmFused_error_le`, `cgemmNewFused_error_le` | four chains of fused multiply-adds per entry (`Cx.fusedDot`) |
| the five updates | from the exact-order structure (`lawfulRoundingComplexTensorRingOps_exact`): the same operations | `caxpy`, `cscal`, `cmul`, `caxpySelf`, `cger` |

`csumByLanes_error_le` and `cdotByLanes_error_le` hold for every number of groups `G > 0`. Behind them: every
part of a lane and of the tree is a real padded reduction (`Cx.Internal.re_tree`, `im_tree`), the invariants
`Reduce.Internal.SumBound` and `Cx.ProdBound` are kept by additions, and the norm follows from the two parts
(`Complex/Internal/LanesBound.lean`).

## The structure by lanes: the exact model

* `tensorRingOpsLanes_complex_eq`: **over `ℂ` the structure (without `fused`) is equal to every
  `TensorRingOps Ks ℂ` that satisfies `LawfulTensorRingOps`**;
* `lawfulTensorRingOpsLanes_complex`: hence it satisfies `LawfulTensorRingOps` there;
* in the namespace `Ops.Internal`: `csumByLanes_eq_tensorSum`, `cdotByLanes_eq_tensorDot`,
  `cgemvNewByLanes_eq_tensorGemvNew`, `cgemvByLanes_eq_tensorGemv`: the operations are NumLean's methods over `ℂ`
  (the rounding bounds with unit roundoff `0`).

On floats the reductions reorder, and `LawfulTensorRingOps` does not hold.
-/

@[expose] public section

namespace NumLean.KernelLang.Cx.Lemmas

open NumLean.Tensor

/-- **The complex kernels satisfy every law of `LawfulTensorRingOps`**: each method computes its `Vector`
specification, for every complex scalar that computes on pairs, floats included. -/
theorem lawfulTensorRingOps {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks]
    [PairStorage R K Rs Ks] [KernelOps R] [ComplexPairArith R K] :
    @LawfulTensorRingOps Ks K _ _ _ _ (tensorRingOps (R := R)) :=
  Internal.lawfulTensorRingOps

/-- **The structure by strips is `Cx.tensorRingOps`**: the same tensors bit for bit, for any strips. -/
theorem tensorRingOpsStrips_eq {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks]
    [PairStorage R K Rs Ks] [KernelOps R] (strips : List Strip) (vstrips : List VStrip) :
    (tensorRingOpsStrips (R := R) strips vstrips : TensorRingOps Ks K) = tensorRingOps (R := R) :=
  Internal.tensorRingOpsStrips_eq strips vstrips

/-- **The exact-order complex kernels satisfy the rounding law**: `LawfulRoundingComplexTensorRingOps Ks K` for
`Cx.tensorRingOps`, which is NumLean's generic instance. -/
theorem lawfulRoundingComplexTensorRingOps_exact {R K Rs Ks : Type} [ROps R] [RCOps R K]
    {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [ArrayType Rs R] [ArrayType Ks K]
    [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks] [KernelOps R] [ToReal R]
    [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K] :
    @LawfulRoundingComplexTensorRingOps Ks K R _ _ _ _ _ (tensorRingOps (R := R)) :=
  Internal.lawfulRoundingComplexTensorRingOps_exact

/-- **The rounding law of the complex kernels by lanes**: `LawfulRoundingComplexTensorRingOps Ks K` for the
structure `Cx.tensorRingOpsLanes`, every field as the class states it, for a complex scalar that computes on
pairs over a real scalar with `LawfulRoundingROps` where adding a zero is exact. -/
theorem lawfulRoundingComplexTensorRingOpsLanes {R K Rs Ks : Type} [ROps R] [RCOps R K]
    {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [ArrayType Rs R] [ArrayType Ks K]
    [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks] [KernelOps R] [ToReal R]
    [LawfulRoundingROps R] [LawfulRoundingRCOps K] [ComplexPairArith R K] (h0 : AddZeroExact R)
    (tune : DeviceTune := {}) (fused : Bool := false) :
    @LawfulRoundingComplexTensorRingOps Ks K R _ _ _ _ _ (tensorRingOpsLanes (R := R) tune fused) :=
  Internal.lawfulRoundingComplexTensorRingOpsLanes h0 tune fused

/-- **The rounding law of the complex kernels by lanes on `Complex64`**, for every `KernelOps Float64` (the
interpreter, a backend). -/
theorem lawfulRoundingComplexTensorRingOpsLanes_complex64 (ops : KernelOps Float64) (tune : DeviceTune := {})
    (fused : Bool := false) :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex64) Complex64 Float64 _ _ _ _ _
      (@tensorRingOpsLanes Float64 Complex64 (Buffer Float64) (Buffer Complex64) _ _ _ _ _ _ _ _ _ ops tune fused) :=
  Internal.lawfulRoundingComplexTensorRingOpsLanes AddZeroExact.of_ieeeBinary tune fused

/-- **The rounding law of the complex kernels by lanes on `Complex32`**, for every `KernelOps Float32` (the
interpreter, a backend). -/
theorem lawfulRoundingComplexTensorRingOpsLanes_complex32 (ops : KernelOps Float32) (tune : DeviceTune := {})
    (fused : Bool := false) :
    @LawfulRoundingComplexTensorRingOps (Buffer Complex32) Complex32 Float32 _ _ _ _ _
      (@tensorRingOpsLanes Float32 Complex32 (Buffer Float32) (Buffer Complex32) _ _ _ _ _ _ _ _ _ ops tune fused) :=
  Internal.lawfulRoundingComplexTensorRingOpsLanes AddZeroExact.of_ieeeBinary tune fused

section Exact

variable {Rs Ks : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps ℝ Rt] [ArrayType Rs ℝ] [ArrayType Ks ℂ]
  [HasDefaultFlatRepr ℝ Rs] [HasDefaultFlatRepr ℂ Ks] [PairStorage ℝ ℂ Rs Ks] [KernelOps ℝ]

/-- **Over `ℂ` the structure of the lane kernels is every lawful `TensorRingOps`**: equal to it, field by field
(without `fused`: the matrix products of `fused` are not stated equal here). -/
theorem tensorRingOpsLanes_complex_eq (tune : DeviceTune := {}) [inst : TensorRingOps Ks ℂ]
    [LawfulTensorRingOps Ks ℂ] : (tensorRingOpsLanes (R := ℝ) tune : TensorRingOps Ks ℂ) = inst :=
  Internal.tensorRingOpsLanes_complex_eq tune

/-- **Over `ℂ` the structure of the lane kernels satisfies `LawfulTensorRingOps`**, on every storage that has a
lawful `TensorRingOps`. -/
theorem lawfulTensorRingOpsLanes_complex (tune : DeviceTune := {}) [inst : TensorRingOps Ks ℂ]
    [L : LawfulTensorRingOps Ks ℂ] : @LawfulTensorRingOps Ks ℂ _ _ _ _ (tensorRingOpsLanes (R := ℝ) tune) :=
  (tensorRingOpsLanes_complex_eq tune (inst := inst)).symm ▸ L

end Exact

end NumLean.KernelLang.Cx.Lemmas
