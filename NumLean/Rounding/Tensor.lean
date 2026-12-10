/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Internal.Products
public import NumLean.Rounding.Internal.Norm
public import NumLean.Mathlib.LinearAlgebra.Matrix.EntrywiseOrder

@[expose] public section

/-!
# Error bounds of the tensor kernels over float scalars

The bounds of `Tensor.dot`, the matrix-vector product `A *ᵥ x`, the matrix product `A *ᵥ B`, the
squared norm `rnormSq` and the norm `rnorm`, for a tensor of float scalars `R` whose kernels satisfy `LawfulRoundingTensorRingOps`
(`LawfulRoundingComplexTensorRingOps` for complex scalars). They are stated against the exact
real images `x.toRealVec` and `A.toRealMatrix` (`Tensor/Algebra/ToRn.lean`), the entrywise
exact values `toReal` as an `I → ℝ` and a `Matrix I J ℝ` indexed by the tensor's own index types, so
that the exact Mathlib specifications `A.mulVec x` and `A * B` apply, and for `rnormSq` and `rnorm` against
the exact `‖toRn x‖ ^ 2` and `‖toRn x‖` (`‖toCn x‖` over complex scalars).

The statements name their constants with `let`: `N` the summed length, `u := unitRoundoff R`,
`η := underflowBound R`, `γ := Rounding.gamma u (N + 2)` and `ε := Rounding.gemvUnderflow u η N 1`
(the underflow term of the `tensorGemvNew`/`tensorGemmNew` law at `α = 1`, which `matVecMul` and
`matMul` are); `|A|` is the entrywise absolute value (`Matrix.EntrywiseOrder`). The proofs are in
`NumLean/Rounding/Internal/Products.lean` and `Internal/Norm.lean`; the norm forms (sup, Euclidean,
Frobenius) and the backward forms are in `NumLean/Rounding/TensorLemmas.lean`.
-/

namespace NumLean.Tensor

open Tensor IndexType

universe u v

section Dot

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type} {nI : Nat} [IndexType I nI]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingTensorRingOps Rs R]

open Matrix in
/-- Dot product against Mathlib's `dotProduct`:
`|fl(x·y) - x·y| ≤ γ N |x|·|y| + (1 + γ(N-1)) N η`, `N = nI`. -/
theorem Lemmas.dot_error_le [Fintype I] (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    let N := nI
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    let ε := Rounding.loopUnderflow u η N
    |toReal (x.dot y) - x.toRealVec ⬝ᵥ y.toRealVec| ≤
      γ * (|x.toRealVec| ⬝ᵥ |y.toRealVec|) + ε :=
  Internal.Tensor.dot_error_le x y hfin hn

open NumLean.Tensor.Lemmas

end Dot

section MatVecMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Entrywise error of `A *ᵥ x` against Mathlib's `toRealMatrix A *ᵥ toRealVec x`:
`|fl(A x)ᵢ - (A x)ᵢ| ≤ γ(N+2) (|A| |x|)ᵢ + gemvUnderflow u η N 1`, `N = nJ`.
The constant is `γ(N+2)`, not `γN`, because `matVecMul` is `tensorGemvNew` at `α = 1`, whose law
(`tensorGemvNew_error_le`) keeps the `γ(N+2)` of the general `tensorGemv` law. -/
theorem Lemmas.matVecMul_error_le [Fintype J] (A : Tensor R (I × J)) (x : Tensor R J)
    (i : I) (hfin : ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    |(A *ᵥ x).toRealVec i - (A.toRealMatrix *ᵥ x.toRealVec) i| ≤
      γ * (|A.toRealMatrix| *ᵥ |x.toRealVec|) i + ε :=
  Internal.Tensor.matVecMul_error_le A x i hfin hn

end MatVecMul

section MatMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J L : Type} {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Entrywise error of `A *ᵥ B` against Mathlib's `toRealMatrix A * toRealMatrix B`:
`|fl(A B)ᵢₖ - (A B)ᵢₖ| ≤ γ(N+2) (|A| |B|)ᵢₖ + gemvUnderflow u η N 1`, `N = nJ`.
`matMul` is `tensorGemmNew` at `α = 1`, whose law (`tensorGemmNew_error_le`) keeps the `γ(N+2)` of
the general `tensorGemm` law. -/
theorem Lemmas.matMul_error_le [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (J × L))
    (i : I) (k : L)
    (hfin : ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    |(A *ᵥ B).toRealMatrix i k - (A.toRealMatrix * B.toRealMatrix) i k| ≤
      γ * (|A.toRealMatrix| * |B.toRealMatrix|) i k + ε :=
  Internal.Tensor.matMul_error_le A B i k hfin hn

end MatMul

section Real

variable {X : Type u} {I : Type v} {Ks : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks R] [HasDefaultFlatRepr R Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [ToReal R] [TensorRingOps Ks R] [LawfulRoundingROps R]
  [LawfulRoundingTensorRingOps Ks R]


omit [LawfulRoundingROps R] in
/-- **Error of `rnormSq`**, against the exact squared norm `‖toRn x‖ ^ 2` of the `N = nI * nX`
scalar components: with `u = unitRoundoff R`, `η = underflowBound R` and `γ = γ_N`,
`|rnormSq x - ‖x‖²| ≤ γ ‖x‖² + loopUnderflow u η N`. It is the law of the `dot` kernel at `x · x`. -/
theorem Lemmas.rnormSq_error_le (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnormSq x : R))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX)) :
    let N := nI * nX
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    |toReal (RNorm.rnormSq x : R) - ‖toRn x‖ ^ 2| ≤
      γ * ‖toRn x‖ ^ 2 + Rounding.loopUnderflow u η N :=
  Internal.Tensor.rnormSq_error_le x hfin hn

/-- **Error of `rnorm`**, against the exact norm `‖toRn x‖` of the
`N = nI * nX` scalar components: with `u = unitRoundoff R`, `η = underflowBound R`, `γ = γ_N` and
`D = 2 * Rounding.loopUnderflow u η N` (`= 2 (1 + γ_{N-1}) N η`),
`|rnorm x - ‖x‖| ≤ ((1 + u)(1 + 2 γ) - 1) ‖x‖ + (1 + u) √D + η`. -/
theorem Lemmas.rnorm_error_le (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnorm x : R))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX)) :
    let N := nI * nX
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    let D := 2 * Rounding.loopUnderflow u η N
    |toReal (RNorm.rnorm x : R) - ‖toRn x‖| ≤
      ((1 + u) * (1 + 2 * γ) - 1) * ‖toRn x‖ + (1 + u) * Real.sqrt D + η :=
  Internal.Tensor.rnorm_error_le x hfin hn

end Real

section Complex

variable {X : Type u} {I : Type v} {Ks : Type} {K : Type} {R : Type} {nX nI : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasDefaultFlatRepr K Ks] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps R] [RCOps R K] [ToReal R] [TensorRingOps Ks K] [LawfulRoundingROps R]
  [LawfulRoundingComplexTensorRingOps Ks K]


omit [LawfulRoundingROps R] in
/-- **Error of `rnormSq` over complex scalars**, against `‖toCn x‖ ^ 2`: with
`γ' = √2 γ_{N+1}`, `|rnormSq x - ‖x‖²| ≤ γ' ‖x‖² + cdotAbsErr R N`. The finiteness of the imaginary
part of `x.dot x` is a separate hypothesis `hfin_im`, as in `rnorm_error_le_complex`. -/
theorem Lemmas.rnormSq_error_le_complex (x : Tensor X I)
    (hfin : ROps.IsFinite (RNorm.rnormSq x : R))
    (hfin_im : ROps.IsFinite (RCOps.im (x.dot x : K)))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX + 2)) :
    let N := nI * nX
    let γ' := Real.sqrt 2 * Rounding.gamma (unitRoundoff R) (N + 1)
    |toReal (RNorm.rnormSq x : R) - ‖toCn x‖ ^ 2| ≤ γ' * ‖toCn x‖ ^ 2 + cdotAbsErr R N :=
  Internal.Tensor.rnormSq_error_le_complex x hfin hfin_im hn

/-- **Error of `rnorm` over complex scalars**, against `‖toCn x‖`: with `γ' = √2 γ_{N+1}`,
`D = 2 cdotAbsErr R N`, `u = unitRoundoff R` and `η = underflowBound R`,
`|rnorm x - ‖x‖| ≤ ((1 + u)(1 + 2 γ') - 1) ‖x‖ + (1 + u) √D + η`.

The finiteness of `rnorm x` only gives that of the real part of `x.dot x`; the imaginary part
enters the norm of the complex error of the dot product, so its finiteness is a separate
hypothesis `hfin_im`. -/
theorem Lemmas.rnorm_error_le_complex (x : Tensor X I) (hfin : ROps.IsFinite (RNorm.rnorm x : R))
    (hfin_im : ROps.IsFinite (RCOps.im (x.dot x : K)))
    (hn : Rounding.GammaValid (unitRoundoff R) (nI * nX + 2)) :
    let N := nI * nX
    let u := unitRoundoff R
    let η := underflowBound R
    let γ' := Real.sqrt 2 * Rounding.gamma u (N + 1)
    let D := 2 * cdotAbsErr R N
    |toReal (RNorm.rnorm x : R) - ‖toCn x‖| ≤
      ((1 + u) * (1 + 2 * γ') - 1) * ‖toCn x‖ + (1 + u) * Real.sqrt D + η :=
  Internal.Tensor.rnorm_error_le_complex x hfin hfin_im hn

end Complex

end NumLean.Tensor
