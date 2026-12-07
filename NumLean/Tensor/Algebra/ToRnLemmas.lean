/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Tensor.Algebra.ToRn
public import NumLean.Scalar.RCOpsLemmas

/-!
# Lemmas of the real image of a tensor

The theorems about `Tensor/Algebra/ToRn.lean`, in the namespace `NumLean.Tensor.Lemmas`: the
coordinates `toRn_apply`, `toCn_apply`, `flatEquiv_fromRn`, the norms `norm_toRn_sq`,
`norm_toCn_sq`, `norm_toCn_eq_sqrt`, the entries `toRealVec_apply`, `toRealMatrix_apply`,
`toComplexVec_apply`, `toComplexMatrix_apply`, `toRealVec_eq_toRn`, `toCn_apply_eq_toRn`, and the
inverse laws `toRn_fromRn`, `fromRn_toRn`, `toRn_injective`, `toRn_surjective`, `toRn_zero`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

open Tensor

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI]

variable [ToReal K]

@[simp]
theorem toRn_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    toRn x k = toReal (flatEquiv x k) := rfl

@[simp]
theorem flatEquiv_fromRn (w : EuclideanSpace ℝ (Fin (nI * nX))) (k : Fin (nI * nX)) :
    flatEquiv (fromRn w : Tensor X I) k = ToReal.ofReal (w k) := by
  simp [fromRn]

/-- The squared norm of `toRn x` is the sum of the squares of the flat coordinates. -/
theorem norm_toRn_sq (x : Tensor X I) :
    ‖toRn x‖ ^ 2 = ∑ k : Fin (nI * nX), toReal (flatEquiv x k) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toRn_apply, Real.norm_eq_abs, sq_abs]

end NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

open Tensor

section Complex

variable {X : Type u} {I : Type v} {R : Type} [FieldOps R]
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI] [RCOps R K] [ToReal R]

@[simp]
theorem toCn_apply (x : Tensor X I) (k : Fin (nI * nX)) :
    toCn x k = RCOps.toComplex (flatEquiv x k) := rfl

/-- The squared norm of `toCn x` is the sum of the squared moduli of the flat coordinates. -/
theorem norm_toCn_sq (x : Tensor X I) :
    ‖toCn x‖ ^ 2 = ∑ k : Fin (nI * nX), ‖RCOps.toComplex (flatEquiv x k)‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [toCn_apply]

/-- `‖toCn x‖` is the square root of the sum of the squared moduli of the flat coordinates. -/
theorem norm_toCn_eq_sqrt (x : Tensor X I) :
    ‖toCn x‖ = √(∑ k : Fin (nI * nX), ‖RCOps.toComplex (flatEquiv x k)‖ ^ 2) := by
  rw [← norm_toCn_sq, Real.sqrt_sq (norm_nonneg _)]

end Complex

/-! ### Vectors and matrices

The entries of a vector tensor `x : Tensor R I` and of a matrix tensor `A : Tensor R (I × J)`, read
through `toReal` (resp. `RCOps.toComplex`) as a function `I → ℝ` and a Mathlib `Matrix I J ℝ`, so
that `*ᵥ`, `dotProduct` and `*` apply to them. -/

section Entries

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

section Real

variable [ToReal R]

@[simp]
theorem toRealVec_apply (x : Tensor R I) (i : I) : toRealVec x i = toReal (x[i]) := rfl

@[simp]
theorem toRealMatrix_apply (A : Tensor R (I × J)) (i : I) (j : J) :
    toRealMatrix A i j = toReal (A[i, j]) := rfl

/-- A vector tensor is a tensor with one scalar per entry, `nX = 1`; its `toRn` is `toRealVec`
up to the cast `nI * 1 = nI`. -/
theorem toRealVec_eq_toRn (x : Tensor R I) (i : I) :
    toRealVec x i = toRn x (Fin.cast (Nat.mul_one nI).symm (toFin i)) := by
  rw [toRn_apply, toRealVec_apply, getElem_eq_get]
  simp [Tensor.get, offset, HasFlatRepr.get]

end Real

section Complex

variable {R' : Type} [FieldOps R'] [RCOps R' R] [ToReal R']

@[simp]
theorem toComplexVec_apply (x : Tensor R I) (i : I) :
    toComplexVec x i = RCOps.toComplex (x[i]) := rfl

@[simp]
theorem toComplexMatrix_apply (A : Tensor R (I × J)) (i : I) (j : J) :
    toComplexMatrix A i j = RCOps.toComplex (A[i, j]) := rfl

end Complex

end Entries

section RealData

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps K] [ToReal K] [LawfulRoundingROps K]

/-- For a real storage scalar, `toCn` is `toRn` cast into `ℂ`. -/
theorem toCn_apply_eq_toRn (x : Tensor X I) (k : Fin (nI * nX)) :
    toCn x k = (toRn x k : ℂ) := by
  apply Complex.ext
  · simp [toCn, toRn, RCOps.toComplex, ROps.re_eq]
  · simp only [toCn, RCOps.toComplex_im, Complex.ofReal_im]
    rw [show RCOps.im (flatEquiv x k) = 0 from ROps.im_eq_zero _,
      LawfulRoundingROps.toReal_zero]

/-- For a real storage scalar, the zero tensor has zero coordinates. -/
@[simp]
theorem toRn_zero : toRn (0 : Tensor X I) = 0 := by
  ext k
  rw [toRn_apply, flatEquiv_zero]
  exact LawfulRoundingROps.toReal_zero

end RealData

section InverseLaws

variable {X : Type u} {I : Type v}
  {Ks : Type} {K nX nI} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [IndexType I nI] [ROps K] [ToReal K] [LawfulROps K]

/-- `fromRn` is a right inverse of `toRn`. -/
@[simp]
theorem toRn_fromRn (w : EuclideanSpace ℝ (Fin (nI * nX))) :
    (fromRn w : Tensor X I (Ks := Ks)).toRn = w := by
  ext k
  change toReal (flatEquiv (fromRn w : Tensor X I (Ks := Ks)) k) = w k
  rw [flatEquiv_fromRn, LawfulROps.toReal_ofReal]

/-- `fromRn` is a left inverse of `toRn`. -/
@[simp]
theorem fromRn_toRn (x : Tensor X I (Ks := Ks)) : fromRn x.toRn = x := by
  simp only [fromRn, toRn, LawfulROps.ofReal_toReal]
  exact flatEquiv.symm_apply_apply x

theorem toRn_injective : Function.Injective (toRn (X := X) (I := I) (Ks := Ks)) :=
  Function.LeftInverse.injective fromRn_toRn

theorem toRn_surjective : Function.Surjective (toRn (X := X) (I := I) (Ks := Ks)) :=
  Function.RightInverse.surjective toRn_fromRn

end InverseLaws

end NumLean.Tensor.Lemmas
