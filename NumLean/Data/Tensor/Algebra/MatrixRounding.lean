module

public import NumLean.Data.Tensor.Algebra.Equiv
public import NumLean.Data.Tensor.Algebra.Rounding
public import NumLean.Data.Scalars.Real.TensorRounding
public import NumLean.Interfaces.Rounding

@[expose] public section

/-!
# Real images of float tensors

`toRealVec x` and `toRealMatrix A` are the entrywise exact values `toReal` of a vector and a matrix
tensor over a float scalar `R`, as a `Fin nI → ℝ` and a `Matrix (Fin nI) (Fin nJ) ℝ`. They are the
`finvecEquiv` and `matrixEquiv` images (at the `Array ℝ` storage of `ℝ`) of the entrywise `toReal`
tensor (`toRealVec_eq_finvecEquiv`, `toRealMatrix_eq_matrixEquiv`), so the exact Mathlib
specifications `A.mulVec x` and `A * B` apply to them. The matrix–vector and matrix–matrix error
theorems of Phase 5 are stated against these.

`matVecMul.underflowError R N` is the underflow term of the `tensorGemv`/`tensorGemm` law at
`α = 1`, `β = 0` (`matVecMul` and `matMul` are those kernels with `y = replicate 0`).
-/

namespace NumLean.Tensor

open Tensor IndexType

section Real

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- The exact real values of the entries of a vector tensor. -/
noncomputable def toRealVec (x : Tensor R I) : Fin nI → ℝ :=
  fun i => toReal x[fromFin (I := I) i]

/-- The exact real values of the entries of a matrix tensor. -/
noncomputable def toRealMatrix (A : Tensor R (I × J)) : Matrix (Fin nI) (Fin nJ) ℝ :=
  Matrix.of fun i j => toReal (A[fromFin (I := I) i, fromFin (I := J) j])

@[simp]
theorem toRealVec_apply (x : Tensor R I) (i : Fin nI) :
    toRealVec x i = toReal x[fromFin (I := I) i] := rfl

@[simp]
theorem toRealMatrix_apply (A : Tensor R (I × J)) (i : Fin nI) (j : Fin nJ) :
    toRealMatrix A i j = toReal (A[fromFin (I := I) i, fromFin (I := J) j]) := rfl

/-- `toRealVec` is the exact transfer `finvecEquiv` of the entrywise `toReal` tensor. -/
theorem toRealVec_eq_finvecEquiv (x : Tensor R I) :
    toRealVec x = finvecEquiv (K := ℝ) (Ks := Array ℝ)
      (Tensor.ofFn (fun i => toReal x[i]) : Tensor ℝ I) := by
  ext i
  simp [finvecEquiv, toRealVec]

/-- `toRealMatrix` is the exact transfer `matrixEquiv` of the entrywise `toReal` tensor. -/
theorem toRealMatrix_eq_matrixEquiv (A : Tensor R (I × J)) :
    toRealMatrix A = matrixEquiv (K := ℝ) (Ks := Array ℝ)
      (Tensor.ofFn (fun ij => toReal (A[ij])) : Tensor ℝ (I × J)) := by
  ext i j
  simp [matrixEquiv, toRealMatrix]

end Real

/-- The underflow term of one entry of `A *ᵥ x` or `A *ᵥ B` with inner size `N`: the `tensorGemv`
and `tensorGemm` error laws at `α = 1`, `β = 0`. -/
noncomputable def matVecMul.underflowError (R : Type) [ROps R] [ToReal R] (N : ℕ) : ℝ :=
  ((1 + unitRoundoff R) ^ 2 * (1 + Rounding.gamma (unitRoundoff R) (N - 1)) * N +
      2 * (1 + unitRoundoff R)) * underflowBound R

theorem matVecMul.underflowError_nonneg (R : Type) [ROps R] [ToReal R] [LawfulRoundingROps R]
    (N : ℕ) (hn : ((N - 1 : ℕ) : ℝ) * unitRoundoff R < 1) :
    0 ≤ matVecMul.underflowError R N := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hγ := Rounding.gamma_nonneg hu hn
  unfold matVecMul.underflowError
  positivity

end NumLean.Tensor
