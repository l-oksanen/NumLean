module

public import NumLean.Data.Scalars.Float32.Rounding
public import NumLean.Data.Scalars.Float64.TensorRounding
public import NumLean.Data.Scalars.Real.TensorRounding
public import NumLean.Data.Tensor.Algebra.MatrixRounding
public import NumLean.Data.Tensor.Notation

@[expose] public section

/-!
# Tests of the real images of float tensors

`toRealMatrix` at `Float^[2, 3]`, the public `Float.toReal_one`, the bridge lemmas to the exact
transfer `finvecEquiv`/`matrixEquiv`, and `matVecMul.underflowError` at `Float`.
-/

namespace NumLean.Tests.MatrixRounding

open NumLean Tensor IndexType

example (A : Float^[2, 3]) (i : Fin 2) (j : Fin 3) :
    toRealMatrix A i j = toReal (A[fromFin (I := Fin 2) i, fromFin (I := Fin 3) j]) :=
  toRealMatrix_apply A i j

example (x : Float^[3]) (i : Fin 3) : toRealVec x i = toReal (x[fromFin (I := Fin 3) i]) := by
  simp

example : toReal (1 : Float) = 1 := Float.toReal_one

example : toReal (1 : Float32) = 1 := NumLean.Float32.toReal_one

example : ROps.isFinite (1 : Float) = true := Float.isFinite_one

/-- The bridge lemma used at a real tensor: `toReal` is the identity, so the real image of a real
matrix is its `matrixEquiv` image. -/
example (A : ℝ^[2, 3]) :
    toRealMatrix A = matrixEquiv (K := ℝ) (Ks := Array ℝ) A := by
  rw [toRealMatrix_eq_matrixEquiv]
  congr 1
  apply Tensor.ext
  intro ij
  simp [Tensor.getElem_ofFn]
  rfl

example (x : ℝ^[3]) : toRealVec x = finvecEquiv (K := ℝ) (Ks := Array ℝ) x := by
  rw [toRealVec_eq_finvecEquiv]
  congr 1
  apply Tensor.ext
  intro i
  simp [Tensor.getElem_ofFn]
  rfl

/-- `matVecMul.underflowError` at `Float`: nonnegative once `(N - 1) 2⁻⁵³ < 1`. -/
example (N : ℕ) (hn : ((N - 1 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    0 ≤ matVecMul.underflowError Float N :=
  matVecMul.underflowError_nonneg Float N (by rwa [Float.unitRoundoff_eq_two_zpow])

end NumLean.Tests.MatrixRounding
