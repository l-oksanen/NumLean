/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Mathlib.LinearAlgebra.Matrix.EntrywiseOrder
public import NumLean.Rounding.Instances
public import NumLean.Rounding.TensorLemmas
public import NumLean.Tensor.Internal.Notation.Elab

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
# Tests of the real images of float tensors

`toRealMatrix` at `Float^[2, 3]`, the public `LawfulRoundingROps.toReal_one`, the bridge lemmas to the exact
transfer `linearEquivFun`/`matrixEquiv`, `Rounding.gemvUnderflow` at `Float`, and the dot, `A *ᵥ x`
and `A *ᵥ B` bounds at `Float` with the constants filled in (one test per kernel); the norm and
backward forms are instantiated at `Float` with their named constants.
-/

namespace NumLean.Tests.MatrixRounding

open NumLean Tensor IndexType

example (A : Float^[2, 3]) (i : Fin 2) (j : Fin 3) :
    toRealMatrix A i j = toReal (A[i, j]) :=
  toRealMatrix_apply A i j

example (x : Float^[3]) (i : Fin 3) : toRealVec x i = toReal (x[i]) := by
  simp

example : toReal (1 : Float) = 1 := LawfulRoundingROps.toReal_one

example : toReal (1 : Float32) = 1 := LawfulRoundingROps.toReal_one

example : ROps.IsFinite (1 : Float) := IEEEBinary.isFinite_one

/-- The bridge lemma used at a real tensor: `toReal` is the identity, so the real image of a real
matrix is its `matrixEquiv` image. -/
example (A : ℝ^[2, 3]) : toRealMatrix A = matrixEquiv A := by
  rw [toRealMatrix_eq_matrixEquiv]
  congr 2
  apply Tensor.Lemmas.ext
  intro ij
  simp [Tensor.Lemmas.getElem_ofFn]
  rfl

example (x : ℝ^[3]) : toRealVec x = linearEquivFun x := by
  rw [toRealVec_eq_linearEquivFun]
  congr 2
  apply Tensor.Lemmas.ext
  intro i
  simp [Tensor.Lemmas.getElem_ofFn]
  rfl

/-- `gemvUnderflow` at `Float` and `α = 1`: nonnegative once `(N - 1) u < 1`. -/
example (N : ℕ) (hn : Rounding.GammaValid (unitRoundoff Float) (N - 1)) :
    0 ≤ Rounding.gemvUnderflow (unitRoundoff Float) (underflowBound Float) N 1 :=
  Rounding.gemvUnderflow_nonneg LawfulRoundingROps.unitRoundoff_nonneg
    LawfulRoundingROps.underflowBound_nonneg zero_le_one hn

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- `A *ᵥ x` on `Float^[m, n]` with the constants filled in: if entry `i` of the computed product
is finite and `(n + 2) 2⁻⁵³ < 1`, it is within
`γ_{n+2} (|A| |x|)ᵢ + ((1+u)² (1+γ_{n-1}) n + 2 (1+u)) η` of `(A x)ᵢ`, `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`. -/
theorem Float.matVecMul_err {m n : Nat} (A : Float^[m, n]) (x : Float^[n]) (i : Fin m)
    (hfin : ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    |toRealVec (A *ᵥ x) i - (toRealMatrix A *ᵥ toRealVec x) i| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) * (|toRealMatrix A| *ᵥ |toRealVec x|) i +
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ) := by
  have := matVecMul_error_le A x i hfin
    (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  simpa [Rounding.gemvUnderflow, Float64.Lemmas.unitRoundoff_eq_two_zpow,
    Float64.Lemmas.underflowBound_eq_two_zpow] using this

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- `A *ᵥ B` on `Float^[m, n]` and `Float^[n, p]` with the constants filled in: if entry `(i, k)`
of the computed product is finite and `(n + 2) 2⁻⁵³ < 1`, it is within
`γ_{n+2} (|A| |B|)ᵢₖ + ((1+u)² (1+γ_{n-1}) n + 2 (1+u)) η` of `(A B)ᵢₖ`, `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`. -/
theorem Float.matMul_err {m n p : Nat} (A : Float^[m, n]) (B : Float^[n, p]) (i : Fin m)
    (k : Fin p)
    (hfin : ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    |toRealMatrix (A *ᵥ B) i k - (toRealMatrix A * toRealMatrix B) i k| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) * (|toRealMatrix A| * |toRealMatrix B|) i k +
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ) := by
  have := matMul_error_le A B i k hfin
    (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  simpa [Rounding.gemvUnderflow, Float64.Lemmas.unitRoundoff_eq_two_zpow,
    Float64.Lemmas.underflowBound_eq_two_zpow] using this

/-- `x.dot y` on `Float^[n]` with the constants filled in: if the computed dot product is finite
and `n 2⁻⁵³ < 1`, it is within `γ_n |x|·|y| + (1 + γ_{n-1}) n η` of `x·y`, `u = 2⁻⁵³`,
`η = 2⁻¹⁰⁷⁵`. -/
theorem Float.dot_err {n : Nat} (x y : Float^[n]) (hfin : ROps.IsFinite (x.dot y))
    (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    |toReal (x.dot y) - toRealVec x ⬝ᵥ toRealVec y| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) n * (|toRealVec x| ⬝ᵥ |toRealVec y|) +
        (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ) := by
  have := dot_error_le x y hfin (by rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow])
  rwa [Float64.Lemmas.unitRoundoff_eq_two_zpow, Float64.Lemmas.underflowBound_eq_two_zpow] at this

/-! The norm and backward forms apply at `Float` with their named constants. -/

open Matrix in
open scoped Matrix.EntrywiseOrder in
example {m n : Nat} (A : Float^[m, n]) (x : Float^[n])
    (hfin : ∀ i : Fin m, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (n + 2)) :=
  matVecMul_sup_error_le A x hfin hn

open Matrix in
open scoped Matrix.EntrywiseOrder in
example {m n : Nat} (A : Float^[m, n]) (x : Float^[n])
    (hfin : ∀ i : Fin m, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (n + 2)) :=
  matVecMul_euclidean_error_le A x hfin hn

open Matrix WithLp in
open scoped Matrix.EntrywiseOrder in
example {m n : Nat} (A : Float^[m, n]) (x : Float^[n])
    (hfin : ∀ i : Fin m, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (n + 2)) :
    ‖toLp 2 ((A *ᵥ x).toRealVec - A.toRealMatrix *ᵥ x.toRealVec)‖ ≤
      Rounding.gamma (unitRoundoff Float) (n + 2) * ‖toLp 2 (|A.toRealMatrix| *ᵥ |x.toRealVec|)‖ +
        Real.sqrt m * Rounding.gemvUnderflow (unitRoundoff Float) (underflowBound Float) n 1 :=
  matVecMul_euclidean_error_le A x hfin hn

open Matrix in
open scoped Matrix.EntrywiseOrder in
example {m n : Nat} (A : Float^[m, n]) (x : Float^[n])
    (hfin : ∀ i : Fin m, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (n + 2)) :=
  matVecMul_backward A x hfin hn

example {n : Nat} (x y : Float^[n]) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff Float) n) :=
  dot_backward x y hfin hn

section Sup

open scoped Matrix.Norms.Elementwise
open scoped Matrix.EntrywiseOrder

open Matrix in
example {m n p : Nat} (A : Float^[m, n]) (B : Float^[n, p])
    (hfin : ∀ (i : Fin m) (k : Fin p),
      ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (n + 2)) :=
  matMul_sup_error_le A B hfin hn

end Sup

section Frobenius

open scoped Matrix.Norms.Frobenius
open scoped Matrix.EntrywiseOrder

open Matrix in
example {m n p : Nat} (A : Float^[m, n]) (B : Float^[n, p])
    (hfin : ∀ (i : Fin m) (k : Fin p),
      ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff Float) (n + 2)) :=
  matMul_frobenius_error_le A B hfin hn

end Frobenius

open scoped Matrix.EntrywiseOrder in
/-- The entrywise absolute value of a matrix: `|A| i j = |A i j|`. -/
example (A : Matrix (Fin 2) (Fin 3) ℝ) (i : Fin 2) (j : Fin 3) : |A| i j = |A i j| := by simp

end NumLean.Tests.MatrixRounding
