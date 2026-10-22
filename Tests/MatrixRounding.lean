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
transfer `finvecEquiv`/`matrixEquiv`, `matVecMul.underflowError` at `Float`, and the entrywise
`A *ᵥ x` and `A *ᵥ B` bounds at `Float` with the constants filled in.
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

open Matrix in
/-- `A *ᵥ x` on `Float^[m, n]` with the constants filled in: if entry `i` of the computed product
is finite and `(n + 2) 2⁻⁵³ < 1`, it is within
`γ_{n+2} (|A| |x|)ᵢ + ((1+u)² (1+γ_{n-1}) n + 2 (1+u)) η` of `(A x)ᵢ`, `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`. -/
theorem Float.matVecMul_err {m n : Nat} (A : Float^[m, n]) (x : Float^[n]) (i : Fin m)
    (hfin : ROps.isFinite ((A *ᵥ x)[fromFin (I := Fin m) i]) = true)
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    |toRealVec (A *ᵥ x) i - (toRealMatrix A *ᵥ toRealVec x) i| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) *
          ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) i +
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ) := by
  have := matVecMul_error_le Float.toReal_one A x i hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [matVecMul.underflowError, Float.unitRoundoff_eq_two_zpow,
    Float.underflowBound_eq_two_zpow] at this

open Matrix in
/-- Sup-norm form of `Float.matVecMul_err`, constants filled in. -/
theorem Float.matVecMul_sup_err {m n : Nat} (A : Float^[m, n]) (x : Float^[n])
    (hfin : ∀ i : Fin m, ROps.isFinite ((A *ᵥ x)[fromFin (I := Fin m) i]) = true)
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    ‖toRealVec (A *ᵥ x) - toRealMatrix A *ᵥ toRealVec x‖ ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) *
          ‖(toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|‖ +
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ) := by
  have := matVecMul_sup_error_le Float.toReal_one A x hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [matVecMul.underflowError, Float.unitRoundoff_eq_two_zpow,
    Float.underflowBound_eq_two_zpow] at this

open Matrix in
/-- `EuclideanSpace` form of `Float.matVecMul_err`, constants filled in. -/
theorem Float.matVecMul_euclidean_err {m n : Nat} (A : Float^[m, n]) (x : Float^[n])
    (hfin : ∀ i : Fin m, ROps.isFinite ((A *ᵥ x)[fromFin (I := Fin m) i]) = true)
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    ‖(WithLp.toLp 2 (toRealVec (A *ᵥ x) - toRealMatrix A *ᵥ toRealVec x) :
        EuclideanSpace ℝ (Fin m))‖ ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) *
          ‖(WithLp.toLp 2 ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) :
            EuclideanSpace ℝ (Fin m))‖ +
        Real.sqrt m * (((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ)) := by
  have := matVecMul_euclidean_error_le Float.toReal_one A x hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [matVecMul.underflowError, Float.unitRoundoff_eq_two_zpow,
    Float.underflowBound_eq_two_zpow] at this

open Matrix in
/-- `A *ᵥ B` on `Float^[m, n]` and `Float^[n, p]` with the constants filled in: if entry `(i, k)`
of the computed product is finite and `(n + 2) 2⁻⁵³ < 1`, it is within
`γ_{n+2} (|A| |B|)ᵢₖ + ((1+u)² (1+γ_{n-1}) n + 2 (1+u)) η` of `(A B)ᵢₖ`, `u = 2⁻⁵³`, `η = 2⁻¹⁰⁷⁵`. -/
theorem Float.matMul_err {m n p : Nat} (A : Float^[m, n]) (B : Float^[n, p]) (i : Fin m)
    (k : Fin p)
    (hfin : ROps.isFinite ((A *ᵥ B)[fromFin (I := Fin m) i, fromFin (I := Fin p) k]) = true)
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    |toRealMatrix (A *ᵥ B) i k - (toRealMatrix A * toRealMatrix B) i k| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) *
          ((toRealMatrix A).map abs * (toRealMatrix B).map abs) i k +
        ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ) := by
  have := matMul_error_le Float.toReal_one A B i k hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [matVecMul.underflowError, Float.unitRoundoff_eq_two_zpow,
    Float.underflowBound_eq_two_zpow] at this

section Sup

open scoped Matrix.Norms.Elementwise

open Matrix in
/-- Elementwise sup-norm form of `Float.matMul_err`, constants filled in. -/
theorem Float.matMul_sup_err {m n p : Nat} (A : Float^[m, n]) (B : Float^[n, p])
    (hfin : ∀ (i : Fin m) (k : Fin p),
      ROps.isFinite ((A *ᵥ B)[fromFin (I := Fin m) i, fromFin (I := Fin p) k]) = true)
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    ‖toRealMatrix (A *ᵥ B) - toRealMatrix A * toRealMatrix B‖ ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) *
          ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ +
        (((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ)) := by
  have := matMul_sup_error_le Float.toReal_one A B hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [matVecMul.underflowError, Float.unitRoundoff_eq_two_zpow,
    Float.underflowBound_eq_two_zpow] at this

end Sup

section Frobenius

open scoped Matrix.Norms.Frobenius

open Matrix in
/-- Frobenius form of `Float.matMul_err`, constants filled in. -/
theorem Float.matMul_frobenius_err {m n p : Nat} (A : Float^[m, n]) (B : Float^[n, p])
    (hfin : ∀ (i : Fin m) (k : Fin p),
      ROps.isFinite ((A *ᵥ B)[fromFin (I := Fin m) i, fromFin (I := Fin p) k]) = true)
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    ‖toRealMatrix (A *ᵥ B) - toRealMatrix A * toRealMatrix B‖ ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) *
          ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ +
        Real.sqrt (m * p) * (((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ)) := by
  have := matMul_frobenius_error_le Float.toReal_one A B hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [matVecMul.underflowError, Float.unitRoundoff_eq_two_zpow,
    Float.underflowBound_eq_two_zpow] at this

end Frobenius

/-- `x.dot y` on `Float^[n]` with the constants filled in: if the computed dot product is finite
and `n 2⁻⁵³ < 1`, it is within `γ_n |x|·|y| + (1 + γ_{n-1}) n η` of `x·y`, `u = 2⁻⁵³`,
`η = 2⁻¹⁰⁷⁵`. -/
theorem Float.dot_err {n : Nat} (x y : Float^[n]) (hfin : ROps.isFinite (x.dot y) = true)
    (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    |toReal (x.dot y) - dotProduct (toRealVec x) (toRealVec y)| ≤
      Rounding.gamma (2 ^ (-53 : ℤ)) n *
          dotProduct (fun i => |toRealVec x i|) (fun i => |toRealVec y i|) +
        (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ) := by
  have := dot_error_le x y hfin (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] at this

/-- Backward form of `Float.dot_err`: `fl(x·y) = (x + Δx)·y + e`, `|Δxᵢ| ≤ γ_n |xᵢ|`. -/
theorem Float.dot_backward {n : Nat} (x y : Float^[n]) (hfin : ROps.isFinite (x.dot y) = true)
    (hn : (n : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    ∃ Δx : Fin n → ℝ, (∀ i, |Δx i| ≤ Rounding.gamma (2 ^ (-53 : ℤ)) n * |toRealVec x i|) ∧
      ∃ e : ℝ, |e| ≤ (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n * 2 ^ (-1075 : ℤ) ∧
        toReal (x.dot y) = dotProduct (toRealVec x + Δx) (toRealVec y) + e := by
  have := NumLean.Tensor.dot_backward x y hfin (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [Float.unitRoundoff_eq_two_zpow, Float.underflowBound_eq_two_zpow] at this

open Matrix in
/-- Backward form of `Float.matVecMul_err`: `fl(A x) = (A + ΔA) x + e` with
`|ΔAᵢⱼ| ≤ γ_{n+2} |Aᵢⱼ|` and `|eᵢ| ≤ ((1+u)² (1+γ_{n-1}) n + 2 (1+u)) η`. -/
theorem Float.matVecMul_backward {m n : Nat} (A : Float^[m, n]) (x : Float^[n])
    (hfin : ∀ i : Fin m, ROps.isFinite ((A *ᵥ x)[fromFin (I := Fin m) i]) = true)
    (hn : ((n + 2 : ℕ) : ℝ) * 2 ^ (-53 : ℤ) < 1) :
    ∃ ΔA : Matrix (Fin m) (Fin n) ℝ,
      (∀ i j, |ΔA i j| ≤ Rounding.gamma (2 ^ (-53 : ℤ)) (n + 2) * |toRealMatrix A i j|) ∧
      ∃ e : Fin m → ℝ,
        (∀ i, |e i| ≤ ((1 + 2 ^ (-53 : ℤ)) ^ 2 * (1 + Rounding.gamma (2 ^ (-53 : ℤ)) (n - 1)) * n +
          2 * (1 + 2 ^ (-53 : ℤ))) * 2 ^ (-1075 : ℤ)) ∧
        toRealVec (A *ᵥ x) = (toRealMatrix A + ΔA) *ᵥ toRealVec x + e := by
  have := NumLean.Tensor.matVecMul_backward Float.toReal_one A x hfin
    (by rwa [Float.unitRoundoff_eq_two_zpow])
  rwa [matVecMul.underflowError, Float.unitRoundoff_eq_two_zpow,
    Float.underflowBound_eq_two_zpow] at this

end NumLean.Tests.MatrixRounding
