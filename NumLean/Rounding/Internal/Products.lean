/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Rounding.Interface
public import NumLean.Rounding.ComplexInterface
public import NumLean.Rounding.ScalarLemmas
public import NumLean.Tensor.Algebra.OpsLemmas
public import NumLean.Tensor.Algebra.ToRnLemmas
public import NumLean.Tensor.LinAlgLemmas
public import NumLean.Tensor.Internal.ProductEntries
public import NumLean.Mathlib.LinearAlgebra.Matrix.EntrywiseOrder

@[expose] public section

open NumLean.Tensor.Lemmas

/-!
# The proofs of the dot, matrix-vector and matrix-matrix bounds

The proofs of `Tensor.Lemmas.dot_error_le`, `Tensor.Lemmas.matVecMul_error_le` and `Tensor.Lemmas.matMul_error_le`
(`NumLean/Rounding/Tensor.lean`), as the theorems of the same names in `NumLean.Internal.Tensor`.
Each is the entrywise bound of `Tensor.dot`, `A *ᵥ x` or `A *ᵥ B` against the real image
(`toRealVec`, `toRealMatrix`) from the kernel law of `LawfulRoundingTensorRingOps`, through the
private `dot_entry_error_le`, `matVecMul_entry_error_le` and `matMul_entry_error_le`, which state it
with sums over the index types of the tensor entries (the law's sum over `FinHTuple` reindexed by
`FinHTuple.Lemmas.sum_ofIndex`, and `IndexType.sum_fromFin` for the dot product). The index lemmas of
`Tensor/Internal/ProductEntries.lean` (`getElem_gemvOut`, `getElem_gemmOutUnit`, the
operand reads `getElem_flat_cast`, …) read the law's entries at the layouts of `matVecMul` and
`matMul` as tensor entries. `matVecMul_abs_nonneg` and `matMul_abs_nonneg` are used by the norm
forms in `NumLean/Rounding/TensorLemmas.lean`.

The file also holds `tensorDot_id_error_le` for `LawfulRoundingTensorRingOps` and
`LawfulRoundingComplexTensorRingOps`, the `tensorDot_error_le` bound at the identity layouts of two
vectors, which the proofs here and in `Rounding/Internal/Norm.lean` use.
-/

namespace NumLean

open Tensor IndexType

namespace LawfulRoundingTensorRingOps

variable {Ks : Type} {R : Type} [ROps R] [ToReal R] [ArrayType Ks R] [HasDefaultFlatRepr R Ks]
  [TensorRingOps Ks R] [LawfulRoundingTensorRingOps Ks R]

/-- `tensorDot_error_le` at the identity layouts of two vectors `Tensor R (Fin N)`, with sums over
`Fin N` of the entries:
`|fl(Σ xₖ yₖ) - Σ xₖ yₖ| ≤ γ N Σ |xₖ yₖ| + loopUnderflow u η N`. -/
theorem tensorDot_id_error_le {N : Nat} (xs ys : Tensor R (Fin N)) :
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    let p := fun k : Fin N => toReal xs[k] * toReal ys[k]
    ROps.IsFinite s → Rounding.GammaValid u N →
    |toReal s - ∑ k : Fin N, p k| ≤ γ N * ∑ k : Fin N, |p k| + Rounding.loopUnderflow u η N := by
  intro u η γ s p hfin hn
  have hnum : (h(N) : Shape _).numel = N := by simp
  have hd := tensorDot_error_le (Ks := Ks) (R := R) xs (Layout.id h(N)) ys (Layout.id h(N))
    hfin (by rwa [hnum])
  simp only at hd
  rw [Tensor.Lemmas.sum_id_atLayout xs ys fun a b => toReal a * toReal b,
    Tensor.Lemmas.sum_id_atLayout xs ys fun a b => |toReal a * toReal b|, hnum] at hd
  exact hd

end LawfulRoundingTensorRingOps

namespace LawfulRoundingComplexTensorRingOps

variable {Ks : Type} {K : Type} {R : outParam Type} [ROps R] [ToReal R] [RCOps R K] [ArrayType Ks K]
  [HasDefaultFlatRepr K Ks] [TensorRingOps Ks K] [LawfulRoundingComplexTensorRingOps Ks K]

/-- `tensorDot_error_le` at the identity layouts of two vectors `Tensor K (Fin N)`, with sums over
`Fin N` of the entries: `‖fl(Σ conj xₖ yₖ) - Σ conj x̃ₖ ỹₖ‖ ≤ √2 γ(N+1) Σ ‖x̃ₖ‖ ‖ỹₖ‖ + cdotAbsErr R N`,
where `z̃ = RCOps.toComplex z`. -/
theorem tensorDot_id_error_le {N : Nat} (xs ys : Tensor K (Fin N)) :
    let u := unitRoundoff R
    let γ := Rounding.gamma u
    let s := TensorRingOps.tensorDot (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    let x' := fun k : Fin N => RCOps.toComplex xs[k]
    let y' := fun k : Fin N => RCOps.toComplex ys[k]
    RCOps.IsFinite s → Rounding.GammaValid u (N + 2) →
    ‖RCOps.toComplex s - ∑ k : Fin N, (starRingEnd ℂ) (x' k) * y' k‖ ≤
      Real.sqrt 2 * γ (N + 1) * ∑ k : Fin N, ‖x' k‖ * ‖y' k‖ + cdotAbsErr R N := by
  intro u γ s x' y' hfin hn
  have hnum : (h(N) : Shape _).numel = N := by simp
  have hd := tensorDot_error_le (Ks := Ks) xs (Layout.id h(N)) ys (Layout.id h(N))
    hfin (by rwa [hnum])
  simp only at hd
  rw [Tensor.Lemmas.sum_id_atLayout xs ys fun a b =>
        (starRingEnd ℂ) (RCOps.toComplex a) * RCOps.toComplex b,
    Tensor.Lemmas.sum_id_atLayout xs ys fun a b => ‖RCOps.toComplex a‖ * ‖RCOps.toComplex b‖,
    hnum] at hd
  exact hd

end LawfulRoundingComplexTensorRingOps

end NumLean

namespace NumLean.Internal.Tensor

open NumLean.Tensor IndexType

section Dot

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type} {nI : Nat} [IndexType I nI]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingTensorRingOps Rs R]

/-- The `tensorDot` law for `x.dot y`, with the sums over `Fin nI` of the tensor entries. -/
private theorem dot_entry_error_le (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    |toReal (x.dot y) - ∑ j : Fin nI, toReal (x[fromFin (I := I) j]) * toReal (y[fromFin (I := I) j])| ≤
      Rounding.gamma (unitRoundoff R) nI *
          ∑ j : Fin nI, |toReal (x[fromFin (I := I) j]) * toReal (y[fromFin (I := I) j])| +
        Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) nI := by
  have hd := LawfulRoundingTensorRingOps.tensorDot_id_error_le (Ks := Rs) (R := R)
    (x.flat : Tensor R (Fin (nI * 1))) y.flat hfin (by simpa using hn)
  have hs : ∀ F : R → R → ℝ, ∑ k : Fin (nI * 1), F x.flat[k] y.flat[k] =
      ∑ j : Fin nI, F x[fromFin (I := I) j] y[fromFin (I := I) j] := fun F =>
    Fintype.sum_equiv (finCongr (Nat.mul_one nI)) _ _ fun k =>
      congrArg₂ F (getElem_flat_cast x (finCongr (Nat.mul_one nI) k))
        (getElem_flat_cast y (finCongr (Nat.mul_one nI) k))
  rw [hs fun a b => toReal a * toReal b, hs fun a b => |toReal a * toReal b|] at hd
  refine le_of_eq_of_le rfl (hd.trans_eq ?_)
  simp only [Nat.mul_one]

open Matrix in
/-- The proof of `Tensor.Lemmas.dot_error_le` (`Rounding/Tensor.lean`). -/
theorem dot_error_le [Fintype I] (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    let N := nI
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    let ε := Rounding.loopUnderflow u η N
    |toReal (x.dot y) - x.toRealVec ⬝ᵥ y.toRealVec| ≤
      γ * (|x.toRealVec| ⬝ᵥ |y.toRealVec|) + ε := by
  dsimp only
  have h := dot_entry_error_le x y hfin hn
  rw [IndexType.sum_fromFin fun j => toReal (x[j]) * toReal (y[j]),
    IndexType.sum_fromFin fun j => |toReal (x[j]) * toReal (y[j])|] at h
  simpa [dotProduct, abs_mul] using h

end Dot

section MatVecMulAbs

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

open Matrix in
open scoped Matrix.EntrywiseOrder in
theorem matVecMul_abs_nonneg [Fintype J] (A : Tensor R (I × J)) (x : Tensor R J) (i : I) :
    0 ≤ (|A.toRealMatrix| *ᵥ |x.toRealVec|) i := by
  simp only [Matrix.mulVec, dotProduct, Matrix.abs_apply, Pi.abs_apply]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

end MatVecMulAbs

section MatVecMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

/-- The `tensorGemvNew` law at `α = 1` for entry `i` of `A *ᵥ x`, with the sums over `J` of the
tensor entries. -/
private theorem matVecMul_entry_error_le [Fintype J] (A : Tensor R (I × J))
    (x : Tensor R J) (i : I) (hfin : ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    |toReal (A *ᵥ x)[i] - ∑ j : J, toReal (A[i, j]) * toReal (x[j])| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) * ∑ j : J, |toReal (A[i, j])| * |toReal (x[j])| +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  have hout : (A *ᵥ x)[i] = _ :=
    getElem_gemvOut (Rs := Rs) false (1 : R)
      A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
      x.flat ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1)) i
  have hlaw := LawfulRoundingTensorRingOps.tensorGemvNew_error_le (Ks := Rs) (R := R) false
    (1 : R) (rows := h(nI)) (cols := h(nJ))
    A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
    x.flat ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
    (FinHTuple.ofIndex i) (by rwa [← hout]) hn
  simp only [atLayout_def] at hlaw
  rw [← FinHTuple.Lemmas.sum_ofIndex (I := J), ← FinHTuple.Lemmas.sum_ofIndex (I := J), ← hout] at hlaw
  simp only [LawfulRoundingROps.toReal_one, one_mul, abs_one, getElem_flat_rowMajor_cast,
    getElem_flat_id_cast, abs_mul] at hlaw
  exact hlaw

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- The proof of `Tensor.Lemmas.matVecMul_error_le` (`Rounding/Tensor.lean`). -/
theorem matVecMul_error_le [Fintype J] (A : Tensor R (I × J)) (x : Tensor R J)
    (i : I) (hfin : ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    |(A *ᵥ x).toRealVec i - (A.toRealMatrix *ᵥ x.toRealVec) i| ≤
      γ * (|A.toRealMatrix| *ᵥ |x.toRealVec|) i + ε := by
  dsimp only
  have h := matVecMul_entry_error_le A x i hfin hn
  simpa [Matrix.mulVec, dotProduct] using h

end MatVecMul

section MatMulAbs

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  {I J L : Type} {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

open Matrix in
open scoped Matrix.EntrywiseOrder in
theorem matMul_abs_nonneg [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : I)
    (k : L) : 0 ≤ (|A.toRealMatrix| * |B.toRealMatrix|) i k := by
  simp only [Matrix.mul_apply, Matrix.abs_apply]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

end MatMulAbs

section MatMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J L : Type} {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

/-- The `tensorGemmNew` law at `α = 1` for entry `(i, k)` of `A *ᵥ B`, with the sums over `J` of
the tensor entries. -/
private theorem matMul_entry_error_le [Fintype J] (A : Tensor R (I × J))
    (B : Tensor R (J × L)) (i : I) (k : L) (hfin : ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    |toReal ((A *ᵥ B)[i, k]) - ∑ j : J, toReal (A[i, j]) * toReal (B[j, k])| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) * ∑ j : J, |toReal (A[i, j])| * |toReal (B[j, k])| +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  have hout : (A *ᵥ B)[i, k] = _ :=
    getElem_gemmOutUnit (Rs := Rs) false false (1 : R)
      A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1)).unitBatch
      B.flat ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) h(nJ * nL * 1)).unitBatch i k
  have hlaw := LawfulRoundingTensorRingOps.tensorGemmNew_error_le (Ks := Rs) (R := R) false false
    (1 : R) (is := h(nI)) (js := h(nL)) (ks := h(nJ))
    A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1)).unitBatch
    B.flat ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) h(nJ * nL * 1)).unitBatch
    ⟨h(), trivial⟩ (FinHTuple.ofIndex i) (FinHTuple.ofIndex k) (by rwa [← hout]) hn
  simp only [atLayout_def] at hlaw
  rw [← FinHTuple.Lemmas.sum_ofIndex (I := J), ← FinHTuple.Lemmas.sum_ofIndex (I := J), ← hout] at hlaw
  simp only [LawfulRoundingROps.toReal_one, one_mul, abs_one, FinHTupleMap.Lemmas.eval_unitBatch] at hlaw
  convert hlaw using 3
  all_goals try rfl
  all_goals refine Finset.sum_congr rfl fun j _ => ?_
  all_goals erw [getElem_flat_rowMajor_cast A i j, getElem_flat_rowMajor_cast B j k]
  rw [abs_mul]

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- The proof of `Tensor.Lemmas.matMul_error_le` (`Rounding/Tensor.lean`). -/
theorem matMul_error_le [Fintype J] (A : Tensor R (I × J)) (B : Tensor R (J × L))
    (i : I) (k : L)
    (hfin : ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    |(A *ᵥ B).toRealMatrix i k - (A.toRealMatrix * B.toRealMatrix) i k| ≤
      γ * (|A.toRealMatrix| * |B.toRealMatrix|) i k + ε := by
  dsimp only
  have h := matMul_entry_error_le A B i k hfin hn
  simpa [Matrix.mul_apply] using h

end MatMul

end NumLean.Internal.Tensor
