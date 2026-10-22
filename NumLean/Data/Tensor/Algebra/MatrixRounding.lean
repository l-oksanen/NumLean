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

`matVecMul_error_le` is the entrywise bound of `A *ᵥ x` against `toRealMatrix A *ᵥ toRealVec x`
(prototype `Matrix.matvec_err`), from the gemv law through `matVecMul_entry_error_le`, which states
it with sums over `Fin nJ` of the tensor entries. The index lemmas `getElem_matVecMul_eq_tensorGemv`,
`getElem_flat_rowMajor_cast` and `getElem_flat_layout_id_cast` read the law's flat entries at the
layouts of `matVecMul` as tensor entries. `matMul_error_le` is the entrywise bound of `A *ᵥ B`
against `toRealMatrix A * toRealMatrix B` (prototype `matmul_err`), from the gemm law through
`matMul_entry_error_le` and `getElem_matMul_eq_tensorGemm`.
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

section MatVecMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

/-- `fromFin` of the leaf tuple `FinHTuple h(n)` wraps the index. -/
theorem fromFin_finHTuple_leaf (n : Nat) (j : Fin n) :
    fromFin (I := FinHTuple h(n)) j = ⟨h(j.1), j.2⟩ :=
  rfl

/-- The flat view of a vector at the vector layout of `matVecMul` (the identity on `h(nJ)`, cast
to `h(nJ * 1)`) is the entry `fromFin j`. -/
theorem getElem_flat_layout_id_cast (x : Tensor R J) (j : Fin nJ) :
    x.flat[(((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
        (fromFin (I := FinHTuple h(nJ)) j).val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := J) j] := by
  rw [getElem_eq_getElem_flat_scalar x]
  apply getElem_nat_congr
  simp [fromFin_finHTuple_leaf, toFin_fromFin, FinHTupleMap.cast, Layout.id, FinHTupleMap.id,
    HTuple.toScalar]

/-- The flat view of a matrix at the matrix layout of `matVecMul` (row-major on `h(nI, nJ)`, cast
to `h(nI * nJ * 1)`) is the entry `(fromFin i, fromFin j)`. -/
theorem getElem_flat_rowMajor_cast (A : Tensor R (I × J)) (i : Fin nI) (j : Fin nJ) :
    A.flat[(((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (fromFin (I := FinHTuple h(nJ)) j)).val :
          Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      A[fromFin (I := I) i, fromFin (I := J) j] := by
  rw [getElem_eq_getElem_flat_scalar A]
  apply getElem_nat_congr
  simp [fromFin_finHTuple_leaf, toFin_fromFin, toFin_prod, Layout.rowMajor,
    FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
    HTuple.leaf_toScalar, FinHTuple.prod]

variable [ROps R] [TensorRingOps Rs R]

/-- Entry `fromFin i` of `A *ᵥ x` is entry `⟨h(i), _⟩` of the `tensorGemv` call of `matVecMul`,
at its output layout. -/
theorem getElem_matVecMul_eq_tensorGemv (A : Tensor R (I × J)) (x : Tensor R J) (i : Fin nI) :
    (A *ᵥ x)[fromFin (I := I) i] =
      (tensorGemv (Ks := Rs) (K := R) (1 : R) 0 (rows := h(nI)) (cols := h(nJ))
        A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        x.flat ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
        (Tensor.replicate (I := Fin (nI * 1)) (0 : R)) ((Layout.id h(nI)).cast h(nI) h(nI * 1))
        (by grind))[(((Layout.id h(nI)).cast h(nI) h(nI * 1))
          (⟨h(i.1), i.2⟩ : FinHTuple h(nI)).val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  simp only [VMul.vmul, matVecMul]
  rw [getElem_ofFlat_scalar]
  apply getElem_nat_congr
  simp [toFin_fromFin, FinHTupleMap.cast, Layout.id, FinHTupleMap.id, HTuple.toScalar]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

/-- The `tensorGemv` law at `α = 1`, `β = 0` for entry `i` of `A *ᵥ x`, with the sums over
`Fin nJ` of the tensor entries. -/
theorem matVecMul_entry_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J))
    (x : Tensor R J) (i : Fin nI) (hfin : ROps.isFinite ((A *ᵥ x)[fromFin (I := I) i]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    |toReal (A *ᵥ x)[fromFin (I := I) i] -
        ∑ j : Fin nJ,
          toReal (A[fromFin (I := I) i, fromFin (I := J) j]) * toReal (x[fromFin (I := J) j])| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ∑ j : Fin nJ,
            |toReal (A[fromFin (I := I) i, fromFin (I := J) j])| * |toReal (x[fromFin (I := J) j])| +
        matVecMul.underflowError R nJ := by
  have hlaw := LawfulRoundingTensorRingOps.tensorGemv_error_le (Ks := Rs) (R := R) (1 : R) 0
    (rows := h(nI)) (cols := h(nJ))
    A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
    x.flat ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
    (Tensor.replicate (I := Fin (nI * 1)) (0 : R)) ((Layout.id h(nI)).cast h(nI) h(nI * 1))
    (by grind) ⟨h(i.1), i.2⟩ (by rwa [← getElem_matVecMul_eq_tensorGemv]) hn
  rw [← getElem_matVecMul_eq_tensorGemv] at hlaw
  simp only [h1, LawfulRoundingROps.toReal_zero, zero_mul, add_zero, one_mul, abs_one, abs_zero,
    mul_one] at hlaw
  convert hlaw using 3
  · exact Finset.sum_congr rfl fun j _ => by
      rw [getElem_flat_rowMajor_cast]
      exact congrArg _ (congrArg toReal (getElem_flat_layout_id_cast x j)).symm
  all_goals try rfl
  exact Finset.sum_congr rfl fun j _ => by
    rw [getElem_flat_rowMajor_cast, abs_mul]
    exact congrArg _ (congrArg (|toReal ·|) (getElem_flat_layout_id_cast x j)).symm

open Matrix in
/-- Entrywise error of `A *ᵥ x` against Mathlib's `toRealMatrix A *ᵥ toRealVec x` (prototype
`Matrix.matvec_err`): `|fl(A x)ᵢ - (A x)ᵢ| ≤ γ(N+2) (|A| |x|)ᵢ + matVecMul.underflowError R N`,
`N = nJ`. The constant is `γ(N+2)`, not `γN`, because `matVecMul` is `tensorGemv 1 0` with
`y = replicate 0`. -/
theorem matVecMul_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J)) (x : Tensor R J)
    (i : Fin nI) (hfin : ROps.isFinite ((A *ᵥ x)[fromFin (I := I) i]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    |toRealVec (A *ᵥ x) i - (toRealMatrix A *ᵥ toRealVec x) i| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) i +
        matVecMul.underflowError R nJ := by
  simpa [Matrix.mulVec, dotProduct] using matVecMul_entry_error_le h1 A x i hfin hn

open Matrix in
omit [ROps R] [TensorRingOps Rs R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R] in
private theorem matVecMul_abs_nonneg (A : Tensor R (I × J)) (x : Tensor R J) (i : Fin nI) :
    0 ≤ ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

open Matrix in
/-- Sup-norm form of `matVecMul_error_le` (prototype `matvec_err_sup`). -/
theorem matVecMul_sup_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J)) (x : Tensor R J)
    (hfin : ∀ i : Fin nI, ROps.isFinite ((A *ᵥ x)[fromFin (I := I) i]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    ‖toRealVec (A *ᵥ x) - toRealMatrix A *ᵥ toRealVec x‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|‖ +
        matVecMul.underflowError R nJ := by
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := matVecMul.underflowError_nonneg R nJ
    (Rounding.natCast_mul_lt_one_of_le LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hw : 0 ≤ ‖(toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine (matVecMul_error_le h1 A x i (hfin i) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (norm_le_pi_norm _ i)

open Matrix in
/-- `EuclideanSpace` form of `matVecMul_error_le` (prototype `matvec_err_euclid`). -/
theorem matVecMul_euclidean_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J))
    (x : Tensor R J)
    (hfin : ∀ i : Fin nI, ROps.isFinite ((A *ᵥ x)[fromFin (I := I) i]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    ‖(WithLp.toLp 2 (toRealVec (A *ᵥ x) - toRealMatrix A *ᵥ toRealVec x) :
        EuclideanSpace ℝ (Fin nI))‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(WithLp.toLp 2 ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) :
            EuclideanSpace ℝ (Fin nI))‖ +
        Real.sqrt nI * matVecMul.underflowError R nJ :=
  Rounding.euclid_norm_le_of_abs_le _ _ _ _
    (Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn)
    (matVecMul.underflowError_nonneg R nJ
      (Rounding.natCast_mul_lt_one_of_le LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn))
    (matVecMul_abs_nonneg A x)
    fun i => matVecMul_error_le h1 A x i (hfin i) hn

end MatVecMul

section MatMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J K : Type} {nI nJ nK : Nat} [IndexType I nI] [IndexType J nJ] [IndexType K nK]

variable [ROps R] [TensorRingOps Rs R]

/-- Entry `(fromFin i, fromFin k)` of `A *ᵥ B` is entry `⟨h(i), _⟩.prod ⟨h(k), _⟩` of the
`tensorGemm` call of `matMul`, at its output layout. -/
theorem getElem_matMul_eq_tensorGemm (A : Tensor R (I × J)) (B : Tensor R (J × K)) (i : Fin nI) (k : Fin nK) :
    (A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k] =
      (tensorGemm (Ks := Rs) (K := R) (1 : R) 0 (is := h(nI)) (js := h(nK)) (ks := h(nJ))
        A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        B.flat ((Layout.rowMajor h(nJ, nK)).cast h(nJ, nK) h(nJ * nK * 1))
        (Tensor.replicate (I := Fin (nI * nK * 1)) (0 : R))
        ((Layout.rowMajor h(nI, nK)).cast h(nI, nK) h(nI * nK * 1))
        (by grind))[(((Layout.rowMajor h(nI, nK)).cast h(nI, nK) h(nI * nK * 1))
          ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (⟨h(k.1), k.2⟩ : FinHTuple h(nK))).val :
            Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  simp only [VMul.vmul, matMul]
  rw [getElem_ofFlat_scalar]
  apply getElem_nat_congr
  simp [toFin_fromFin, toFin_prod, Layout.rowMajor,
    FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
    HTuple.leaf_toScalar, FinHTuple.prod]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

/-- The `tensorGemm` law at `α = 1`, `β = 0` for entry `(i, k)` of `A *ᵥ B`, with the sums over
`Fin nJ` of the tensor entries. -/
theorem matMul_entry_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J))
    (B : Tensor R (J × K)) (i : Fin nI) (k : Fin nK)
    (hfin : ROps.isFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    |toReal ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]) -
        ∑ j : Fin nJ, toReal (A[fromFin (I := I) i, fromFin (I := J) j]) *
          toReal (B[fromFin (I := J) j, fromFin (I := K) k])| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ∑ j : Fin nJ, |toReal (A[fromFin (I := I) i, fromFin (I := J) j])| *
            |toReal (B[fromFin (I := J) j, fromFin (I := K) k])| +
        matVecMul.underflowError R nJ := by
  have hlaw := LawfulRoundingTensorRingOps.tensorGemm_error_le (Ks := Rs) (R := R) (1 : R) 0
    (is := h(nI)) (js := h(nK)) (ks := h(nJ))
    A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
    B.flat ((Layout.rowMajor h(nJ, nK)).cast h(nJ, nK) h(nJ * nK * 1))
    (Tensor.replicate (I := Fin (nI * nK * 1)) (0 : R))
    ((Layout.rowMajor h(nI, nK)).cast h(nI, nK) h(nI * nK * 1))
    (by grind) ⟨h(i.1), i.2⟩ ⟨h(k.1), k.2⟩ (by rwa [← getElem_matMul_eq_tensorGemm]) hn
  rw [← getElem_matMul_eq_tensorGemm] at hlaw
  simp only [h1, LawfulRoundingROps.toReal_zero, zero_mul, add_zero, one_mul, abs_one, abs_zero,
    mul_one] at hlaw
  convert hlaw using 3
  · exact Finset.sum_congr rfl fun j _ => by
      rw [getElem_flat_rowMajor_cast]
      exact congrArg _ (congrArg toReal (getElem_flat_rowMajor_cast B j k)).symm
  all_goals try rfl
  exact Finset.sum_congr rfl fun j _ => by
    rw [getElem_flat_rowMajor_cast, abs_mul]
    exact congrArg _ (congrArg (|toReal ·|) (getElem_flat_rowMajor_cast B j k)).symm

open Matrix in
/-- Entrywise error of `A *ᵥ B` against Mathlib's `toRealMatrix A * toRealMatrix B` (prototype
`matmul_err`): `|fl(A B)ᵢₖ - (A B)ᵢₖ| ≤ γ(N+2) (|A| |B|)ᵢₖ + matVecMul.underflowError R N`, `N = nJ`.
`matMul` is `tensorGemm 1 0` with `C = replicate 0`, hence `γ(N+2)`. -/
theorem matMul_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J)) (B : Tensor R (J × K))
    (i : Fin nI) (k : Fin nK)
    (hfin : ROps.isFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    |toRealMatrix (A *ᵥ B) i k - (toRealMatrix A * toRealMatrix B) i k| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ((toRealMatrix A).map abs * (toRealMatrix B).map abs) i k +
        matVecMul.underflowError R nJ := by
  simpa [Matrix.mul_apply] using matMul_entry_error_le h1 A B i k hfin hn

open Matrix in
omit [ROps R] [TensorRingOps Rs R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R] in
private theorem matMul_abs_nonneg (A : Tensor R (I × J)) (B : Tensor R (J × K)) (i : Fin nI)
    (k : Fin nK) : 0 ≤ ((toRealMatrix A).map abs * (toRealMatrix B).map abs) i k := by
  simp only [Matrix.mul_apply]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

section Sup

open scoped Matrix.Norms.Elementwise

open Matrix in
/-- Elementwise sup-norm form of `matMul_error_le` (prototype `matmul_err_sup`). -/
theorem matMul_sup_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J)) (B : Tensor R (J × K))
    (hfin : ∀ (i : Fin nI) (k : Fin nK),
      ROps.isFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    ‖toRealMatrix (A *ᵥ B) - toRealMatrix A * toRealMatrix B‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ +
        matVecMul.underflowError R nJ := by
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := matVecMul.underflowError_nonneg R nJ
    (Rounding.natCast_mul_lt_one_of_le LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hw : 0 ≤ ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ := norm_nonneg _
  refine (Matrix.norm_le_iff (by positivity)).2 fun i k => ?_
  rw [Real.norm_eq_abs, Matrix.sub_apply]
  refine (matMul_error_le h1 A B i k (hfin i k) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (Matrix.norm_entry_le_entrywise_sup_norm _)

end Sup

section Frobenius

open scoped Matrix.Norms.Frobenius

open Matrix in
/-- Frobenius form of `matMul_error_le`: the Euclidean norm of the entries, the matrix analogue of
`matVecMul_euclidean_error_le`. -/
theorem matMul_frobenius_error_le (h1 : toReal (1 : R) = 1) (A : Tensor R (I × J))
    (B : Tensor R (J × K))
    (hfin : ∀ (i : Fin nI) (k : Fin nK),
      ROps.isFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]) = true)
    (hn : ((nJ + 2 : ℕ) : ℝ) * unitRoundoff R < 1) :
    ‖toRealMatrix (A *ᵥ B) - toRealMatrix A * toRealMatrix B‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ +
        Real.sqrt (nI * nK) * matVecMul.underflowError R nJ :=
  Rounding.frobenius_norm_le_of_abs_le _ _ _ _
    (Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn)
    (matVecMul.underflowError_nonneg R nJ
      (Rounding.natCast_mul_lt_one_of_le LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn))
    (matMul_abs_nonneg A B)
    fun i k => matMul_error_le h1 A B i k (hfin i k) hn

end Frobenius

end MatMul

end NumLean.Tensor
