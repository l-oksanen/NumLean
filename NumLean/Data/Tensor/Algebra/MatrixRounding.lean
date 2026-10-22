module

public import NumLean.Data.Tensor.Algebra.Equiv
public import NumLean.Data.Tensor.Algebra.Rounding
public import NumLean.Data.Scalars.Real.TensorRounding
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Analysis.Backward

@[expose] public section

/-!
# Real images of float tensors

`toRealVec x` and `toRealMatrix A` are the entrywise exact values `toReal` of a vector and a matrix
tensor over a float scalar `R`, as a `Fin nI → ℝ` and a `Matrix (Fin nI) (Fin nJ) ℝ`. They are the
`finvecEquiv` and `matrixEquiv` images (at the `Array ℝ` storage of `ℝ`) of the entrywise `toReal`
tensor (`toRealVec_eq_finvecEquiv`, `toRealMatrix_eq_matrixEquiv`), so the exact Mathlib
specifications `A.mulVec x` and `A * B` apply to them. The matrix–vector and matrix–matrix error
theorems of Phase 5 are stated against these.

`Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) N 1` is the underflow term of the
`tensorGemv`/`tensorGemm` law at `α = 1`, `β = 0` (`matVecMul` and `matMul` are those kernels with `y = replicate 0`).

`matVecMul_error_le` is the entrywise bound of `A *ᵥ x` against `toRealMatrix A *ᵥ toRealVec x`
(prototype `Matrix.matvec_err`), from the gemv law through `matVecMul_entry_error_le`, which states
it with sums over `Fin nJ` of the tensor entries. The index lemmas `getElem_matVecMul_eq_tensorGemv`,
`getElem_flat_rowMajor_cast` and `getElem_flat_layout_id_cast` read the law's flat entries at the
layouts of `matVecMul` as tensor entries. `matMul_error_le` is the entrywise bound of `A *ᵥ B`
against `toRealMatrix A * toRealMatrix B` (prototype `matmul_err`), from the gemm law through
`matMul_entry_error_le` and `getElem_matMul_eq_tensorGemm`.

The norm forms: `matVecMul_sup_error_le` (sup norm) and `matVecMul_euclidean_error_le`
(`EuclideanSpace`), `matMul_sup_error_le` (Mathlib's elementwise norm) and
`matMul_frobenius_error_le` (Frobenius norm), each with the underflow term scaled by the size of
the result. `dot_error_le` bounds `x.dot y` against Mathlib's `dotProduct`. The backward forms
`dot_backward` (`fl(x·y) = (x+Δx)·y + e`) and `matVecMul_backward` (`fl(Ax) = (A+ΔA)x + e`)
perturb the first operand entrywise relatively.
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

section Dot

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I : Type} {nI : Nat} [IndexType I nI]

/-- Entry `k` of the flat view of a vector is the entry `fromFin k`. -/
theorem getElem_flat_fin (x : Tensor R I) (k : Fin (nI * 1)) :
    x.flat[k] = x[fromFin (I := I) (Fin.cast (Nat.mul_one nI) k)] := by
  rw [getElem_eq_getElem_flat_scalar x]
  simp [toFin_fromFin]
  rfl

/-- The flat entry of a vector at the identity layout of `dot`, at the `j`-th point of
`h(nI * 1)`, is the entry `fromFin j`. -/
theorem getElem_flat_layout_id_dot (x : Tensor R I) (j : Fin (h(nI * 1) : Shape _).numel) :
    x.flat[((Layout.id h(nI * 1)) (fromFin (I := FinHTuple h(nI * 1)) j).val : Nat)]'
        (FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := I) (Fin.cast (by simp) j)] :=
  (getElem_layout_eq_fin (x.flat : Tensor R (Fin (nI * 1))) (Layout.id h(nI * 1))
    (fromFin j) (show Fin (nI * 1) from j) (layout_id_fromFin (nI * 1) j)).trans
    (getElem_flat_fin x _)

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

omit [LawfulRoundingROps R] in
/-- The `tensorDot` law for `x.dot y`, with the sums over `Fin nI` of the tensor entries. -/
theorem dot_entry_error_le (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    |toReal (x.dot y) - ∑ j : Fin nI, toReal (x[fromFin (I := I) j]) * toReal (y[fromFin (I := I) j])| ≤
      Rounding.gamma (unitRoundoff R) nI *
          ∑ j : Fin nI, |toReal (x[fromFin (I := I) j]) * toReal (y[fromFin (I := I) j])| +
        Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) nI := by
  have hd := LawfulRoundingTensorRingOps.tensorDot_error_le (Ks := Rs) (R := R)
    (x.flat : Tensor R (Fin (nI * 1))) (Layout.id h(nI * 1)) (y.flat : Tensor R (Fin (nI * 1)))
    (Layout.id h(nI * 1)) hfin (by simpa using hn)
  have hnum : (h(nI * 1) : Shape _).numel = nI := by simp
  have hs : ∀ f : R → R → ℝ, ∑ j : Fin (h(nI * 1) : Shape _).numel,
      (let j := fromFin (I := FinHTuple h(nI * 1)) j
       f (x.flat[((Layout.id h(nI * 1)) j.val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))
         (y.flat[((Layout.id h(nI * 1)) j.val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _))) =
      ∑ j : Fin nI, f (x[fromFin (I := I) j]) (y[fromFin (I := I) j]) := fun f =>
    Fintype.sum_equiv (finCongr hnum) _ _ fun j => by
      simp only [getElem_flat_layout_id_dot]
      rfl
  have e1 := hs fun a b => toReal a * toReal b
  have e2 := hs fun a b => |toReal a * toReal b|
  simp only at e1 e2
  refine le_of_eq_of_le ?_ (hd.trans_eq ?_)
  · exact congrArg (fun t => |toReal (x.dot y) - t|) e1.symm
  · refine (congrArg (fun t => Rounding.gamma (unitRoundoff R) (h(nI * 1) : Shape _).numel * t +
      Rounding.loopUnderflow (unitRoundoff R) (underflowBound R)
        (h(nI * 1) : Shape _).numel) e2).trans ?_
    rw [hnum]

omit [LawfulRoundingROps R] in
/-- Dot product against Mathlib's `dotProduct` (prototype `dot_err`):
`|fl(x·y) - x·y| ≤ γ N |x|·|y| + (1 + γ(N-1)) N η`, `N = nI`. -/
theorem dot_error_le (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    |toReal (x.dot y) - dotProduct (toRealVec x) (toRealVec y)| ≤
      Rounding.gamma (unitRoundoff R) nI *
          dotProduct (fun i => |toRealVec x i|) (fun i => |toRealVec y i|) +
        Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) nI := by
  simpa [dotProduct, abs_mul] using dot_entry_error_le x y hfin hn

/-- Backward form of `dot_error_le` (prototype `dot_backward`): `fl(x·y) = (x + Δx)·y + e` with
`|Δxᵢ| ≤ γ N |xᵢ|` and `|e| ≤ (1 + γ(N-1)) N η`. -/
theorem dot_backward (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    ∃ Δx : Fin nI → ℝ, (∀ i, |Δx i| ≤ Rounding.gamma (unitRoundoff R) nI * |toRealVec x i|) ∧
      ∃ e : ℝ, |e| ≤ Rounding.loopUnderflow (unitRoundoff R) (underflowBound R) nI ∧
        toReal (x.dot y) = dotProduct (toRealVec x + Δx) (toRealVec y) + e := by
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hγ := Rounding.gamma_nonneg hu hn
  have hD := Rounding.loopUnderflow_nonneg hu hη (Rounding.GammaValid.mono hu (Nat.sub_le nI 1) hn)
  obtain ⟨θ, hθ, e, he, hF⟩ := Real.exists_backward_of_forward
    (fun i => toRealVec x i * toRealVec y i) (toReal (x.dot y)) _ _ hγ hD
    (by simpa [dotProduct, abs_mul] using dot_error_le x y hfin hn)
  refine ⟨fun i => θ i * toRealVec x i, fun i => ?_, e, he, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)
  · rw [hF]
    simp only [dotProduct, Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end Dot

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
theorem matVecMul_entry_error_le (A : Tensor R (I × J))
    (x : Tensor R J) (i : Fin nI) (hfin : ROps.IsFinite ((A *ᵥ x)[fromFin (I := I) i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    |toReal (A *ᵥ x)[fromFin (I := I) i] -
        ∑ j : Fin nJ,
          toReal (A[fromFin (I := I) i, fromFin (I := J) j]) * toReal (x[fromFin (I := J) j])| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ∑ j : Fin nJ,
            |toReal (A[fromFin (I := I) i, fromFin (I := J) j])| * |toReal (x[fromFin (I := J) j])| +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  have hlaw := LawfulRoundingTensorRingOps.tensorGemv_error_le (Ks := Rs) (R := R) (1 : R) 0
    (rows := h(nI)) (cols := h(nJ))
    A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
    x.flat ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
    (Tensor.replicate (I := Fin (nI * 1)) (0 : R)) ((Layout.id h(nI)).cast h(nI) h(nI * 1))
    (by grind) ⟨h(i.1), i.2⟩ (by rwa [← getElem_matVecMul_eq_tensorGemv]) hn
  rw [← getElem_matVecMul_eq_tensorGemv] at hlaw
  simp only [LawfulRoundingROps.toReal_one, LawfulRoundingROps.toReal_zero, zero_mul, add_zero, one_mul, abs_one, abs_zero] at hlaw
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
`Matrix.matvec_err`): `|fl(A x)ᵢ - (A x)ᵢ| ≤ γ(N+2) (|A| |x|)ᵢ + Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) N 1`,
`N = nJ`. The constant is `γ(N+2)`, not `γN`, because `matVecMul` is `tensorGemv 1 0` with
`y = replicate 0`. -/
theorem matVecMul_error_le (A : Tensor R (I × J)) (x : Tensor R J)
    (i : Fin nI) (hfin : ROps.IsFinite ((A *ᵥ x)[fromFin (I := I) i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    |toRealVec (A *ᵥ x) i - (toRealMatrix A *ᵥ toRealVec x) i| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) i +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  simpa [Matrix.mulVec, dotProduct] using matVecMul_entry_error_le A x i hfin hn

open Matrix in
omit [ROps R] [TensorRingOps Rs R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R] in
private theorem matVecMul_abs_nonneg (A : Tensor R (I × J)) (x : Tensor R J) (i : Fin nI) :
    0 ≤ ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) i := by
  simp only [Matrix.mulVec, dotProduct]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

open Matrix in
/-- Sup-norm form of `matVecMul_error_le` (prototype `matvec_err_sup`). -/
theorem matVecMul_sup_error_le (A : Tensor R (I × J)) (x : Tensor R J)
    (hfin : ∀ i : Fin nI, ROps.IsFinite ((A *ᵥ x)[fromFin (I := I) i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    ‖toRealVec (A *ᵥ x) - toRealMatrix A *ᵥ toRealVec x‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|‖ +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := Rounding.gemvUnderflow_nonneg (N := nJ)
      (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
      (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
    (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hw : 0 ≤ ‖(toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine (matVecMul_error_le A x i (hfin i) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (norm_le_pi_norm _ i)

open Matrix in
/-- `EuclideanSpace` form of `matVecMul_error_le` (prototype `matvec_err_euclid`). -/
theorem matVecMul_euclidean_error_le (A : Tensor R (I × J))
    (x : Tensor R J)
    (hfin : ∀ i : Fin nI, ROps.IsFinite ((A *ᵥ x)[fromFin (I := I) i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    ‖(WithLp.toLp 2 (toRealVec (A *ᵥ x) - toRealMatrix A *ᵥ toRealVec x) :
        EuclideanSpace ℝ (Fin nI))‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(WithLp.toLp 2 ((toRealMatrix A).map abs *ᵥ fun j => |toRealVec x j|) :
            EuclideanSpace ℝ (Fin nI))‖ +
        Real.sqrt nI * Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 :=
  by
    have := EuclideanSpace.norm_le_of_abs_le _ _ _ _
        (Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn)
        (Rounding.gemvUnderflow_nonneg (N := nJ)
          (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
          (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
          (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn))
        (matVecMul_abs_nonneg A x)
        fun i => matVecMul_error_le A x i (hfin i) hn
    rwa [Fintype.card_fin] at this

open Matrix in
/-- Backward form of `matVecMul_error_le` (prototype `matvec_backward`): `fl(A x) = (A + ΔA) x + e`
with `|ΔAᵢⱼ| ≤ γ(N+2) |Aᵢⱼ|` and `|eᵢ| ≤ Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) N 1`, `N = nJ`. -/
theorem matVecMul_backward (A : Tensor R (I × J)) (x : Tensor R J)
    (hfin : ∀ i : Fin nI, ROps.IsFinite ((A *ᵥ x)[fromFin (I := I) i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    ∃ ΔA : Matrix (Fin nI) (Fin nJ) ℝ,
      (∀ i j, |ΔA i j| ≤ Rounding.gamma (unitRoundoff R) (nJ + 2) * |toRealMatrix A i j|) ∧
      ∃ e : Fin nI → ℝ, (∀ i, |e i| ≤ Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1) ∧
        toRealVec (A *ᵥ x) = (toRealMatrix A + ΔA) *ᵥ toRealVec x + e := by
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := Rounding.gemvUnderflow_nonneg (N := nJ)
      (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
      (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
    (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hrow : ∀ i : Fin nI, ∃ θ : Fin nJ → ℝ, (∀ j, |θ j| ≤ Rounding.gamma (unitRoundoff R) (nJ + 2)) ∧
      ∃ e : ℝ, |e| ≤ Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 ∧
        toRealVec (A *ᵥ x) i = ∑ j, toRealMatrix A i j * toRealVec x j * (1 + θ j) + e := fun i =>
    Real.exists_backward_of_forward (fun j => toRealMatrix A i j * toRealVec x j) _ _ _ hγ hη
      (by simpa [Matrix.mulVec, dotProduct, abs_mul] using matVecMul_error_le A x i (hfin i) hn)
  choose θ hθ e he hF using hrow
  refine ⟨Matrix.of fun i j => θ i j * toRealMatrix A i j, fun i j => ?_, e, he, ?_⟩
  · simp only [Matrix.of_apply]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ i j) (abs_nonneg _)
  · funext i
    rw [hF i]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.add_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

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
theorem matMul_entry_error_le (A : Tensor R (I × J))
    (B : Tensor R (J × K)) (i : Fin nI) (k : Fin nK)
    (hfin : ROps.IsFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    |toReal ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]) -
        ∑ j : Fin nJ, toReal (A[fromFin (I := I) i, fromFin (I := J) j]) *
          toReal (B[fromFin (I := J) j, fromFin (I := K) k])| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ∑ j : Fin nJ, |toReal (A[fromFin (I := I) i, fromFin (I := J) j])| *
            |toReal (B[fromFin (I := J) j, fromFin (I := K) k])| +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  have hlaw := LawfulRoundingTensorRingOps.tensorGemm_error_le (Ks := Rs) (R := R) (1 : R) 0
    (is := h(nI)) (js := h(nK)) (ks := h(nJ))
    A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
    B.flat ((Layout.rowMajor h(nJ, nK)).cast h(nJ, nK) h(nJ * nK * 1))
    (Tensor.replicate (I := Fin (nI * nK * 1)) (0 : R))
    ((Layout.rowMajor h(nI, nK)).cast h(nI, nK) h(nI * nK * 1))
    (by grind) ⟨h(i.1), i.2⟩ ⟨h(k.1), k.2⟩ (by rwa [← getElem_matMul_eq_tensorGemm]) hn
  rw [← getElem_matMul_eq_tensorGemm] at hlaw
  simp only [LawfulRoundingROps.toReal_one, LawfulRoundingROps.toReal_zero, zero_mul, add_zero, one_mul, abs_one, abs_zero] at hlaw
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
`matmul_err`): `|fl(A B)ᵢₖ - (A B)ᵢₖ| ≤ γ(N+2) (|A| |B|)ᵢₖ + Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) N 1`, `N = nJ`.
`matMul` is `tensorGemm 1 0` with `C = replicate 0`, hence `γ(N+2)`. -/
theorem matMul_error_le (A : Tensor R (I × J)) (B : Tensor R (J × K))
    (i : Fin nI) (k : Fin nK)
    (hfin : ROps.IsFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    |toRealMatrix (A *ᵥ B) i k - (toRealMatrix A * toRealMatrix B) i k| ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ((toRealMatrix A).map abs * (toRealMatrix B).map abs) i k +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  simpa [Matrix.mul_apply] using matMul_entry_error_le A B i k hfin hn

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
theorem matMul_sup_error_le (A : Tensor R (I × J)) (B : Tensor R (J × K))
    (hfin : ∀ (i : Fin nI) (k : Fin nK),
      ROps.IsFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    ‖toRealMatrix (A *ᵥ B) - toRealMatrix A * toRealMatrix B‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ +
        Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 := by
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := Rounding.gemvUnderflow_nonneg (N := nJ)
      (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
      (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
    (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hw : 0 ≤ ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ := norm_nonneg _
  refine (Matrix.norm_le_iff (by positivity)).2 fun i k => ?_
  rw [Real.norm_eq_abs, Matrix.sub_apply]
  refine (matMul_error_le A B i k (hfin i k) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (Matrix.norm_entry_le_entrywise_sup_norm _)

end Sup

section Frobenius

open scoped Matrix.Norms.Frobenius

open Matrix in
/-- Frobenius form of `matMul_error_le`: the Euclidean norm of the entries, the matrix analogue of
`matVecMul_euclidean_error_le`. -/
theorem matMul_frobenius_error_le (A : Tensor R (I × J))
    (B : Tensor R (J × K))
    (hfin : ∀ (i : Fin nI) (k : Fin nK),
      ROps.IsFinite ((A *ᵥ B)[fromFin (I := I) i, fromFin (I := K) k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    ‖toRealMatrix (A *ᵥ B) - toRealMatrix A * toRealMatrix B‖ ≤
      Rounding.gamma (unitRoundoff R) (nJ + 2) *
          ‖(toRealMatrix A).map abs * (toRealMatrix B).map abs‖ +
        Real.sqrt (nI * nK) * Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 :=
  by
    have := Matrix.frobenius_norm_le_of_abs_le _ _ _ _
        (Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn)
        (Rounding.gemvUnderflow_nonneg (N := nJ)
          (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
          (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
          (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn))
        (matMul_abs_nonneg A B)
        fun i k => matMul_error_le A B i k (hfin i k) hn
    rwa [Fintype.card_fin, Fintype.card_fin] at this

end Frobenius

end MatMul

end NumLean.Tensor
