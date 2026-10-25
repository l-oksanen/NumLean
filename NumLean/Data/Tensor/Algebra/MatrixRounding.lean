module

public import NumLean.Mathlib.LinearAlgebra.Matrix.EntrywiseOrder
public import NumLean.Data.Tensor.Algebra.Equiv
public import NumLean.Data.Tensor.Algebra.Rounding
public import NumLean.Data.Scalars.Real.TensorRounding
public import NumLean.Interfaces.Rounding
public import NumLean.Mathlib.Analysis.Backward

@[expose] public section

/-!
# Real images of float tensors

`x.toRealVec` and `A.toRealMatrix` (`Data/Tensor/Algebra/ToRn.lean`) are the entrywise exact values
`toReal` of a vector and a matrix tensor over a float scalar `R`, as an `I → ℝ` and a
`Matrix I J ℝ`, indexed by the tensor's own index types. They are the `linearEquivFun` and
`matrixEquiv` images (at the `Array ℝ` storage of `ℝ`) of the entrywise `toReal` tensor
(`toRealVec_eq_linearEquivFun`, `toRealMatrix_eq_matrixEquiv` in `Equiv.lean`), so the exact
Mathlib specifications `A.mulVec x` and `A * B` apply to them. The matrix–vector and matrix–matrix
error theorems below are stated against these.

`Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) N 1` is the underflow term of the
`tensorGemv`/`tensorGemm` law at `α = 1`, `β = 0` (`matVecMul` and `matMul` are those kernels with
`y = replicate 0`).

`matVecMul_error_le` is the entrywise bound of `A *ᵥ x` against `A.toRealMatrix *ᵥ x.toRealVec`
(prototype `Matrix.matvec_err`), from the gemv law through the private `matVecMul_entry_error_le`,
which states it with sums over `Fin nJ` of the tensor entries at `fromFin` coordinates (likewise
`dot_entry_error_le` and `matMul_entry_error_le`); the public results are `I`-indexed and reindex
by `IndexType.sum_fromFin` and `IndexType.card_eq`. The statements name their constants with `let`:
`N` the summed length, `u`, `η`, `γ := Rounding.gamma u (N + 2)` and
`ε := Rounding.gemvUnderflow u η N 1`; `|A|` is the entrywise absolute value
(`Matrix.EntrywiseOrder`, `open scoped Matrix.EntrywiseOrder`) and Euclidean norms are the `ℓ²`
norms of `toLp 2 v : EuclideanSpace ℝ I`. The private index lemmas of section `IndexLemmas`
(`getElem_matVecMul_eq_tensorGemv`, `getElem_matMul_eq_tensorGemm` and the flat-entry lemmas
`getElem_flat_cast`, `getElem_flat_layout_id_cast`, `getElem_flat_rowMajor_cast`) read the law's flat
entries at the layouts of `matVecMul` and `matMul` as tensor entries. `matMul_error_le` is the
entrywise bound of `A *ᵥ B` against `A.toRealMatrix * B.toRealMatrix` (prototype `matmul_err`), from
the gemm law through `matMul_entry_error_le`.

The norm forms: `matVecMul_sup_error_le` (sup norm) and `matVecMul_euclidean_error_le`
(`EuclideanSpace`), `matMul_sup_error_le` (Mathlib's elementwise norm) and
`matMul_frobenius_error_le` (Frobenius norm), each with the underflow term scaled by the size of
the result. `dot_error_le` bounds `x.dot y` against Mathlib's `dotProduct`. The backward forms
`dot_backward` (`fl(x·y) = (x+Δx)·y + e`) and `matVecMul_backward` (`fl(Ax) = (A+ΔA)x + e`)
perturb the first operand entrywise relatively.
-/

namespace NumLean.Tensor

open Tensor IndexType

section IndexLemmas

open TensorRingOps

/-! ### Flat entries at the layouts of `matVecMul` and `matMul`

The exact index lemmas that read the flat entries of the `tensorGemv`/`tensorGemm` calls of
`matVecMul` and `matMul` as tensor entries. -/

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J L : Type} {nI nJ nL : Nat} [IndexType I nI] [IndexType J nJ] [IndexType L nL]

/-- The flat entry of a vector at a layout into `h(nI * 1)` whose value at `j` is `k` is the
entry `fromFin k`. -/
private theorem getElem_flat_of_layout_eq {r : Rank} {shape : Shape r} (x : Tensor R I)
    (xmap : Layout shape h(nI * 1)) (j : FinHTuple shape) (k : Fin nI)
    (hk : (xmap j.val : Nat) = k.val) :
    x.flat[(xmap j.val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := I) k] := by
  rw [getElem_eq_getElem_flat x]
  apply getElem_nat_congr
  simpa [toFin_fromFin] using hk

/-- The flat entry `j` of a vector of scalars, `j : Fin (nI * 1)`, is the entry `fromFin j`. -/
private theorem getElem_flat_cast (x : Tensor R I) (j : Fin nI) :
    x.flat[Fin.cast (Nat.mul_one nI).symm j] = x[fromFin (I := I) j] := by
  rw [getElem_eq_getElem_flat x, getElem_fin_eq_getElem_nat]
  apply getElem_nat_congr
  simp [toFin_fromFin]

/-- The flat view of a vector at the vector layout of `matVecMul` (the identity on `h(nJ)`, cast
to `h(nJ * 1)`) is the entry `fromFin j`. -/
private theorem getElem_flat_layout_id_cast (x : Tensor R J) (j : Fin nJ) :
    x.flat[(((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
        (fromFin (I := FinHTuple h(nJ)) j).val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      x[fromFin (I := J) j] :=
  getElem_flat_of_layout_eq x _ _ j (by
    simp [FinHTuple.fromFin_leaf, FinHTupleMap.cast, Layout.id, FinHTupleMap.id, HTuple.toScalar])

/-- The flat view of a matrix at the matrix layout of `matVecMul` (row-major on `h(nI, nJ)`, cast
to `h(nI * nJ * 1)`) is the entry `(fromFin i, fromFin j)`. -/
private theorem getElem_flat_rowMajor_cast (A : Tensor R (I × J)) (i : Fin nI) (j : Fin nJ) :
    A.flat[(((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (fromFin (I := FinHTuple h(nJ)) j)).val :
          Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) =
      A[fromFin (I := I) i, fromFin (I := J) j] := by
  rw [getElem_eq_getElem_flat A]
  apply getElem_nat_congr
  simp [FinHTuple.fromFin_leaf, toFin_fromFin, toFin_prod, Layout.rowMajor,
    FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
    HTuple.leaf_toScalar, FinHTuple.prod]

section

variable [RingOps R] [Star R] [TensorRingOps Rs R]

/-- Entry `fromFin i` of `A *ᵥ x` is entry `⟨h(i), _⟩` of the `tensorGemv` call of `matVecMul`,
at its output layout. -/
private theorem getElem_matVecMul_eq_tensorGemv (A : Tensor R (I × J)) (x : Tensor R J) (i : Fin nI) :
    (A *ᵥ x)[fromFin (I := I) i] =
      (tensorGemv (Ks := Rs) (K := R) (1 : R) 0 (rows := h(nI)) (cols := h(nJ))
        A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        x.flat ((Layout.id h(nJ)).cast h(nJ) h(nJ * 1))
        (Tensor.replicate (I := Fin (nI * 1)) (0 : R)) ((Layout.id h(nI)).cast h(nI) h(nI * 1))
        (by grind))[(((Layout.id h(nI)).cast h(nI) h(nI * 1))
          (⟨h(i.1), i.2⟩ : FinHTuple h(nI)).val : Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  simp only [VMul.vmul, matVecMul]
  rw [getElem_eq_getElem_flat]
  simp only [flat_ofFlat]
  apply getElem_nat_congr
  simp [toFin_fromFin, FinHTupleMap.cast, Layout.id, FinHTupleMap.id, HTuple.toScalar]

/-- Entry `(fromFin i, fromFin k)` of `A *ᵥ B` is entry `⟨h(i), _⟩.prod ⟨h(k), _⟩` of the
`tensorGemm` call of `matMul`, at its output layout. -/
private theorem getElem_matMul_eq_tensorGemm (A : Tensor R (I × J)) (B : Tensor R (J × L)) (i : Fin nI) (k : Fin nL) :
    (A *ᵥ B)[fromFin (I := I) i, fromFin (I := L) k] =
      (tensorGemm (Ks := Rs) (K := R) (1 : R) 0 (is := h(nI)) (js := h(nL)) (ks := h(nJ))
        A.flat ((Layout.rowMajor h(nI, nJ)).cast h(nI, nJ) h(nI * nJ * 1))
        B.flat ((Layout.rowMajor h(nJ, nL)).cast h(nJ, nL) h(nJ * nL * 1))
        (Tensor.replicate (I := Fin (nI * nL * 1)) (0 : R))
        ((Layout.rowMajor h(nI, nL)).cast h(nI, nL) h(nI * nL * 1))
        (by grind))[(((Layout.rowMajor h(nI, nL)).cast h(nI, nL) h(nI * nL * 1))
          ((⟨h(i.1), i.2⟩ : FinHTuple h(nI)).prod (⟨h(k.1), k.2⟩ : FinHTuple h(nL))).val :
            Nat)]'(FinHTupleMap.eval_toScalar_lt_fin _ _) := by
  simp only [VMul.vmul, matMul]
  rw [getElem_eq_getElem_flat]
  simp only [flat_ofFlat]
  apply getElem_nat_congr
  simp [toFin_fromFin, toFin_prod, Layout.rowMajor,
    FinHTupleMap.rowMajorMap, FinHTupleMap.cast, FinHTupleMap.eval, HTupleMap.eval_rowMajorMap,
    HTuple.leaf_toScalar, FinHTuple.prod]

end

end IndexLemmas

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
/-- Dot product against Mathlib's `dotProduct` (prototype `dot_err`):
`|fl(x·y) - x·y| ≤ γ N |x|·|y| + (1 + γ(N-1)) N η`, `N = nI`. -/
theorem dot_error_le (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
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

variable [LawfulRoundingROps R]

open Matrix in
/-- Backward form of `dot_error_le` (prototype `dot_backward`): `fl(x·y) = (x + Δx)·y + e` with
`|Δxᵢ| ≤ γ N |xᵢ|` and `|e| ≤ (1 + γ(N-1)) N η`. -/
theorem dot_backward (x y : Tensor R I) (hfin : ROps.IsFinite (x.dot y))
    (hn : Rounding.GammaValid (unitRoundoff R) nI) :
    let N := nI
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u N
    let ε := Rounding.loopUnderflow u η N
    ∃ Δx : I → ℝ, (∀ i, |Δx i| ≤ γ * |x.toRealVec i|) ∧
      ∃ e : ℝ, |e| ≤ ε ∧ toReal (x.dot y) = (x.toRealVec + Δx) ⬝ᵥ y.toRealVec + e := by
  dsimp only
  have hu := LawfulRoundingROps.unitRoundoff_nonneg (R := R)
  have hη := LawfulRoundingROps.underflowBound_nonneg (R := R)
  have hγ := Rounding.gamma_nonneg hu hn
  have hD := Rounding.loopUnderflow_nonneg hu hη (Rounding.GammaValid.mono hu (Nat.sub_le nI 1) hn)
  obtain ⟨θ, hθ, e, he, hF⟩ := Real.exists_backward_of_forward
    (fun i => x.toRealVec i * y.toRealVec i) (toReal (x.dot y)) _ _ hγ hD
    (by simpa [dotProduct, abs_mul] using dot_error_le x y hfin hn)
  refine ⟨fun i => θ i * x.toRealVec i, fun i => ?_, e, he, ?_⟩
  · rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ i) (abs_nonneg _)
  · rw [hF]
    simp only [dotProduct, Pi.add_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring

end Dot

section MatVecMulAbs

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  {I J : Type} {nI nJ : Nat} [IndexType I nI] [IndexType J nJ]

open Matrix in
open scoped Matrix.EntrywiseOrder in
private theorem matVecMul_abs_nonneg (A : Tensor R (I × J)) (x : Tensor R J) (i : I) :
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

/-- The `tensorGemv` law at `α = 1`, `β = 0` for entry `i` of `A *ᵥ x`, with the sums over
`Fin nJ` of the tensor entries. -/
private theorem matVecMul_entry_error_le (A : Tensor R (I × J))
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
    (by grind) ⟨h(i.1), i.2⟩ (by rwa [atLayout_def, ← getElem_matVecMul_eq_tensorGemv]) hn
  simp only [atLayout_def] at hlaw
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
open scoped Matrix.EntrywiseOrder in
/-- Entrywise error of `A *ᵥ x` against Mathlib's `toRealMatrix A *ᵥ toRealVec x` (prototype
`Matrix.matvec_err`): `|fl(A x)ᵢ - (A x)ᵢ| ≤ γ(N+2) (|A| |x|)ᵢ + gemvUnderflow u η N 1`, `N = nJ`.
The constant is `γ(N+2)`, not `γN`, because `matVecMul` is `tensorGemv 1 0` with
`y = replicate 0`. -/
theorem matVecMul_error_le (A : Tensor R (I × J)) (x : Tensor R J)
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
  have h := matVecMul_entry_error_le A x (toFin i) (by simpa using hfin) hn
  simp only [fromFin_toFin] at h
  rw [IndexType.sum_fromFin fun j => toReal (A[i, j]) * toReal (x[j]),
    IndexType.sum_fromFin fun j => |toReal (A[i, j])| * |toReal (x[j])|] at h
  simpa [Matrix.mulVec, dotProduct] using h

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Sup-norm form of `matVecMul_error_le` (prototype `matvec_err_sup`). -/
theorem matVecMul_sup_error_le (A : Tensor R (I × J)) (x : Tensor R J)
    (hfin : ∀ i : I, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖(A *ᵥ x).toRealVec - A.toRealMatrix *ᵥ x.toRealVec‖ ≤
      γ * ‖|A.toRealMatrix| *ᵥ |x.toRealVec|‖ + ε := by
  dsimp only
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := Rounding.gemvUnderflow_nonneg (N := nJ)
      (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
      (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
    (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hw : 0 ≤ ‖|A.toRealMatrix| *ᵥ |x.toRealVec|‖ := norm_nonneg _
  refine (pi_norm_le_iff_of_nonneg (by positivity)).2 fun i => ?_
  rw [Real.norm_eq_abs, Pi.sub_apply]
  refine (matVecMul_error_le A x i (hfin i) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (norm_le_pi_norm _ i)

open Matrix WithLp in
open scoped Matrix.EntrywiseOrder in
/-- `ℓ²` form of `matVecMul_error_le` (prototype `matvec_err_euclid`): the norms are those of
`EuclideanSpace ℝ I`, the points `toLp 2 v`. -/
theorem matVecMul_euclidean_error_le (A : Tensor R (I × J))
    (x : Tensor R J)
    (hfin : ∀ i : I, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖toLp 2 ((A *ᵥ x).toRealVec - A.toRealMatrix *ᵥ x.toRealVec)‖ ≤
      γ * ‖toLp 2 (|A.toRealMatrix| *ᵥ |x.toRealVec|)‖ + Real.sqrt nI * ε := by
  dsimp only
  have := EuclideanSpace.norm_le_of_abs_le _ _ _ _
      (Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn)
      (Rounding.gemvUnderflow_nonneg (N := nJ)
        (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
        (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
        (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn))
      (matVecMul_abs_nonneg A x)
      fun i => matVecMul_error_le A x i (hfin i) hn
  rwa [IndexType.card_eq (I := I)] at this

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Backward form of `matVecMul_error_le` (prototype `matvec_backward`): `fl(A x) = (A + ΔA) x + e`
with `|ΔAᵢⱼ| ≤ γ(N+2) |Aᵢⱼ|` and `|eᵢ| ≤ gemvUnderflow u η N 1`, `N = nJ`. -/
theorem matVecMul_backward (A : Tensor R (I × J)) (x : Tensor R J)
    (hfin : ∀ i : I, ROps.IsFinite ((A *ᵥ x)[i]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ∃ ΔA : Matrix I J ℝ, (∀ i j, |ΔA i j| ≤ γ * |A.toRealMatrix i j|) ∧
      ∃ e : I → ℝ, (∀ i, |e i| ≤ ε) ∧
        (A *ᵥ x).toRealVec = (A.toRealMatrix + ΔA) *ᵥ x.toRealVec + e := by
  dsimp only
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := Rounding.gemvUnderflow_nonneg (N := nJ)
      (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
      (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
    (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hrow : ∀ i : I, ∃ θ : J → ℝ,
      (∀ j, |θ j| ≤ Rounding.gamma (unitRoundoff R) (nJ + 2)) ∧
      ∃ e : ℝ, |e| ≤ Rounding.gemvUnderflow (unitRoundoff R) (underflowBound R) nJ 1 ∧
        (A *ᵥ x).toRealVec i = ∑ j, A.toRealMatrix i j * x.toRealVec j * (1 + θ j) + e := fun i =>
    Real.exists_backward_of_forward (fun j => A.toRealMatrix i j * x.toRealVec j) _ _ _ hγ hη
      (by simpa [Matrix.mulVec, dotProduct, abs_mul] using matVecMul_error_le A x i (hfin i) hn)
  choose θ hθ e he hF using hrow
  refine ⟨Matrix.of fun i j => θ i j * A.toRealMatrix i j, fun i j => ?_, e, he, ?_⟩
  · simp only [Matrix.of_apply]
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (hθ i j) (abs_nonneg _)
  · funext i
    rw [hF i]
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply, Matrix.add_apply, Matrix.of_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ => by ring

end MatVecMul

section MatMulAbs

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [ToReal R]
  {I J K : Type} {nI nJ nK : Nat} [IndexType I nI] [IndexType J nJ] [IndexType K nK]

open Matrix in
open scoped Matrix.EntrywiseOrder in
private theorem matMul_abs_nonneg (A : Tensor R (I × J)) (B : Tensor R (J × K)) (i : I)
    (k : K) : 0 ≤ (|A.toRealMatrix| * |B.toRealMatrix|) i k := by
  simp only [Matrix.mul_apply, Matrix.abs_apply]
  exact Finset.sum_nonneg fun _ _ => mul_nonneg (abs_nonneg _) (abs_nonneg _)

end MatMulAbs

section MatMul

open TensorRingOps

variable {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs]
  {I J K : Type} {nI nJ nK : Nat} [IndexType I nI] [IndexType J nJ] [IndexType K nK]

variable [ROps R] [TensorRingOps Rs R]

variable [ToReal R] [LawfulRoundingROps R] [LawfulRoundingTensorRingOps Rs R]

/-- The `tensorGemm` law at `α = 1`, `β = 0` for entry `(i, k)` of `A *ᵥ B`, with the sums over
`Fin nJ` of the tensor entries. -/
private theorem matMul_entry_error_le (A : Tensor R (I × J))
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
    (by grind) ⟨h(i.1), i.2⟩ ⟨h(k.1), k.2⟩ (by rwa [atLayout_def, ← getElem_matMul_eq_tensorGemm]) hn
  simp only [atLayout_def] at hlaw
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
open scoped Matrix.EntrywiseOrder in
/-- Entrywise error of `A *ᵥ B` against Mathlib's `toRealMatrix A * toRealMatrix B` (prototype
`matmul_err`): `|fl(A B)ᵢₖ - (A B)ᵢₖ| ≤ γ(N+2) (|A| |B|)ᵢₖ + gemvUnderflow u η N 1`, `N = nJ`.
`matMul` is `tensorGemm 1 0` with `C = replicate 0`, hence `γ(N+2)`. -/
theorem matMul_error_le (A : Tensor R (I × J)) (B : Tensor R (J × K))
    (i : I) (k : K)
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
  have h := matMul_entry_error_le A B (toFin i) (toFin k) (by simpa using hfin) hn
  simp only [fromFin_toFin] at h
  rw [IndexType.sum_fromFin fun j => toReal (A[i, j]) * toReal (B[j, k]),
    IndexType.sum_fromFin fun j => |toReal (A[i, j])| * |toReal (B[j, k])|] at h
  simpa [Matrix.mul_apply] using h

section Sup

open scoped Matrix.Norms.Elementwise

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Elementwise sup-norm form of `matMul_error_le` (prototype `matmul_err_sup`). -/
theorem matMul_sup_error_le (A : Tensor R (I × J)) (B : Tensor R (J × K))
    (hfin : ∀ (i : I) (k : K), ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖(A *ᵥ B).toRealMatrix - A.toRealMatrix * B.toRealMatrix‖ ≤
      γ * ‖|A.toRealMatrix| * |B.toRealMatrix|‖ + ε := by
  dsimp only
  have hγ := Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn
  have hη := Rounding.gemvUnderflow_nonneg (N := nJ)
      (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
      (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
    (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn)
  have hw : 0 ≤ ‖|A.toRealMatrix| * |B.toRealMatrix|‖ := norm_nonneg _
  refine (Matrix.norm_le_iff (by positivity)).2 fun i k => ?_
  rw [Real.norm_eq_abs, Matrix.sub_apply]
  refine (matMul_error_le A B i k (hfin i k) hn).trans ?_
  gcongr
  exact (Real.le_norm_self _).trans (Matrix.norm_entry_le_entrywise_sup_norm _)

end Sup

section Frobenius

open scoped Matrix.Norms.Frobenius

open Matrix in
open scoped Matrix.EntrywiseOrder in
/-- Frobenius form of `matMul_error_le`: the Euclidean norm of the entries, the matrix analogue of
`matVecMul_euclidean_error_le`. -/
theorem matMul_frobenius_error_le (A : Tensor R (I × J))
    (B : Tensor R (J × K))
    (hfin : ∀ (i : I) (k : K), ROps.IsFinite ((A *ᵥ B)[i, k]))
    (hn : Rounding.GammaValid (unitRoundoff R) (nJ + 2)) :
    let N := nJ
    let u := unitRoundoff R
    let η := underflowBound R
    let γ := Rounding.gamma u (N + 2)
    let ε := Rounding.gemvUnderflow u η N 1
    ‖(A *ᵥ B).toRealMatrix - A.toRealMatrix * B.toRealMatrix‖ ≤
      γ * ‖|A.toRealMatrix| * |B.toRealMatrix|‖ + Real.sqrt (nI * nK) * ε := by
  dsimp only
  have := Matrix.frobenius_norm_le_of_abs_le _ _ _ _
      (Rounding.gamma_nonneg (LawfulRoundingROps.unitRoundoff_nonneg (R := R)) hn)
      (Rounding.gemvUnderflow_nonneg (N := nJ)
        (LawfulRoundingROps.unitRoundoff_nonneg (R := R))
        (LawfulRoundingROps.underflowBound_nonneg (R := R)) zero_le_one
        (Rounding.GammaValid.mono LawfulRoundingROps.unitRoundoff_nonneg (by omega) hn))
      (matMul_abs_nonneg A B)
      fun i k => matMul_error_le A B i k (hfin i k) hn
  rwa [IndexType.card_eq (I := I), IndexType.card_eq (I := K)] at this

end Frobenius

end MatMul

end NumLean.Tensor
