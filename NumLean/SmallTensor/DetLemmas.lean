module

public import NumLean.SmallTensor.Det
public import NumLean.SmallTensor.Perm
public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Exact laws of `SmallTensor.det`, `inv` and `perm`

The laws of the determinant, the inverse and the permanent of `Det.lean` and `Perm.lean` at a
`CommRing` (a `Field` for the inverse), through the Mathlib matrix `matrixEquiv A` of
`Equiv.lean`:

* `detFn_eq_det`, `det_eq_det`: `det A = (matrixEquiv A).det`;
* `matrixEquiv_inv`, `matrixEquiv_matMul_inv`, `matrixEquiv_inv_matMul`: `inv A` is `(matrixEquiv A)⁻¹`,
  and the inverse of `A` for `det A ≠ 0` (with `ite_parity_eq`, the sign of a cofactor);
* `permFn_eq_permanent`, `perm_eq_permanent`, `perm_eq_sum_prod`: `perm A` is the permanent of
  `matrixEquiv A`, and `∑ σ, ∏ i, A[i, σ i]`.

They cannot be applied at `Float64`, which has no `CommRing` instance.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}


/-! ### Exact laws -/

section Exact

variable [CommRing R]

/-- Under `[CommRing R]`, `detFn n a` is the determinant of the matrix `a`. -/
theorem detFn_eq_det : ∀ {n : Nat} (a : Fin n → Fin n → R), detFn n a = (Matrix.of a).det
  | 0, a => by simp [detFn]
  | 1, a => by simp [detFn, Matrix.det_unique]
  | n + 2, a => by
    rw [detFn, unrolledAltSum_eq_sum, Matrix.det_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [detFn_eq_det, mul_assoc]
    rfl

/-- Under `[CommRing R]`, `det A` is the determinant of the Mathlib matrix of `A`. -/
theorem det_eq_det (A : SmallTensor R h(n, n)) : A.det = (matrixEquiv A).det := by
  rw [det_eq_detFn, detFn_eq_det]
  rfl

end Exact

/-! ### The inverse -/

section Inverse

variable [Field R]

/-- The sign of the cofactor at `(i, j)`, `r` or `-r` by the parity of `i + j`. -/
theorem ite_parity_eq (i j : Nat) (r : R) :
    (if (i + j) &&& 1 = 0 then r else -r) = (-1) ^ (j + i) * r := by
  rw [Nat.and_one_is_mod, Nat.add_comm i j]
  rcases Nat.even_or_odd (j + i) with h | h
  · simp [Nat.even_iff.mp h, h.neg_one_pow]
  · simp [Nat.odd_iff.mp h, h.neg_one_pow]

/-- Under `[Field R]`, `inv A` is the inverse of the Mathlib matrix of `A` (`0` if `A` is singular,
like `A⁻¹`, since `1 / 0 = 0`). -/
theorem matrixEquiv_inv (A : SmallTensor R h(n, n)) : matrixEquiv A.inv = (matrixEquiv A)⁻¹ := by
  rw [Matrix.inv_def, Ring.inverse_eq_inv', ← det_eq_det]
  match n, A with
  | 0, A => exact Subsingleton.elim _ _
  | 1, A =>
    ext i j
    fin_cases i; fin_cases j
    simp [inv, Matrix.adjugate_fin_one]
  | n + 2, A =>
    ext i j
    rw [Matrix.smul_apply, Matrix.adjugate_fin_succ_eq_det_submatrix]
    simp only [inv, matrixEquiv_apply, getElem_ofFn2, Fin.is_lt, Fin.eta, detUnrolled_eq_detFn,
      detFn_eq_det, ite_parity_eq]
    rw [smul_eq_mul, one_div]
    have : (Matrix.of fun k l => A[succAboveNat j k, succAboveNat i l]) =
        (matrixEquiv A).submatrix j.succAbove i.succAbove := by
      ext k l; simp [succAboveNat_eq]
    rw [this]
    ring

/-- For `A` with `det A ≠ 0`, `A (inv A)` is the identity. -/
theorem matrixEquiv_matMul_inv (A : SmallTensor R h(n, n)) (h : A.det ≠ 0) :
    matrixEquiv (A.matMul A.inv) = 1 := by
  rw [matrixEquiv_mul, matrixEquiv_inv, Matrix.mul_nonsing_inv]
  rw [← det_eq_det]
  exact isUnit_iff_ne_zero.mpr h

/-- For `A` with `det A ≠ 0`, `(inv A) A` is the identity. -/
theorem matrixEquiv_inv_matMul (A : SmallTensor R h(n, n)) (h : A.det ≠ 0) :
    matrixEquiv (A.inv.matMul A) = 1 := by
  rw [matrixEquiv_mul, matrixEquiv_inv, Matrix.nonsing_inv_mul]
  rw [← det_eq_det]
  exact isUnit_iff_ne_zero.mpr h

end Inverse

/-! ### Exact laws -/

section Exact

variable [CommRing R]

/-- Under `[CommRing R]`, `permFn n a` is the permanent of the matrix `a`. -/
theorem permFn_eq_permanent {n : Nat} (a : Fin n → Fin n → R) :
    permFn n a = (Matrix.of a).permanent :=
  match n, a with
  | 0, a => by simp [permFn_zero, Matrix.permanent_isEmpty]
  | 1, a => by simp [permFn_one, Matrix.permanent_unique]
  | n + 2, a => by
    rw [permFn_add_two, unrolledSum_eq_sum, Matrix.permanent_succ_row_zero]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [permFn_eq_permanent]
    rfl

/-- Under `[CommRing R]`, `perm A` is the permanent of the Mathlib matrix of `A`. -/
theorem perm_eq_permanent (A : SmallTensor R h(n, n)) : A.perm = (matrixEquiv A).permanent := by
  rw [perm_eq_permFn, permFn_eq_permanent]
  rfl

/-- Under `[CommRing R]`, `perm A` is `∑ σ, ∏ i, A[i, σ i]`. -/
theorem perm_eq_sum_prod (A : SmallTensor R h(n, n)) :
    A.perm = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A[(i : ℕ), (σ i : ℕ)] := by
  rw [perm_eq_permanent, ← Matrix.permanent_transpose]
  rfl

end Exact

end SmallTensor

end NumLean
