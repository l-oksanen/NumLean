/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.Sum
public import NumLean.SmallTensor.Notation
public import NumLean.Scalar.ROps
public import NumLean.Algebra.Normed
public import NumLean.SmallTensor.LinAlg
public import NumLean.SmallTensor.Module
public import Mathlib.LinearAlgebra.Matrix.Trace
public import NumLean.SmallTensor.Equiv
public import NumLean.SmallTensor.Internal.AdaptiveFloatDet
public import NumLean.Scalar.AdaptiveFloat.InputRange
public import NumLean.Scalar.AdaptiveFloat.Spec
public import NumLean.Scalar.AdaptiveFloat.Ops
public import NumLean.SmallTensor.Scalars
public import NumLean.Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.CrossProduct
public import NumLean.SmallTensor.OperationsLemmas

/-!
# Lemmas of linear algebra on small tensors

The theorems about `SmallTensor/LinAlg.lean` and `SmallTensor/Equiv.lean`, in the namespace
`NumLean.SmallTensor.Lemmas`:

* the entry formulas of the contractions and of `det`, `perm`, `cross`;
* the entry-coordinate equivalences (`vecEquiv`, `matrixEquiv`) applied, and the contractions as
  Mathlib's `dotProduct`, `mulVec`, `vecMul`, `*` through them;
* the exact laws at a commutative ring: `det_eq_det` (Mathlib's `Matrix.det`), `perm_eq_permanent`,
  `perm_eq_sum_prod`, the inverse, the cross-product laws;
* the exact `AdaptiveFloat` determinant;
* the maps through a ring homomorphism (`map_det`, `map_perm`, `map_dot`, `map_cross`) and the exact
  rational value (`toReal_det`, `toReal_perm`, `toReal_dot`, `toReal_cross`).
-/

@[expose] public section

open NumLean.AdaptiveFloat.Lemmas NumLean.InputRange.Lemmas

open NumLean.SmallTensor.Lemmas

namespace NumLean

open Tensor

/-! ## Contractions -/

section Contractions

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {m n k : Nat}

section Products

variable [Add R] [Mul R] [Zero R]

theorem inner_eq_dot (x y : R^⟦n⟧) :
    inner R x y = dot x y := rfl

@[simp] theorem getElem_matVecMul (A : R^⟦m, n⟧)
    (v : R^⟦n⟧) (i : ℕ) (hi : i < m) :
    (A.matVecMul v)[i] = unrolledSum fun (j : Fin n) => A[i, (j : ℕ)] * v[(j : ℕ)] := by
  simp [matVecMul]

@[simp] theorem getElem_matMul (A : R^⟦m, k⟧)
    (B : R^⟦k, n⟧) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (A.matMul B)[i, j] = unrolledSum fun (l : Fin k) => A[i, (l : ℕ)] * B[(l : ℕ), j] := by
  simp [matMul, hi, hj]

end Products

section Norm

variable [ROps R]

theorem rnorm_eq_norm (x : R^⟦n⟧) : RNorm.rnorm x = norm x := rfl

end Norm

section Outer

variable [Mul R]

@[simp] theorem getElem_outer (u : R^⟦m⟧) (v : R^⟦n⟧) (i j : ℕ)
    (hi : i < m) (hj : j < n) : (outer u v)[i, j] = u[i] * v[j] := by
  simp [outer, hi, hj]

end Outer

@[simp] theorem getElem_transpose (A : R^⟦m, n⟧) (j i : ℕ) (hj : j < n) (hi : i < m) :
    (transpose A)[j, i] = A[i, j] := by
  simp [transpose, hi, hj]

end SmallTensor.Lemmas

end Contractions

/-! ## The determinant -/

section Det

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

theorem succAboveNat_eq (j : Fin (n + 1)) (k : Fin n) : succAboveNat j k = j.succAbove k := by
  unfold succAboveNat
  split <;> rename_i h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; rfl

section Laplace

variable [Add R] [Sub R] [Mul R] [Zero R]

section WithOne

variable [One R]

/-! ### The dispatch is the recursion -/

/-- The Laplace step applied to `detFn (n + 1)` is `detFn (n + 2)`. -/
theorem detStep_detFn : detStep (detFn (n + 1)) = (detFn (n + 2) : _ → R) := by
  funext a
  simp only [detStep, detFn, inline, succAboveNat_eq, Fin.zero_eta]
  rfl

theorem detUnrolled_two (a : Fin 2 → Fin 2 → R) : detUnrolled 2 a = detStep (detFn 1) a := rfl

theorem detUnrolled_three (a : Fin 3 → Fin 3 → R) :
    detUnrolled 3 a = detStep (detStep (detFn 1)) a := rfl

theorem detUnrolled_four (a : Fin 4 → Fin 4 → R) :
    detUnrolled 4 a = detStep (detStep (detStep (detFn 1))) a := rfl

theorem detUnrolled_eq_detFn (a : Fin n → Fin n → R) : detUnrolled n a = detFn n a := by
  match n with
  | 0 => rfl
  | 1 => rfl
  | 2 => rw [detUnrolled_two, detStep_detFn]
  | 3 => rw [detUnrolled_three, detStep_detFn, detStep_detFn]
  | 4 => rw [detUnrolled_four, detStep_detFn, detStep_detFn, detStep_detFn]
  | n + 5 => rfl

theorem det_eq_detFn (A : R^⟦n, n⟧) : A.det = detFn n fun i j => A[i, j] :=
  detUnrolled_eq_detFn _

end WithOne

end Laplace

end SmallTensor.Lemmas

end Det

/-! ## The permanent -/

section Perm

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

section Recursion

variable [Add R] [Mul R] [Zero R] [One R]

/-! ### The recursion -/

theorem permFn_zero (a : Fin 0 → Fin 0 → R) : permFn 0 a = 1 := rfl

theorem permFn_one (a : Fin 1 → Fin 1 → R) : permFn 1 a = a 0 0 := rfl

/-- The recursion of `permFn`, in readable form. -/
theorem permFn_add_two (a : Fin (n + 2) → Fin (n + 2) → R) :
    permFn (n + 2) a = unrolledSum fun j : Fin (n + 2) =>
      a 0 j * permFn (n + 1) (fun i k => a i.succ (j.succAbove k)) := by
  let := addAsSub (R := R)
  unfold permFn
  rw [detFn, unrolledAltSum_addAsSub]

theorem perm_eq_permFn (A : R^⟦n, n⟧) : A.perm = permFn n fun i j => A[i, j] :=
  letI := addAsSub (R := R)
  detUnrolled_eq_detFn _

end Recursion

end SmallTensor.Lemmas

end Perm

/-! ## The cross product -/

section Cross

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

section Cross

variable [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R]

@[simp] theorem getElem_crossFn (a : Fin n → Fin (n + 1) → R) (j : ℕ) (hj : j < n + 1) :
    (crossFn n a)[j] = cofactorFn n a ⟨j, hj⟩ :=
  getElem_ofFn1 _ _ _

theorem getElem_cross (A : R^⟦n, n + 1⟧) (j : ℕ) (hj : j < n + 1) :
    (cross A)[j] = cofactorFn n (fun i k => A[i, k]) ⟨j, hj⟩ :=
  getElem_crossFn _ _ _

/-- The binary form is the general one at the matrix with rows `u` and `v`. -/
theorem cross₃_eq_cross (u v : R^⟦3⟧) :
    cross₃ u v = cross (⊞ i j => if i.val = 0 then u[j.val] else v[j.val] : R^⟦2, 3⟧) := by
  unfold cross₃ cross
  congr
  funext i j
  simp [i.isLt, j.isLt]

end Cross

/-! ### Rows and appended rows -/

section Rows

variable {m : Nat}

@[simp] theorem getElem_row (A : R^⟦m, n⟧) (i : Fin m) (j : ℕ) (hj : j < n) :
    (row A i)[j] = A[i.val, j] :=
  getElem_ofFn1 _ _ _

@[simp] theorem getElem_snocRow_last (A : R^⟦m, n⟧) (w : R^⟦n⟧) (j : ℕ)
    (hj : j < n) : (snocRow A w)[m, j] = w[j] := by
  rw [snocRow, getElem_ofFn2 _ _ _ (Nat.lt_succ_self m) hj]
  simp

@[simp] theorem getElem_snocRow_castSucc (A : R^⟦m, n⟧) (w : R^⟦n⟧) (i j : ℕ)
    (hi : i < m) (hj : j < n) : (snocRow A w)[i, j] = A[i, j] := by
  rw [snocRow, getElem_ofFn2 _ _ _ (by omega) hj]
  simp [hi]

end Rows

end SmallTensor.Lemmas

end Cross

/-! ## The entry-coordinate equivalences -/

section Equiv

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}
  {m n k : Nat}

/-! ### The entries -/

@[simp] theorem equivFun_apply (x : SmallTensor R s) (i : FinHTuple s) : equivFun x i = x[i] := rfl

@[simp] theorem equivFun_symm_apply (f : FinHTuple s → R) : equivFun.symm f = ofFn f := rfl

/-! ### The linear equivalences -/

section Linear

variable [CommRing R]

theorem linearEquivFun_toEquiv :
    (linearEquivFun : SmallTensor R s ≃ₗ[R] (FinHTuple s → R)).toEquiv = equivFun := rfl

@[simp] theorem linearEquivFun_apply (x : SmallTensor R s) (i : FinHTuple s) :
    linearEquivFun x i = x[i] := rfl

@[simp] theorem linearEquivFun_symm_apply (f : FinHTuple s → R) :
    linearEquivFun.symm f = ofFn f := rfl

@[simp] theorem vecEquiv_apply (x : R^⟦n⟧) (i : Fin n) : vecEquiv x i = x[(i : ℕ)] := rfl

@[simp] theorem matrixEquiv_apply (A : R^⟦m, n⟧) (i : Fin m) (j : Fin n) :
    matrixEquiv A i j = A[(i : ℕ), (j : ℕ)] := rfl

theorem matrixEquiv_transpose (A : R^⟦m, n⟧) :
    matrixEquiv (transpose A) = (matrixEquiv A)ᵀ :=
  Matrix.ext fun i j => getElem_transpose A i j i.2 j.2

theorem matrixEquiv_outer (u : R^⟦m⟧) (v : R^⟦n⟧) :
    matrixEquiv (outer u v) = Matrix.vecMulVec (vecEquiv u) (vecEquiv v) :=
  Matrix.ext fun i j => (getElem_outer u v i j i.2 j.2).trans (Matrix.vecMulVec_apply ..).symm

/-- The component `a` of a finite sum of small vectors is the sum of the components. -/
theorem getElem_sum {ι : Type*} (t : Finset ι) (f : ι → R^⟦m⟧) (a : Fin m) :
    (∑ k ∈ t, f k)[(a : ℕ)] = ∑ k ∈ t, (f k)[(a : ℕ)] := by
  have h := congrFun (map_sum (vecEquiv (R := R) (n := m)) f t) a
  simpa only [vecEquiv_apply, Finset.sum_apply] using h

end Linear

end SmallTensor.Lemmas

end Equiv

/-! ## Contractions as Mathlib matrix operations

The contractions of `LinAlg.lean` (`dot`, `matVecMul`, `matMul`, `trace`, `ddot`) at a `CommRing`:
their sum forms, and their images under `vecEquiv` and `matrixEquiv` of `Equiv.lean` as Mathlib's
`⬝ᵥ`, `*ᵥ`, `*` and `Matrix.trace`. They cannot be applied at `Float64`, which has no `CommRing`
instance; the componentwise laws that hold at floats are the `getElem_*` laws of `Operations.lean` and
`LinAlg.lean`. The file serves `LinAlg.lean` and `Equiv.lean`. -/

section Matrix

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {r : Rank} {s : Shape r}
  {m n k : Nat}

section Exact

variable [CommRing R]

theorem dot_eq_sum (x y : R^⟦n⟧) :
    x.dot y = ∑ i : Fin n, x[i] * y[i] := by
  simp [dot]

theorem dot_eq_dotProduct (x y : R^⟦n⟧) : x.dot y = vecEquiv x ⬝ᵥ vecEquiv y := by
  simp [dot_eq_sum, dotProduct]

theorem getElem_matVecMul_eq_sum (A : R^⟦m, n⟧) (v : R^⟦n⟧) (i : ℕ)
    (hi : i < m) : (A.matVecMul v)[i] = ∑ j : Fin n, A[i, (j : ℕ)] * v[(j : ℕ)] :=
  (getElem_matVecMul A v i hi).trans (unrolledSum_eq_sum _)

theorem matrixEquiv_mulVec (A : R^⟦m, n⟧) (v : R^⟦n⟧) :
    vecEquiv (A.matVecMul v) = matrixEquiv A *ᵥ vecEquiv v :=
  funext fun i => getElem_matVecMul_eq_sum A v i i.2

/-- The product of the zero block with a small vector is `0`. -/
theorem matVecMul_zero_left (y : R^⟦n⟧) : (0 : R^⟦m, n⟧).matVecMul y = 0 :=
  vecEquiv.injective (by
    rw [matrixEquiv_mulVec, map_zero, Matrix.zero_mulVec, map_zero])

/-- The product of the transposed zero block with a small vector is `0`. -/
theorem transpose_matVecMul_zero_left (y : R^⟦m⟧) :
    (transpose (0 : R^⟦m, n⟧)).matVecMul y = 0 :=
  vecEquiv.injective (by
    rw [matrixEquiv_mulVec, matrixEquiv_transpose, map_zero, Matrix.transpose_zero,
      Matrix.zero_mulVec, map_zero])

theorem getElem_matMul_eq_sum (A : R^⟦m, k⟧) (B : R^⟦k, n⟧) (i j : ℕ)
    (hi : i < m) (hj : j < n) :
    (A.matMul B)[i, j] = ∑ l : Fin k, A[i, (l : ℕ)] * B[(l : ℕ), j] :=
  (getElem_matMul A B i j hi hj).trans (unrolledSum_eq_sum _)

theorem matrixEquiv_mul (A : R^⟦m, k⟧) (B : R^⟦k, n⟧) :
    matrixEquiv (A.matMul B) = matrixEquiv A * matrixEquiv B :=
  Matrix.ext fun i j => getElem_matMul_eq_sum A B i j i.2 j.2

theorem trace_eq_trace (A : R^⟦n, n⟧) : A.trace = (matrixEquiv A).trace := by
  simp [trace, Matrix.trace]

theorem ddot_eq_sum (A B : R^⟦m, n⟧) :
    A.ddot B = ∑ i : Fin m, ∑ j : Fin n, A[i, j] * B[i, j] := by
  simp [ddot]

theorem ddot_eq_trace (A B : R^⟦m, n⟧) :
    A.ddot B = ((matrixEquiv A)ᵀ * matrixEquiv B).trace := by
  rw [ddot_eq_sum, Matrix.trace, Finset.sum_comm]
  simp [Matrix.mul_apply]

end Exact

end SmallTensor.Lemmas

end Matrix

/-! ## The exact laws of `det`, `perm` and `inv`

The laws of the determinant, the inverse and the permanent of `LinAlg.lean` and `LinAlg.lean` at a
`CommRing` (a `Field` for the inverse), through the Mathlib matrix `matrixEquiv A` of
`Equiv.lean`:

* `detFn_eq_det`, `det_eq_det`: `det A = (matrixEquiv A).det`;
* `matrixEquiv_inv`, `matrixEquiv_matMul_inv`, `matrixEquiv_inv_matMul`: `inv A` is `(matrixEquiv A)⁻¹`,
  and the inverse of `A` for `det A ≠ 0` (with `ite_parity_eq`, the sign of a cofactor);
* `permFn_eq_permanent`, `perm_eq_permanent`, `perm_eq_sum_prod`: `perm A` is the permanent of
  `matrixEquiv A`, and `∑ σ, ∏ i, A[i, σ i]`.

They cannot be applied at `Float64`, which has no `CommRing` instance. The file serves `LinAlg.lean` and
`LinAlg.lean`.

At `AdaptiveFloat F` there is no `CommRing`, and the exact results are stated for the image in `ℝ`:
for a matrix `A` with `EntriesWithin r A` (every entry `Within r.magExp r.gridExp`) under
`r.SupportsDegree F n`, `det A` and `perm A` are nonoverlapping, `Within (r.detMagExp n) (n * r.gridExp)`
for `n ≥ 1` (`within_det`, `within_perm`), and their values are the determinant and the permanent of
`matrixEquiv A.toReal` (`eval_det`, `eval_perm`); `sign_det` and `size_det_eq_zero_iff` follow. The
Laplace induction is in `Internal/AdaptiveFloatDet.lean`. -/

section DetLaws

open Tensor FinHTuple

namespace SmallTensor.Lemmas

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
theorem det_eq_det (A : R^⟦n, n⟧) : A.det = (matrixEquiv A).det := by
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
theorem matrixEquiv_inv (A : R^⟦n, n⟧) : matrixEquiv A.inv = (matrixEquiv A)⁻¹ := by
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
theorem matrixEquiv_matMul_inv (A : R^⟦n, n⟧) (h : A.det ≠ 0) :
    matrixEquiv (A.matMul A.inv) = 1 := by
  rw [matrixEquiv_mul, matrixEquiv_inv, Matrix.mul_nonsing_inv]
  rw [← det_eq_det]
  exact isUnit_iff_ne_zero.mpr h

/-- For `A` with `det A ≠ 0`, `(inv A) A` is the identity. -/
theorem matrixEquiv_inv_matMul (A : R^⟦n, n⟧) (h : A.det ≠ 0) :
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
theorem perm_eq_permanent (A : R^⟦n, n⟧) : A.perm = (matrixEquiv A).permanent := by
  rw [perm_eq_permFn, permFn_eq_permanent]
  rfl

/-- Under `[CommRing R]`, `perm A` is `∑ σ, ∏ i, A[i, σ i]`. -/
theorem perm_eq_sum_prod (A : R^⟦n, n⟧) :
    A.perm = ∑ σ : Equiv.Perm (Fin n), ∏ i : Fin n, A[(i : ℕ), (σ i : ℕ)] := by
  rw [perm_eq_permanent, ← Matrix.permanent_transpose]
  rfl

end Exact

end SmallTensor.Lemmas

namespace AdaptiveFloat

open Tensor FinHTuple

/-! ### The exact determinant and permanent at `AdaptiveFloat` -/

variable {F : Type} {b : ℕ} [ByteRepr F b] [NeZero b] [ROps F] [IEEEBinary F]

variable {r : InputRange}

/-- The entries of `A` are `Within r.magExp r.gridExp`: the hypothesis of the exact determinant. -/
def EntriesWithin {n : ℕ} (r : InputRange) (A : (AdaptiveFloat F)^⟦n, n⟧) : Prop :=
  ∀ (i j : ℕ) (hi : i < n) (hj : j < n), Within r.magExp r.gridExp (A[i, j])

variable {n : ℕ} {A : (AdaptiveFloat F)^⟦n, n⟧}

/-- **The grading of the exact determinant**: for `n ≥ 1`, `det A` is
`Within (r.detMagExp n) (n * r.gridExp)`. At `n = 0`, `det A = 1`, which is not on that range. -/
theorem Lemmas.within_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) (hn : 1 ≤ n) :
    Within (r.detMagExp n) (n * r.gridExp) A.det := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [SmallTensor.Lemmas.det_eq_detFn]
  exact (detFn_spec hr _ fun i j => hA i j i.2 j.2).1

open NumLean.AdaptiveFloat.Lemmas

/-- **The exact determinant**: the value of `det A` is the determinant of the image of `A` in `ℝ`,
for every `n`. -/
theorem Lemmas.eval_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.eval = (SmallTensor.matrixEquiv A.toReal).det := by
  rw [SmallTensor.Lemmas.det_eq_detFn]
  cases n with
  | zero =>
    show (1 : AdaptiveFloat F).eval = _
    rw [eval_one]
    simp
  | succ m =>
    rw [(detFn_spec hr (fun i j => A[(i, j)]) fun i j => hA i j i.2 j.2).2]
    congr 1

/-- The components of `det A` are nonoverlapping, for every `n`. -/
theorem Lemmas.nonoverlapping_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.Nonoverlapping := by
  cases n with
  | zero =>
    rw [SmallTensor.Lemmas.det_eq_detFn]
    exact nonoverlapping_one
  | succ m => exact (within_det hA hr (by omega)).nonoverlapping

/-- The sign of `det A` is the exact sign of the determinant of the image of `A` in `ℝ`. -/
theorem Lemmas.sign_det (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.sign = SignType.sign (SmallTensor.matrixEquiv A.toReal).det := by
  rw [sign_eq_sign_eval (nonoverlapping_det hA hr), eval_det hA hr]

/-- An exactly singular matrix, and only such a matrix, gives the empty value. -/
theorem Lemmas.size_det_eq_zero_iff (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.det.size = 0 ↔ (SmallTensor.matrixEquiv A.toReal).det = 0 := by
  rw [← eval_det hA hr, eval_eq_zero_iff (nonoverlapping_det hA hr)]

/-- **The grading of the exact permanent**: for `n ≥ 1`, `perm A` is
`Within (r.detMagExp n) (n * r.gridExp)`. At `n = 0`, `perm A = 1`, which is not on that range. -/
theorem Lemmas.within_perm (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) (hn : 1 ≤ n) :
    Within (r.detMagExp n) (n * r.gridExp) A.perm := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [SmallTensor.Lemmas.perm_eq_permFn]
  exact (permFn_spec hr _ fun i j => hA i j i.2 j.2).1

/-- **The exact permanent**: the value of `perm A` is the permanent of the image of `A` in `ℝ`, for
every `n`. -/
theorem Lemmas.eval_perm (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.perm.eval = (SmallTensor.matrixEquiv A.toReal).permanent := by
  rw [SmallTensor.Lemmas.perm_eq_permFn]
  cases n with
  | zero =>
    show (1 : AdaptiveFloat F).eval = _
    rw [eval_one]
    simp [Matrix.permanent_isEmpty]
  | succ m =>
    rw [(permFn_spec hr (fun i j => A[(i, j)]) fun i j => hA i j i.2 j.2).2]
    congr 1

/-- The components of `perm A` are nonoverlapping, for every `n`. -/
theorem Lemmas.nonoverlapping_perm (hA : EntriesWithin r A) (hr : r.SupportsDegree F n) :
    A.perm.Nonoverlapping := by
  cases n with
  | zero =>
    rw [SmallTensor.Lemmas.perm_eq_permFn]
    exact nonoverlapping_one
  | succ m => exact (within_perm hA hr (by omega)).nonoverlapping

end AdaptiveFloat

end DetLaws

/-! ## The laws of the cross product

The laws of the cross product of `LinAlg.lean` at a `CommRing`:

* `cofactorFn_eq`: the component law, `cofactorFn n a j` is `(-1)^(n + j)` times the determinant
  without column `j` (with `swapFirstTwo_eq`, the swap of the first two columns as a permutation);
* `dot_cross`: `dot (cross A) w` is the determinant of the matrix with the rows of `A` and `w`
  last, and `dot_cross_row`: `cross A` is orthogonal to every row of `A` (with
  `matrixEquiv_snocRow_last` and `matrixEquiv_snocRow_castSucc`, the rows of `snocRow` in
  `matrixEquiv`);
* `vecEquiv_cross₃`: at `n = 2`, `cross₃` is Mathlib's `⨯₃`.

They cannot be applied at `Float64`, which has no `CommRing` instance. The file serves `LinAlg.lean`. -/

section CrossLaws

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor.Lemmas

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

theorem swapFirstTwo_eq {n : Nat} (k : Fin (n + 2)) : swapFirstTwo k = Equiv.swap 0 1 k := by
  unfold swapFirstTwo
  by_cases h0 : k.val = 0
  · have : k = 0 := Fin.ext h0
    subst this; simp
  · by_cases h1 : k.val = 1
    · have : k = 1 := Fin.ext h1
      subst this; simp
    · simp only [h0, h1, ↓reduceIte]
      refine (Equiv.swap_apply_of_ne_of_ne ?_ ?_).symm
      · intro h; exact h0 (by simp [h])
      · intro h; exact h1 (by simp [h])

/-! ### Exact laws -/

section Exact

variable [CommRing R]

/-- Under `[CommRing R]`, the cofactor at `j` is `(-1)^(n + j)` times the determinant without
column `j`. -/
theorem cofactorFn_eq (n : Nat) (a : Fin n → Fin (n + 1) → R) (j : Fin (n + 1)) :
    cofactorFn n a j =
      (-1) ^ (n + j.val) * ((Matrix.of a).submatrix id j.succAbove).det :=
  match n, a, j with
  | 0, a, j => by
    have : j = 0 := Fin.eq_zero j
    subst this
    simp [cofactorFn]
  | 1, a, j => by
    simp only [cofactorFn, inline, succAboveNat_eq, Nat.and_one_is_mod]
    rcases Nat.even_or_odd (1 + j.val) with h | h
    · simp only [Nat.even_iff.mp h, ↓reduceIte, h.neg_one_pow]
      simp [Matrix.det_unique]
    · simp only [Nat.odd_iff.mp h, Nat.one_ne_zero, ↓reduceIte, h.neg_one_pow]
      simp [Matrix.det_unique]
  | n + 2, a, j => by
    simp only [cofactorFn, inline, succAboveNat_eq, Nat.and_one_is_mod, detUnrolled_eq_detFn,
      detFn_eq_det]
    rcases Nat.even_or_odd (n + j.val) with h | h
    · have h2 : Even (n + 2 + j.val) := by
        have : n + 2 + j.val = (n + j.val) + 2 := by omega
        rw [this]; exact h.add even_two
      simp only [Nat.even_iff.mp h, ↓reduceIte, h2.neg_one_pow, one_mul]
      rfl
    · have h2 : Odd (n + 2 + j.val) := by
        have : n + 2 + j.val = (n + j.val) + 2 := by omega
        rw [this]; exact h.add_even even_two
      simp only [Nat.odd_iff.mp h, Nat.one_ne_zero, ↓reduceIte, h2.neg_one_pow]
      have := Matrix.det_permute' (Equiv.swap (0 : Fin (n + 2)) 1)
        ((Matrix.of a).submatrix id j.succAbove)
      simp only [swapFirstTwo_eq]
      convert this using 2
      all_goals first | rfl | simp

@[simp] theorem matrixEquiv_snocRow_last (A : R^⟦n, m⟧) (w : R^⟦m⟧) (j : Fin m) :
    matrixEquiv (snocRow A w) (Fin.last n) j = w[(j : ℕ)] := by
  simp [matrixEquiv_apply]

@[simp] theorem matrixEquiv_snocRow_castSucc (A : R^⟦n, m⟧) (w : R^⟦m⟧)
    (i : Fin n) (j : Fin m) :
    matrixEquiv (snocRow A w) i.castSucc j = A[(i : ℕ), (j : ℕ)] := by
  simp [matrixEquiv_apply]

/-- `dot (cross A) w` is the determinant of the matrix with the rows of `A` and `w` last. -/
theorem dot_cross (A : R^⟦n, n + 1⟧) (w : R^⟦n + 1⟧) :
    (cross A).dot w = (snocRow A w).det := by
  rw [dot_eq_sum, det_eq_det, Matrix.det_succ_row _ (Fin.last n)]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hsub : (matrixEquiv (snocRow A w)).submatrix (Fin.last n).succAbove j.succAbove =
      (Matrix.of fun (i : Fin n) (k : Fin (n + 1)) => A[(i : ℕ), (k : ℕ)]).submatrix id
        j.succAbove := by
    ext i k
    simp only [Matrix.submatrix_apply, id, Matrix.of_apply, matrixEquiv_apply,
      Fin.succAbove_last]
    exact getElem_snocRow_castSucc A w _ _ i.isLt (j.succAbove k).isLt
  rw [hsub, matrixEquiv_snocRow_last]
  simp only [Fin.val_last, getElem_fin]
  rw [getElem_cross _ _ j.isLt, cofactorFn_eq]
  simp only [Fin.eta, getElem_fin₂]
  ring

/-- `cross A` is orthogonal to every row of `A`. -/
theorem dot_cross_row (A : R^⟦n, n + 1⟧) (i : Fin n) : (cross A).dot (row A i) = 0 := by
  rw [dot_cross, det_eq_det]
  refine Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last n)
    (Fin.castSucc_lt_last i).ne ?_
  funext k
  rw [matrixEquiv_snocRow_castSucc, matrixEquiv_snocRow_last, getElem_row _ _ _ k.isLt]

/-- At `n = 2`, `cross₃` is Mathlib's `⨯₃`. -/
theorem vecEquiv_cross₃ (u v : R^⟦3⟧) :
    vecEquiv (cross₃ u v) = vecEquiv u ⨯₃ vecEquiv v := by
  funext j
  rw [vecEquiv_apply, cross₃, getElem_crossFn _ _ j.isLt]
  simp only [Fin.eta, cofactorFn_eq, Matrix.det_fin_two, cross_apply]
  fin_cases j <;> simp [Fin.succAbove] <;> ring

end Exact

end SmallTensor.Lemmas

end CrossLaws

/-! ## Maps through ring homomorphisms and the exact rational value

Under a ring homomorphism `f : R →+* S`, `det`, `perm`, `dot` and `cross` commute with `map f`
(`map_det`, `map_perm`, `map_dot`, `map_cross`, with `matrixEquiv_map` and `vecEquiv_map`), and so,
written once, they commute with `toReal` at `ℚ` through `Rat.castHom ℝ` (`toReal_det`,
`toReal_perm`, `toReal_dot`, `toReal_cross`): the exact result at `ℚ` is the specification at `ℝ` of
the exact input. It serves `Operations.lean`. -/

section MapLaws

open Tensor FinHTuple

namespace SmallTensor.Lemmas

variable {R S : Type} {Rs Ss : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] [SmallTensorOps S Ss]
  {r : Rank} {s : Shape r}

/-! ### Ring homomorphisms -/

section RingHom

variable [CommRing R] [CommRing S] (f : R →+* S)

theorem matrixEquiv_map {m n : Nat} (A : R^⟦m, n⟧) :
    matrixEquiv (A.map f) = (matrixEquiv A).map f := by
  ext i j
  simp

theorem vecEquiv_map {n : Nat} (x : R^⟦n⟧) :
    vecEquiv (x.map f) = f ∘ vecEquiv x := by
  funext i
  simp

variable {n : Nat}

/-- A ring homomorphism commutes with `det`. -/
theorem map_det (A : R^⟦n, n⟧) : f A.det = (A.map f).det := by
  rw [det_eq_det, det_eq_det, RingHom.map_det, matrixEquiv_map]
  rfl

/-- A ring homomorphism commutes with `perm`. -/
theorem map_perm (A : R^⟦n, n⟧) : f A.perm = (A.map f).perm := by
  rw [perm_eq_permanent, perm_eq_permanent, RingHom.map_permanent, matrixEquiv_map]
  rfl

/-- A ring homomorphism commutes with `dot`. -/
theorem map_dot (x y : R^⟦n⟧) : f (x.dot y) = (x.map f).dot (y.map f) := by
  simp [dot_eq_sum, map_sum]

/-- A ring homomorphism commutes with `cross`. -/
theorem map_cross (A : R^⟦n, n + 1⟧) : (cross A).map f = cross (A.map f) := by
  apply vecEquiv.injective
  funext j
  simp only [vecEquiv_apply]
  rw [getElem_map_nat _ _ _ j.isLt, getElem_cross _ _ j.isLt, getElem_cross _ _ j.isLt,
    cofactorFn_eq, cofactorFn_eq, map_mul, map_pow, map_neg, map_one, RingHom.map_det]
  congr 2
  ext i k
  simp
  exact (getElem_map_nat₂ f A _ _ i.isLt (j.succAbove k).isLt).symm

end RingHom

/-! ### At `ℚ` -/

section Rat

variable {n : Nat}

theorem toReal_det (A : ℚ^⟦n, n⟧) : toReal A.det = A.toReal.det :=
  map_det (Rat.castHom ℝ) A

theorem toReal_perm (A : ℚ^⟦n, n⟧) : toReal A.perm = A.toReal.perm :=
  map_perm (Rat.castHom ℝ) A

theorem toReal_dot (x y : ℚ^⟦n⟧) : toReal (x.dot y) = x.toReal.dot y.toReal :=
  map_dot (Rat.castHom ℝ) x y

theorem toReal_cross (A : ℚ^⟦n, n + 1⟧) : (cross A).toReal = cross A.toReal :=
  map_cross (Rat.castHom ℝ) A

end Rat

end SmallTensor.Lemmas

end MapLaws

end NumLean
