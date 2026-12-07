/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

@[expose] public section

/-!
# Laplace expansion of the permanent

Mathlib's `Matrix.permanent` has no expansion along a row or a column. Here it is, the same as
`Matrix.det_succ_column_zero` with every sign `+`, and the compatibility with ring homomorphisms.
-/

namespace Matrix

open Equiv Finset

variable {R S : Type*} [CommSemiring R] [CommSemiring S]

/-- Laplace expansion of the permanent along the column `0`. -/
theorem permanent_succ_column_zero {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    permanent A = ∑ i, A i 0 * permanent (A.submatrix i.succAbove Fin.succ) := by
  rw [permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
  simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product]
  refine Finset.sum_congr rfl fun i _ => Fin.cases ?_ (fun i => ?_) i
  · simp [Fin.prod_univ_succ, permanent, Finset.mul_sum, Equiv.Perm.decomposeFin_symm_apply_zero,
      Equiv.Perm.decomposeFin_symm_apply_succ]
  · rw [← permanent_permute_cols (Fin.cycleRange i) (A.submatrix (Fin.succ i).succAbove Fin.succ),
      permanent, Finset.mul_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    simp only [Fin.prod_univ_succ, Fin.succAbove_cycleRange,
      Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
      submatrix_apply, id]

/-- Laplace expansion of the permanent along the row `0`. -/
theorem permanent_succ_row_zero {n : ℕ} (A : Matrix (Fin n.succ) (Fin n.succ) R) :
    permanent A = ∑ j, A 0 j * permanent (A.submatrix Fin.succ j.succAbove) := by
  rw [← permanent_transpose, permanent_succ_column_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← permanent_transpose (A.submatrix Fin.succ j.succAbove)]
  rfl

/-- A ring homomorphism commutes with the permanent. -/
theorem _root_.RingHom.map_permanent {n : Type*} [DecidableEq n] [Fintype n] (f : R →+* S)
    (M : Matrix n n R) : f M.permanent = (f.mapMatrix M).permanent := by
  simp [permanent, map_sum, map_prod]

end Matrix
