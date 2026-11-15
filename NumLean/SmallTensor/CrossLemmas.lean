module

public import NumLean.SmallTensor.Cross
public import NumLean.SmallTensor.DetLemmas
public import NumLean.SmallTensor.LinAlgLemmas
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# Exact laws of `SmallTensor.cross`

The laws of the cross product of `Cross.lean` at a `CommRing`:

* `cofactorFn_eq`: the component law, `cofactorFn n a j` is `(-1)^(n + j)` times the determinant
  without column `j` (with `swapFirstTwo_eq`, the swap of the first two columns as a permutation);
* `dot_cross`: `dot (cross A) w` is the determinant of the matrix with the rows of `A` and `w`
  last, and `dot_cross_row`: `cross A` is orthogonal to every row of `A` (with
  `matrixEquiv_snocRow_last` and `matrixEquiv_snocRow_castSucc`, the rows of `snocRow` in
  `matrixEquiv`);
* `vecEquiv_cross₃`: at `n = 2`, `cross₃` is Mathlib's `⨯₃`.

They cannot be applied at `Float64`, which has no `CommRing` instance. The file serves `Cross.lean`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor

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

@[simp] theorem matrixEquiv_snocRow_last (A : SmallTensor R h(n, m)) (w : SmallTensor R h(m)) (j : Fin m) :
    matrixEquiv (snocRow A w) (Fin.last n) j = w[(j : ℕ)] := by
  simp [matrixEquiv_apply]

@[simp] theorem matrixEquiv_snocRow_castSucc (A : SmallTensor R h(n, m)) (w : SmallTensor R h(m))
    (i : Fin n) (j : Fin m) :
    matrixEquiv (snocRow A w) i.castSucc j = A[(i : ℕ), (j : ℕ)] := by
  simp [matrixEquiv_apply]

/-- `dot (cross A) w` is the determinant of the matrix with the rows of `A` and `w` last. -/
theorem dot_cross (A : SmallTensor R h(n, n + 1)) (w : SmallTensor R h(n + 1)) :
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
theorem dot_cross_row (A : SmallTensor R h(n, n + 1)) (i : Fin n) : (cross A).dot (row A i) = 0 := by
  rw [dot_cross, det_eq_det]
  refine Matrix.det_zero_of_row_eq (i := i.castSucc) (j := Fin.last n)
    (Fin.castSucc_lt_last i).ne ?_
  funext k
  rw [matrixEquiv_snocRow_castSucc, matrixEquiv_snocRow_last, getElem_row _ _ _ k.isLt]

/-- At `n = 2`, `cross₃` is Mathlib's `⨯₃`. -/
theorem vecEquiv_cross₃ (u v : SmallTensor R h(3)) :
    vecEquiv (cross₃ u v) = vecEquiv u ⨯₃ vecEquiv v := by
  funext j
  rw [vecEquiv_apply, cross₃, getElem_crossFn _ _ j.isLt]
  simp only [Fin.eta, cofactorFn_eq, Matrix.det_fin_two, cross_apply]
  fin_cases j <;> simp [Fin.succAbove] <;> ring

end Exact

end SmallTensor

end NumLean
