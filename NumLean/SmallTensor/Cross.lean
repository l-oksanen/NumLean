module

public import NumLean.SmallTensor.DetLemmas
public import NumLean.SmallTensor.LinAlgLemmas
public import Mathlib.LinearAlgebra.CrossProduct

/-!
# The cross product of `n` vectors in dimension `n + 1`

`SmallTensor.cross A` for `A : SmallTensor R h(n, n + 1)` (the `n` vectors are the rows) is the vector
whose component `j` is the signed cofactor `(-1)^(n + j) · det (A without column j)`, so that for
every vector `w`, `dot (cross A) w` is the determinant of the matrix with the rows of `A` and `w`
as its **last** row (`cofactorFn_eq` is the component law). It is orthogonal to every row of `A`.
At `n = 2` it is Mathlib's `⨯₃` (`vecEquiv_cross₃`).

* `crossFn n a` is the vector built on the component function `a : Fin n → Fin (n + 1) → R`: its
  components are `cofactorFn n a j`, the minors computed by `detUnrolled`, so no minor `SmallTensor`
  is built. `cross` and the binary form `cross₃` are applications of `crossFn`: there is one
  definition.
* The sign is not a negation. For `n ≥ 2` the cofactor of odd parity is the determinant of the
  minor with its first two columns swapped (`swapFirstTwo`), so the code has no `Float.neg`: at
  `Float64`, `cross₃` is 6 multiplications, 3 subtractions and one constructor, no closure
  (`Tests/SmallTensorCross.lean`). At `n = 1` the odd cofactor is `-a 0 j'`, one `Float.neg`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple
open scoped Matrix

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

/-- Swaps the indices `0` and `1`. -/
@[inline] def swapFirstTwo {n : Nat} (k : Fin (n + 2)) : Fin (n + 2) :=
  if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then ⟨0, by omega⟩ else k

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

/-- The signed cofactor at column `j` of the matrix with components `a i k`, `(-1)^(n + j)` times
the determinant without column `j`. An odd sign is a swap of the first two columns of the minor
for `n ≥ 2`, and a negation for `n = 1`. -/
@[inline] def cofactorFn [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R]
    (n : Nat) (a : Fin n → Fin (n + 1) → R) (j : Fin (n + 1)) : R :=
  match n, a, j with
  | 0, _, _ => 1
  | 1, a, j => if (1 + j.val) &&& 1 = 0
      then inline (a ⟨0, by omega⟩ (succAboveNat j ⟨0, by omega⟩))
      else -inline (a ⟨0, by omega⟩ (succAboveNat j ⟨0, by omega⟩))
  | n + 2, a, j =>
    if (n + j.val) &&& 1 = 0 then
      detUnrolled (n + 2) fun i k => inline (a i (succAboveNat j k))
    else
      detUnrolled (n + 2) fun i k => inline (a i (succAboveNat j (swapFirstTwo k)))

/-- The cross product of the `n` rows with components `a i j`, a vector of dimension `n + 1`. -/
@[inline] def crossFn [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R]
    (n : Nat) (a : Fin n → Fin (n + 1) → R) : SmallTensor R h(n + 1) :=
  ⊞ j => cofactorFn n a j

/-- The cross product of the `n` rows of `A`, a vector of dimension `n + 1`. -/
@[inline] def cross [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R]
    (A : SmallTensor R h(n, n + 1)) : SmallTensor R h(n + 1) :=
  crossFn n fun i j => A[i, j]

/-- The cross product of two vectors of dimension `3`, Mathlib's `⨯₃`: `crossFn` at `n = 2`. -/
@[inline] def cross₃ [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R]
    (u v : SmallTensor R h(3)) : SmallTensor R h(3) :=
  crossFn 2 fun i j => if i.val = 0 then u[j] else v[j]

section Components

variable [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R]

@[simp] theorem getElem_crossFn (a : Fin n → Fin (n + 1) → R) (j : ℕ) (hj : j < n + 1) :
    (crossFn n a)[j] = cofactorFn n a ⟨j, hj⟩ :=
  getElem_ofFn1 _ _ _

theorem getElem_cross (A : SmallTensor R h(n, n + 1)) (j : ℕ) (hj : j < n + 1) :
    (cross A)[j] = cofactorFn n (fun i k => A[i, k]) ⟨j, hj⟩ :=
  getElem_crossFn _ _ _

end Components

/-! ### Rows and appended rows -/

section Rows

variable {m : Nat}

/-- The matrix with the rows of `A` and then the row `w`. -/
@[inline] def snocRow (A : SmallTensor R h(m, n)) (w : SmallTensor R h(n)) : SmallTensor R h(m + 1, n) :=
  ⊞ i j => if h : i.val < m then A[i.val, j.val] else w[j.val]

/-- The row `i` of `A`, as a vector. -/
@[inline] def row (A : SmallTensor R h(m, n)) (i : Fin m) : SmallTensor R h(n) :=
  ⊞ j => A[i.val, j.val]

@[simp] theorem getElem_row (A : SmallTensor R h(m, n)) (i : Fin m) (j : ℕ) (hj : j < n) :
    (row A i)[j] = A[i.val, j] :=
  getElem_ofFn1 _ _ _

@[simp] theorem getElem_snocRow_last (A : SmallTensor R h(m, n)) (w : SmallTensor R h(n)) (j : ℕ)
    (hj : j < n) : (snocRow A w)[m, j] = w[j] := by
  rw [snocRow, getElem_ofFn2 _ _ _ (Nat.lt_succ_self m) hj]
  simp

@[simp] theorem getElem_snocRow_castSucc (A : SmallTensor R h(m, n)) (w : SmallTensor R h(n)) (i j : ℕ)
    (hi : i < m) (hj : j < n) : (snocRow A w)[i, j] = A[i, j] := by
  rw [snocRow, getElem_ofFn2 _ _ _ (by omega) hj]
  simp [hi]

end Rows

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

/-- The binary form is the general one at the matrix with rows `u` and `v`. -/
theorem cross₃_eq_cross [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R] (u v : SmallTensor R h(3)) :
    cross₃ u v = cross (⊞ i j => if i.val = 0 then u[j.val] else v[j.val] : SmallTensor R h(2, 3)) := by
  unfold cross₃ cross
  congr
  funext i j
  simp [i.isLt, j.isLt]

end SmallTensor

end NumLean
