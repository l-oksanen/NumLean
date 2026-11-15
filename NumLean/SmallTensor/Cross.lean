module

public import NumLean.SmallTensor.Det
public import NumLean.SmallTensor.Notation
public import NumLean.SmallTensor.Ops

/-!
# The cross product of `n` vectors in dimension `n + 1`

`SmallTensor.cross A` for `A : SmallTensor R h(n, n + 1)` (the `n` vectors are the rows) is the vector
whose component `j` is the signed cofactor `(-1)^(n + j) · det (A without column j)`, so that for
every vector `w`, `dot (cross A) w` is the determinant of the matrix with the rows of `A` and `w`
as its **last** row (`cofactorFn_eq` is the component law, in `CrossLemmas.lean`). It is orthogonal to
every row of `A`. At `n = 2` it is Mathlib's `⨯₃` (`vecEquiv_cross₃`, in `CrossLemmas.lean`).

* `crossFn n a` is the vector built on the component function `a : Fin n → Fin (n + 1) → R`: its
  components are `cofactorFn n a j`, the minors computed by `detUnrolled`, so no minor `SmallTensor`
  is built. `cross` and the binary form `cross₃` are applications of `crossFn`: there is one
  definition.
* The sign is not a negation. For `n ≥ 2` the cofactor of odd parity is the determinant of the
  minor with its first two columns swapped (`swapFirstTwo`), so the code has no `Float.neg`: at
  `Float64`, `cross₃` is 6 multiplications, 3 subtractions and one constructor, no closure
  (`Tests/SmallTensor/Cross.lean`). At `n = 1` the odd cofactor is `-a 0 j'`, one `Float.neg`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

/-- Swaps the indices `0` and `1`. -/
@[inline] def swapFirstTwo {n : Nat} (k : Fin (n + 2)) : Fin (n + 2) :=
  if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then ⟨0, by omega⟩ else k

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

/-- The binary form is the general one at the matrix with rows `u` and `v`. -/
theorem cross₃_eq_cross [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R] (u v : SmallTensor R h(3)) :
    cross₃ u v = cross (⊞ i j => if i.val = 0 then u[j.val] else v[j.val] : SmallTensor R h(2, 3)) := by
  unfold cross₃ cross
  congr
  funext i j
  simp [i.isLt, j.isLt]

end SmallTensor

end NumLean
