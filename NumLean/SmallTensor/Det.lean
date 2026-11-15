module

public import NumLean.SmallTensor.LinAlgLemmas
public import NumLean.SmallTensor.Internal.Sum
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# The determinant and the inverse of `SmallTensor R h(n, n)`, for every `n`

`SmallTensor.det A` is the Laplace (cofactor) expansion along the first row, generic in the family
`[SmallTensorOps R Rs]` and the scalar, written once, and computed on the component function
`fun i j => A[i, j]`: a minor is the function `fun i k => a i.succ (j.succAbove k)`, so no minor
`SmallTensor` is ever built.

* `detFn n a` is the recursion on the component function `a : Fin n → Fin n → R`:
  `detFn 0 a = 1`, `detFn 1 a = a 0 0`, and
  `detFn (n + 2) a = unrolledAltSum fun j => a 0 j * detFn (n + 1) (minor of a at column j)`.
  It is the value of `det` for every `n`, and its law is `detFn_eq_det`: under `[CommRing R]` it is
  `Matrix.det`.
* The compiler does not unroll the recursion at a literal `n`: a recursive declaration is inlined
  only if it is `@[inline_if_reduce]` and its argument is a constructor application, and a `Nat`
  literal is not one. So `det` goes through `detUnrolled`, a dispatch on `n` whose branches for
  `n ≤ 4` are the iterates of one `@[inline]` Laplace step, `detStep`, and whose last branch is
  `detFn n`. Each branch equals `detFn n` (`detUnrolled_two`, `_three`, `_four`, `detStep_detFn`,
  `detUnrolled_eq_detFn`).
* In `detStep` every read of the component function and the call of the inner step are under
  `inline`, and the indices are `⟨0, _⟩`, `⟨i + 1, _⟩` and `succAboveNat` (`Nat` comparisons): at a
  literal shape they fold, so every read is one field read. `(0 : Fin n)` and `Fin.succAbove` do not
  fold (the compiler has no `Nat.mod` folder, and `Fin.succAbove` is not inlined).

At `Float64`, `det` compiles to straight-line code at `h(1, 1)` to `h(4, 4)`: 2 multiplications and
1 subtraction at `h(2, 2)`, 9 multiplications and 5 additions or subtractions at `h(3, 3)`, the
counts of the closed forms (`Tests/SmallTensorDet.lean`). Evaluation order: the expansion along the
first row, `((A₀₀ M₀₀ - A₀₁ M₀₁) + A₀₂ M₀₂) - …`, each minor `Mᵢⱼ` expanded the same way.

`SmallTensor.inv A` is the adjugate times `1 / det A`, its cofactors computed by the same `detUnrolled`
on minors read from `A`, so no minor `SmallTensor` is built either. Its laws are under `[Field R]`:
`matrixEquiv_inv` (`matrixEquiv A.inv = (matrixEquiv A)⁻¹`, with no hypothesis, as `1 / 0 = 0` and
`Ring.inverse 0 = 0`), and `matrixEquiv_matMul_inv`, `matrixEquiv_inv_matMul` for `det A ≠ 0`. At `Float64`,
`h(2, 2)` and `h(3, 3)`, `inv` is straight-line code with one constructor and one division.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

/-- The determinant of the matrix with components `a i j`, by Laplace expansion along the first
row; `detFn 0 a = 1`. -/
def detFn [Add R] [Sub R] [Mul R] [Zero R] [One R] :
    (n : Nat) → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | 1, a => a 0 0
  | n + 2, a => unrolledAltSum fun j : Fin (n + 2) =>
      a 0 j * detFn (n + 1) (fun i k => a i.succ (j.succAbove k))

/-- `Fin.succAbove` through a `Nat` comparison, which the compiler folds at literal indices. -/
@[inline] def succAboveNat (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

theorem succAboveNat_eq (j : Fin (n + 1)) (k : Fin n) : succAboveNat j k = j.succAbove k := by
  unfold succAboveNat
  split <;> rename_i h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]; rfl

/-- One Laplace step: the expansion of `a` along its first row, with `d` the determinant of the
minors. The reads and the call of `d` are under `inline`, so that at a literal size the iterates
of `detStep` compile to straight-line code (`detUnrolled`). -/
@[inline] def detStep [Add R] [Sub R] [Mul R] [Zero R] {n : Nat}
    (d : (Fin (n + 1) → Fin (n + 1) → R) → R) (a : Fin (n + 2) → Fin (n + 2) → R) : R :=
  unrolledAltSum fun j : Fin (n + 2) =>
    inline (a ⟨0, by omega⟩ j) *
      inline (d fun i k => inline (a ⟨i.val + 1, by omega⟩ (succAboveNat j k)))

/-- `detFn n`, with the sizes `n ≤ 4` dispatched to the iterates of `detStep`, which unroll at a
literal size. The lambdas are written out (`fun b => detStep … b`, not `detStep …`) so that the
compiler inlines them. The last pattern is `n + 5`, not `n`: the match is then a chain of `Nat`
`cases`, which the compiler reduces at a literal `n` before it specializes; with `n` it is a chain
of `Nat.decEq` tests, reduced only later, and every module using `det` would get an unused
specialization of `detFn`. -/
@[inline] def detUnrolled [Add R] [Sub R] [Mul R] [Zero R] [One R] :
    (n : Nat) → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | 1, a => inline (a ⟨0, by omega⟩ ⟨0, by omega⟩)
  | 2, a => detStep (fun b => inline (b ⟨0, by omega⟩ ⟨0, by omega⟩)) a
  | 3, a => detStep (fun b => detStep (fun c => inline (c ⟨0, by omega⟩ ⟨0, by omega⟩)) b) a
  | 4, a => detStep (fun b => detStep (fun c => detStep
      (fun d => inline (d ⟨0, by omega⟩ ⟨0, by omega⟩)) c) b) a
  | n + 5, a => detFn (n + 5) a

/-- The determinant of a square matrix, by Laplace expansion along the first row, for every `n`;
`det A = 1` at `n = 0`. -/
@[inline] def det [Add R] [Sub R] [Mul R] [Zero R] [One R] (A : SmallTensor R h(n, n)) : R :=
  detUnrolled n fun i j => A[i, j]

/-- The inverse of a square matrix, `adj A / det A`: the entry `(i, j)` is the cofactor of `A` at
`(j, i)` (the determinant of `A` without row `j` and column `i`, signed by the parity of `i + j`)
times `r = 1 / det A`. `r` and `-r` are computed once, and the sign picks one of them, so there is
no negation per entry. At `n = 1` it is `1 / A₀₀`. If `det A = 0` the entries are the cofactors
times `1 / 0` (`0` in a field, `±∞` or `NaN` at `Float64`).

The minors are read from `A` (`A[succAboveNat j k, succAboveNat i l]`) and expanded by
`detUnrolled`, so at a literal size up to `h(4, 4)` the code is straight-line; at `Float64` the
compiler's CSE shares the first-row minors of `det A` with the first column of the result. The
parity test is `&&& 1`, which the compiler folds at literal indices (`% 2` does not fold). -/
@[inline] def inv [Add R] [Sub R] [Mul R] [Neg R] [Div R] [Zero R] [One R]
    (A : SmallTensor R h(n, n)) : SmallTensor R h(n, n) :=
  match n, A with
  | 0, _ => 0
  | 1, A => const (1 / A.det)
  | n + 2, A =>
    let r := 1 / A.det
    let nr := -r
    ⊞ i j => (detUnrolled (n + 1) fun k l => A[succAboveNat j k, succAboveNat i l]) *
      if (i.val + j.val) &&& 1 = 0 then r else nr

/-! ### The dispatch is the recursion -/

section Dispatch

variable [Add R] [Sub R] [Mul R] [Zero R] [One R]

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

theorem det_eq_detFn (A : SmallTensor R h(n, n)) : A.det = detFn n fun i j => A[i, j] :=
  detUnrolled_eq_detFn _

end Dispatch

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

end SmallTensor

end NumLean
