module

public import NumLean.Data.SmallTensor.Det
public import NumLean.Mathlib.LinearAlgebra.Matrix.Permanent

/-!
# The permanent of `SmallTensor R h(n, n)`, for every `n`

`SmallTensor.perm A` is the Laplace expansion of `det` with every sign `+`, so
`perm A = ∑ σ, ∏ i, A[i, σ i]` (`perm_eq_sum_prod`, `perm_eq_permanent`): the magnitude that a
determinant filter compares the determinant with (the Leibniz sum with absolute values).

It shares the recursion and the unrolling of `det` (`detFn`, `detStep`, `detUnrolled`), by
instantiating their `Sub` with the addition (`addAsSub`): `permFn` is `detFn` and `perm` is
`detUnrolled` at that `Sub`, so the mechanism that makes `det` straight-line code at `h(1, 1)` to
`h(4, 4)` is the one of `perm`, and `Det.lean` is untouched. The alternative, a `sum` function
parameter of `detStep`, would make the fallback at `n ≥ 5` carry `sum` as a closure and change
`det`; here `det` stays as it is and `perm` needs no `Sub R`.

The value of `permFn` is the same recursion with `unrolledSum` (`permFn_add_two`), because
`unrolledAltSum` at `addAsSub` is `unrolledSum` (`unrolledAltSum_addAsSub`).

Evaluation order: the expansion along the first row, `((A₀₀ M₀₀ + A₀₁ M₀₁) + A₀₂ M₀₂) + …`, each
minor `Mᵢⱼ` expanded the same way.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

/-- `+` as the `Sub` of the Laplace recursion: every sign `+`. Never an instance. -/
@[instance_reducible, inline] def addAsSub [Add R] : Sub R := ⟨fun a b => a + b⟩

/-- The permanent of the matrix with components `a i j`: `detFn` with every sign `+`. -/
def permFn [Add R] [Mul R] [Zero R] [One R] (n : Nat) (a : Fin n → Fin n → R) : R :=
  @detFn R _ addAsSub _ _ _ n a

/-- The permanent of a square matrix, by Laplace expansion along the first row with every sign
`+`, for every `n`; `perm A = 1` at `n = 0`. -/
@[inline] def perm [Add R] [Mul R] [Zero R] [One R] (A : SmallTensor R h(n, n)) : R :=
  letI := addAsSub (R := R)
  detUnrolled n fun i j => A[i, j]

/-! ### The recursion -/

section Recursion

/-- The alternating sum with every sign `+` is the sum. -/
theorem unrolledAltSum_addAsSub [Add R] [Zero R] (f : Fin n → R) :
    @unrolledAltSum R _ addAsSub _ n f = unrolledSum f := by
  by_cases h : n ≤ 16
  · interval_cases n <;> rfl
  · obtain ⟨m, rfl⟩ : ∃ m, n = m + 17 := ⟨n - 17, by omega⟩
    simp only [unrolledAltSum, unrolledSum]
    congr 1
    funext acc i
    split <;> rfl

variable [Add R] [Mul R] [Zero R] [One R]

theorem permFn_zero (a : Fin 0 → Fin 0 → R) : permFn 0 a = 1 := rfl

theorem permFn_one (a : Fin 1 → Fin 1 → R) : permFn 1 a = a 0 0 := rfl

/-- The recursion of `permFn`, in readable form. -/
theorem permFn_add_two (a : Fin (n + 2) → Fin (n + 2) → R) :
    permFn (n + 2) a = unrolledSum fun j : Fin (n + 2) =>
      a 0 j * permFn (n + 1) (fun i k => a i.succ (j.succAbove k)) := by
  let := addAsSub (R := R)
  unfold permFn
  rw [detFn, unrolledAltSum_addAsSub]

theorem perm_eq_permFn (A : SmallTensor R h(n, n)) : A.perm = permFn n fun i j => A[i, j] :=
  letI := addAsSub (R := R)
  detUnrolled_eq_detFn _

end Recursion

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
