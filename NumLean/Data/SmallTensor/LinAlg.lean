module

public import NumLean.Data.SmallTensor.Sum
public import NumLean.Data.SmallTensor.Notation
public import NumLean.Data.SmallTensor.Ops
public import NumLean.Interfaces.Algebra.RCLike
public import NumLean.Interfaces.Algebra.RNorm

/-!
# Contractions on `SmallTensor`, written once

`dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace` and `ddot` on `SmallTensor R h(n)`
and `SmallTensor R h(m, n)`, generic in the family `[SmallTensorOps R Rs]` and written on the wrappers only
(`x[i]`, `A[i, j]`, `⊞`) and `SmallTensor.unrolledSum`, with the scalar classes each one uses and no
more. None is a field of `SmallTensorOps`, and none touches storage (`uget`/`uset`). They are
`@[inline]`: at a literal shape the sums are unrolled (`Sum.lean`) and the component reads and
constructors fold, so the compiled code is straight-line scalar code, the same for every
dimension.

Evaluation order: the sums are left-associated (`unrolledSum`), `dot x y = ((x₀ y₀ + x₁ y₁) + …)`;
`ddot` sums the rows, each row left to right.

The norm is `ROps.sqrt (dot x x)` (norms go through `ROps`), declared as the
`RNorm (SmallTensor R h(n)) R` instance; `Inner R (SmallTensor R h(n))` is `dot`. `SmallTensor ℝ s` has no
Mathlib `Norm`, since `SmallTensor` is not reducible.

The component laws `getElem_outer`, `getElem_transpose`, `getElem_matVecMul`, `getElem_matMul` are
in the `x[i]` form with `Nat` indices, which is the simp normal form (`GetElem.lean`). They follow
from `getElem_ofFn1`/`getElem_ofFn2`, so they hold for floats too. With local bound hypotheses
`hi`, `hj` the rank-2 ones need them as arguments (`simp [hi, hj]`).
The sums stay `unrolledSum`: its value is `unrolledSum_eq_sum` in any
`AddCommMonoid`, not at `Float64`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {m n k : Nat}

/-- The dot product `x₀ y₀ + x₁ y₁ + …`, left-associated. -/
@[inline] def dot [Add R] [Mul R] [Zero R] (x y : SmallTensor R h(n)) : R :=
  unrolledSum fun (i : Fin n) => x[i] * y[i]

/-- The Euclidean norm `sqrt (dot x x)`, through `ROps.sqrt`. -/
@[inline] def norm [ROps R] (x : SmallTensor R h(n)) : R :=
  ROps.sqrt (dot x x)

/-- The outer product `u vᵀ`, `(u vᵀ)ᵢⱼ = uᵢ vⱼ`. -/
@[inline] def outer [Mul R] (u : SmallTensor R h(m)) (v : SmallTensor R h(n)) : SmallTensor R h(m, n) :=
  ⊞ i j => u[i] * v[j]

/-- The matrix-vector product `A v`, `(A v)ᵢ = Σⱼ Aᵢⱼ vⱼ`. -/
@[inline] def matVecMul [Add R] [Mul R] [Zero R] (A : SmallTensor R h(m, n)) (v : SmallTensor R h(n)) :
    SmallTensor R h(m) :=
  ⊞ i => unrolledSum fun (j : Fin n) => A[i, j] * v[j]

/-- The matrix product `A B`, `(A B)ᵢⱼ = Σₗ Aᵢₗ Bₗⱼ`. -/
@[inline] def matMul [Add R] [Mul R] [Zero R] (A : SmallTensor R h(m, k)) (B : SmallTensor R h(k, n)) :
    SmallTensor R h(m, n) :=
  ⊞ i j => unrolledSum fun (l : Fin k) => A[i, l] * B[l, j]

/-- The transpose `Aᵀ`, `(Aᵀ)ⱼᵢ = Aᵢⱼ`. -/
@[inline] def transpose (A : SmallTensor R h(m, n)) : SmallTensor R h(n, m) :=
  ⊞ j i => A[i, j]

/-- The trace `Σᵢ Aᵢᵢ`. -/
@[inline] def trace [Add R] [Zero R] (A : SmallTensor R h(n, n)) : R :=
  unrolledSum fun (i : Fin n) => A[i, i]

/-- The Frobenius inner product `Σᵢⱼ Aᵢⱼ Bᵢⱼ`, the rows summed left to right.

The row sums go through a vector (`⊞`), not a nested `unrolledSum`: the inner sum is a lambda
inside the outer one, and inlining 18 alternatives into each of the 136 unrolled terms of the other
makes the generic definition take minutes to compile (and `maxHeartbeats` to run out). At a literal
shape the vector is a constructor whose fields are read at once, so the compiled code is the same
straight-line code. -/
@[inline] def ddot [Add R] [Mul R] [Zero R] (A B : SmallTensor R h(m, n)) : R :=
  let rows : SmallTensor R h(m) := ⊞ i => unrolledSum fun (j : Fin n) => A[i, j] * B[i, j]
  unrolledSum fun (i : Fin m) => rows[i]

instance instInner [Add R] [Mul R] [Zero R] : Inner R (SmallTensor R h(n)) where
  inner x y := dot x y

instance instRNorm [ROps R] : RNorm (SmallTensor R h(n)) R where
  rnorm x := norm x

theorem inner_eq_dot [Add R] [Mul R] [Zero R] (x y : SmallTensor R h(n)) :
    inner R x y = dot x y := rfl

theorem rnorm_eq_norm [ROps R] (x : SmallTensor R h(n)) : RNorm.rnorm x = norm x := rfl

section Laws

@[simp] theorem getElem_outer [Mul R] (u : SmallTensor R h(m)) (v : SmallTensor R h(n)) (i j : ℕ)
    (hi : i < m) (hj : j < n) : (outer u v)[i, j] = u[i] * v[j] := by
  simp [outer, hi, hj]

@[simp] theorem getElem_transpose (A : SmallTensor R h(m, n)) (j i : ℕ) (hj : j < n) (hi : i < m) :
    (transpose A)[j, i] = A[i, j] := by
  simp [transpose, hi, hj]

@[simp] theorem getElem_matVecMul [Add R] [Mul R] [Zero R] (A : SmallTensor R h(m, n))
    (v : SmallTensor R h(n)) (i : ℕ) (hi : i < m) :
    (A.matVecMul v)[i] = unrolledSum fun (j : Fin n) => A[i, (j : ℕ)] * v[(j : ℕ)] := by
  simp [matVecMul]

@[simp] theorem getElem_matMul [Add R] [Mul R] [Zero R] (A : SmallTensor R h(m, k))
    (B : SmallTensor R h(k, n)) (i j : ℕ) (hi : i < m) (hj : j < n) :
    (A.matMul B)[i, j] = unrolledSum fun (l : Fin k) => A[i, (l : ℕ)] * B[(l : ℕ), j] := by
  simp [matMul, hi, hj]

end Laws

end SmallTensor

end NumLean
