module

public import NumLean.Data.STensor.Sum
public import NumLean.Data.STensor.Notation
public import NumLean.Data.STensor.Ops
public import NumLean.Interfaces.Algebra.RCLike
public import NumLean.Interfaces.Algebra.RNorm

/-!
# Contractions on `STensor`, written once

`dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace` and `ddot` on `STensor R h(n)`
and `STensor R h(m, n)`, generic in the family `[STensorOps R Rs]` and written on the wrappers only
(`x[i]`, `A[i, j]`, `⊞`) and `STensor.unrolledSum`, with the scalar classes each one uses and no
more. None is a field of `STensorOps`, and none touches storage (`uget`/`uset`). They are
`@[inline]`: at a literal shape the sums are unrolled (`Sum.lean`) and the component reads and
constructors fold, so the compiled code is straight-line scalar code, the same for every
dimension.

Evaluation order: the sums are left-associated (`unrolledSum`), `dot x y = ((x₀ y₀ + x₁ y₁) + …)`;
`ddot` sums the rows, each row left to right.

The norm is `ROps.sqrt (dot x x)` (norms go through `ROps`), declared as the
`RNorm (STensor R h(n)) R` instance; `Inner R (STensor R h(n))` is `dot`. `STensor ℝ s` has no
Mathlib `Norm`, since `STensor` is not reducible.

The component laws `get_outer`, `get_transpose`, `get_matVecMul`, `get_matMul` are in the `get`
form; simp's normal form is `x[i]` (`GetElem.lean`), which `get` rewrites to first, so unfold the
operation (`simp [outer]`) to simplify a component. They follow from `getElem_ofFn1`/
`getElem_ofFn2`, so they hold for floats too. The sums stay `unrolledSum`: its value is `unrolledSum_eq_sum` in any
`AddCommMonoid`, not at `Float`.
-/

@[expose] public section

namespace NumLean

open Tensor FinHTuple

namespace STensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [STensorOps R Rs] {m n k : Nat}

/-- The dot product `x₀ y₀ + x₁ y₁ + …`, left-associated. -/
@[inline] def dot [Add R] [Mul R] [Zero R] (x y : STensor R h(n)) : R :=
  unrolledSum fun (i : Fin n) => x[i] * y[i]

/-- The Euclidean norm `sqrt (dot x x)`, through `ROps.sqrt`. -/
@[inline] def norm [ROps R] (x : STensor R h(n)) : R :=
  ROps.sqrt (dot x x)

/-- The outer product `u vᵀ`, `(u vᵀ)ᵢⱼ = uᵢ vⱼ`. -/
@[inline] def outer [Mul R] (u : STensor R h(m)) (v : STensor R h(n)) : STensor R h(m, n) :=
  ⊞ i j => u[i] * v[j]

/-- The matrix-vector product `A v`, `(A v)ᵢ = Σⱼ Aᵢⱼ vⱼ`. -/
@[inline] def matVecMul [Add R] [Mul R] [Zero R] (A : STensor R h(m, n)) (v : STensor R h(n)) :
    STensor R h(m) :=
  ⊞ i => unrolledSum fun (j : Fin n) => A[i, j] * v[j]

/-- The matrix product `A B`, `(A B)ᵢⱼ = Σₗ Aᵢₗ Bₗⱼ`. -/
@[inline] def matMul [Add R] [Mul R] [Zero R] (A : STensor R h(m, k)) (B : STensor R h(k, n)) :
    STensor R h(m, n) :=
  ⊞ i j => unrolledSum fun (l : Fin k) => A[i, l] * B[l, j]

/-- The transpose `Aᵀ`, `(Aᵀ)ⱼᵢ = Aᵢⱼ`. -/
@[inline] def transpose (A : STensor R h(m, n)) : STensor R h(n, m) :=
  ⊞ j i => A[i, j]

/-- The trace `Σᵢ Aᵢᵢ`. -/
@[inline] def trace [Add R] [Zero R] (A : STensor R h(n, n)) : R :=
  unrolledSum fun (i : Fin n) => A[i, i]

/-- The Frobenius inner product `Σᵢⱼ Aᵢⱼ Bᵢⱼ`, the rows summed left to right.

The row sums go through a vector (`⊞`), not a nested `unrolledSum`: the inner sum is a lambda
inside the outer one, and inlining 18 alternatives into each of the 136 unrolled terms of the other
makes the generic definition take minutes to compile (and `maxHeartbeats` to run out). At a literal
shape the vector is a constructor whose fields are read at once, so the compiled code is the same
straight-line code. -/
@[inline] def ddot [Add R] [Mul R] [Zero R] (A B : STensor R h(m, n)) : R :=
  let rows : STensor R h(m) := ⊞ i => unrolledSum fun (j : Fin n) => A[i, j] * B[i, j]
  unrolledSum fun (i : Fin m) => rows[i]

instance instInner [Add R] [Mul R] [Zero R] : Inner R (STensor R h(n)) where
  inner x y := dot x y

instance instRNorm [ROps R] : RNorm (STensor R h(n)) R where
  rnorm x := norm x

theorem inner_eq_dot [Add R] [Mul R] [Zero R] (x y : STensor R h(n)) :
    inner R x y = dot x y := rfl

theorem rnorm_eq_norm [ROps R] (x : STensor R h(n)) : RNorm.rnorm x = norm x := rfl

section Laws

@[simp] theorem get_outer [Mul R] (u : STensor R h(m)) (v : STensor R h(n)) (i : Fin m)
    (j : Fin n) : (outer u v).get (ix2 i j) = u.get (ix1 i) * v.get (ix1 j) := by
  simp [outer]

@[simp] theorem get_transpose (A : STensor R h(m, n)) (j : Fin n) (i : Fin m) :
    (transpose A).get (ix2 j i) = A.get (ix2 i j) := by
  simp [transpose]

@[simp] theorem get_matVecMul [Add R] [Mul R] [Zero R] (A : STensor R h(m, n))
    (v : STensor R h(n)) (i : Fin m) :
    (A.matVecMul v).get (ix1 i) =
      unrolledSum fun (j : Fin n) => A.get (ix2 i j) * v.get (ix1 j) := by
  simp [matVecMul]

@[simp] theorem get_matMul [Add R] [Mul R] [Zero R] (A : STensor R h(m, k))
    (B : STensor R h(k, n)) (i : Fin m) (j : Fin n) :
    (A.matMul B).get (ix2 i j) =
      unrolledSum fun (l : Fin k) => A.get (ix2 i l) * B.get (ix2 l j) := by
  simp [matMul]

end Laws

end STensor

end NumLean
