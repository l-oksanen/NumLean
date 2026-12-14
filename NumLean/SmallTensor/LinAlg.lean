/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.SmallTensor.Internal.Sum
public import NumLean.SmallTensor.Notation
public import NumLean.Scalar.ROps
public import NumLean.Algebra.Normed
public import NumLean.SmallTensor.Operations

/-!
# Linear algebra on small tensors

Written once for every scalar family:

* contractions: `dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace`, `ddot`, with the
  instances `Inner R` and `RNorm` on vectors;
* `det` and `inv` of `R^⟦n, n⟧` for every `n` (unrolled straight-line code at `h(1, 1)` to `h(4, 4)`);
* `perm`, the permanent (the same recursion as `det`, every sign `+`);
* `cross`, the cross product of `n` vectors in dimension `n + 1`.

The theorems (entry formulas, the exact laws at `ℝ` and `ℚ`, the exact `AdaptiveFloat` determinant) are in
`SmallTensor/LinAlgLemmas.lean`, in the namespace `SmallTensor.Lemmas`.
-/

@[expose] public section

namespace NumLean

open Tensor

/-! ## Contractions

`dot`, `norm`, `outer`, `matVecMul`, `matMul`, `transpose`, `trace` and `ddot` on `R^⟦n⟧`
and `R^⟦m, n⟧`, generic in the family `[SmallTensorOps R Rs]` and written on the wrappers only
(`x[i]`, `A[i, j]`, `⊞`) and `SmallTensor.unrolledSum`, with the scalar classes each one uses and no
more. None is a field of `SmallTensorOps`, and none touches storage (`uget`/`uset`). They are
`@[inline]`: at a literal shape the sums are unrolled (`Sum.lean`) and the component reads and
constructors fold, so the compiled code is straight-line scalar code, the same for every
dimension.

Evaluation order: the sums are left-associated (`unrolledSum`), `dot x y = ((x₀ y₀ + x₁ y₁) + …)`;
`ddot` sums the rows, each row left to right.

The norm is `ROps.sqrt (dot x x)` (norms go through `ROps`), declared as the
`RNorm (R^⟦n⟧) R` instance; `Inner R (R^⟦n⟧)` is `dot`. `SmallTensor ℝ s` has no
Mathlib `Norm`, since `SmallTensor` is not reducible.

The component laws `getElem_outer`, `getElem_transpose`, `getElem_matVecMul`, `getElem_matMul` are
in the `x[i]` form with `Nat` indices, which is the simp normal form (`LinAlgLemmas.lean`). They follow
from `getElem_ofFn1`/`getElem_ofFn2`, so they hold for floats too. With local bound hypotheses
`hi`, `hj` the rank-2 ones need them as arguments (`simp [hi, hj]`).
The sums stay `unrolledSum`: its value is `unrolledSum_eq_sum` in any
`AddCommMonoid`, not at `Float64`. -/

section Contractions

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {m n k : Nat}

section Products

variable [Add R] [Mul R] [Zero R]

/-- The dot product `x₀ y₀ + x₁ y₁ + …`, left-associated. -/
@[inline] def dot (x y : R^⟦n⟧) : R :=
  unrolledSum fun (i : Fin n) => x[i] * y[i]

/-- The matrix-vector product `A v`, `(A v)ᵢ = Σⱼ Aᵢⱼ vⱼ`. -/
@[inline] def matVecMul (A : R^⟦m, n⟧) (v : R^⟦n⟧) :
    R^⟦m⟧ :=
  ⊞ i => unrolledSum fun (j : Fin n) => A[i, j] * v[j]

/-- The matrix product `A B`, `(A B)ᵢⱼ = Σₗ Aᵢₗ Bₗⱼ`. -/
@[inline] def matMul (A : R^⟦m, k⟧) (B : R^⟦k, n⟧) :
    R^⟦m, n⟧ :=
  ⊞ i j => unrolledSum fun (l : Fin k) => A[i, l] * B[l, j]

/-- The Frobenius inner product `Σᵢⱼ Aᵢⱼ Bᵢⱼ`, the rows summed left to right.

The row sums go through a vector (`⊞`), not a nested `unrolledSum`: the inner sum is a lambda
inside the outer one, and inlining 18 alternatives into each of the 136 unrolled terms of the other
makes the generic definition take minutes to compile (and `maxHeartbeats` to run out). At a literal
shape the vector is a constructor whose fields are read at once, so the compiled code is the same
straight-line code. -/
@[inline] def ddot (A B : R^⟦m, n⟧) : R :=
  let rows : R^⟦m⟧ := ⊞ i => unrolledSum fun (j : Fin n) => A[i, j] * B[i, j]
  unrolledSum fun (i : Fin m) => rows[i]

instance instInner : Inner R (R^⟦n⟧) where
  inner x y := dot x y

end Products

section Norm

variable [ROps R]

/-- The Euclidean norm `sqrt (dot x x)`, through `ROps.sqrt`. -/
@[inline] def norm (x : R^⟦n⟧) : R :=
  ROps.sqrt (dot x x)

instance instRNorm : RNorm (R^⟦n⟧) R where
  rnormSq x := dot x x
  rnorm x := norm x

end Norm

section Outer

variable [Mul R]

/-- The outer product `u vᵀ`, `(u vᵀ)ᵢⱼ = uᵢ vⱼ`. -/
@[inline] def outer (u : R^⟦m⟧) (v : R^⟦n⟧) : R^⟦m, n⟧ :=
  ⊞ i j => u[i] * v[j]

end Outer

/-- The transpose `Aᵀ`, `(Aᵀ)ⱼᵢ = Aᵢⱼ`. -/
@[inline] def transpose (A : R^⟦m, n⟧) : R^⟦n, m⟧ :=
  ⊞ j i => A[i, j]

/-- The trace `Σᵢ Aᵢᵢ`. -/
@[inline] def trace [Add R] [Zero R] (A : R^⟦n, n⟧) : R :=
  unrolledSum fun (i : Fin n) => A[i, i]

end SmallTensor

end Contractions

/-! ## The determinant and the inverse

`SmallTensor.det A` is the Laplace (cofactor) expansion along the first row, generic in the family
`[SmallTensorOps R Rs]` and the scalar, written once, and computed on the component function
`fun i j => A[i, j]`: a minor is the function `fun i k => a i.succ (j.succAbove k)`, so no minor
`SmallTensor` is ever built.

* `detFn n a` is the recursion on the component function `a : Fin n → Fin n → R`:
  `detFn 0 a = 1`, `detFn 1 a = a 0 0`, and
  `detFn (n + 2) a = unrolledAltSum fun j => a 0 j * detFn (n + 1) (minor of a at column j)`.
  It is the value of `det` for every `n`, and its law is `detFn_eq_det` (`LinAlgLemmas.lean`): under
  `[CommRing R]` it is `Matrix.det`.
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
counts of the closed forms (`Tests/SmallTensor/Det.lean`). Evaluation order: the expansion along the
first row, `((A₀₀ M₀₀ - A₀₁ M₀₁) + A₀₂ M₀₂) - …`, each minor `Mᵢⱼ` expanded the same way.

`SmallTensor.inv A` is the adjugate times `1 / det A`, its cofactors computed by the same `detUnrolled`
on minors read from `A`, so no minor `SmallTensor` is built either. Its laws are in `LinAlgLemmas.lean`, under `[Field R]`:
`matrixEquiv_inv` (`matrixEquiv A.inv = (matrixEquiv A)⁻¹`, with no hypothesis, as `1 / 0 = 0` and
`Ring.inverse 0 = 0`), and `matrixEquiv_matMul_inv`, `matrixEquiv_inv_matMul` for `det A ≠ 0`. At `Float64`,
`h(2, 2)` and `h(3, 3)`, `inv` is straight-line code with one constructor and one division.

The exact laws of `det` (`det_eq_det`) and `inv` (`matrixEquiv_inv`) are in `LinAlgLemmas.lean`. -/

section Det

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

/-- `Fin.succAbove` through a `Nat` comparison, which the compiler folds at literal indices. -/
@[inline] def succAboveNat (j : Fin (n + 1)) (k : Fin n) : Fin (n + 1) :=
  if k.val < j.val then ⟨k.val, by omega⟩ else ⟨k.val + 1, by omega⟩

section Laplace

variable [Add R] [Sub R] [Mul R] [Zero R]

/-- One Laplace step: the expansion of `a` along its first row, with `d` the determinant of the
minors. The reads and the call of `d` are under `inline`, so that at a literal size the iterates
of `detStep` compile to straight-line code (`detUnrolled`). -/
@[inline] def detStep {n : Nat}
    (d : (Fin (n + 1) → Fin (n + 1) → R) → R) (a : Fin (n + 2) → Fin (n + 2) → R) : R :=
  unrolledAltSum fun j : Fin (n + 2) =>
    inline (a ⟨0, by omega⟩ j) *
      inline (d fun i k => inline (a ⟨i.val + 1, by omega⟩ (succAboveNat j k)))

section WithOne

variable [One R]

/-- The determinant of the matrix with components `a i j`, by Laplace expansion along the first
row; `detFn 0 a = 1`. -/
def detFn : (n : Nat) → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | 1, a => a 0 0
  | n + 2, a => unrolledAltSum fun j : Fin (n + 2) =>
      a 0 j * detFn (n + 1) (fun i k => a i.succ (j.succAbove k))

/-- `detFn n`, with the sizes `n ≤ 4` dispatched to the iterates of `detStep`, which unroll at a
literal size. The lambdas are written out (`fun b => detStep … b`, not `detStep …`) so that the
compiler inlines them. The last pattern is `n + 5`, not `n`: the match is then a chain of `Nat`
`cases`, which the compiler reduces at a literal `n` before it specializes; with `n` it is a chain
of `Nat.decEq` tests, reduced only later, and every module using `det` would get an unused
specialization of `detFn`. -/
@[inline] def detUnrolled : (n : Nat) → (Fin n → Fin n → R) → R
  | 0, _ => 1
  | 1, a => inline (a ⟨0, by omega⟩ ⟨0, by omega⟩)
  | 2, a => detStep (fun b => inline (b ⟨0, by omega⟩ ⟨0, by omega⟩)) a
  | 3, a => detStep (fun b => detStep (fun c => inline (c ⟨0, by omega⟩ ⟨0, by omega⟩)) b) a
  | 4, a => detStep (fun b => detStep (fun c => detStep
      (fun d => inline (d ⟨0, by omega⟩ ⟨0, by omega⟩)) c) b) a
  | n + 5, a => detFn (n + 5) a

/-- The determinant of a square matrix, by Laplace expansion along the first row, for every `n`;
`det A = 1` at `n = 0`. -/
@[inline] def det (A : R^⟦n, n⟧) : R :=
  detUnrolled n fun i j => A[i, j]

/-! ### The dispatch is the recursion -/

end WithOne

end Laplace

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
    (A : R^⟦n, n⟧) : R^⟦n, n⟧ :=
  match n, A with
  | 0, _ => 0
  | 1, A => const (1 / A.det)
  | n + 2, A =>
    let r := 1 / A.det
    let nr := -r
    ⊞ i j => (detUnrolled (n + 1) fun k l => A[succAboveNat j k, succAboveNat i l]) *
      if (i.val + j.val) &&& 1 = 0 then r else nr

end SmallTensor

end Det

/-! ## The permanent

`SmallTensor.perm A` is the Laplace expansion of `det` with every sign `+`, so
`perm A = ∑ σ, ∏ i, A[i, σ i]` (`perm_eq_sum_prod`, `perm_eq_permanent`): the magnitude that a
determinant filter compares the determinant with (the Leibniz sum with absolute values).

It shares the recursion and the unrolling of `det` (`detFn`, `detStep`, `detUnrolled`), by
instantiating their `Sub` with the addition (`addAsSub`): `permFn` is `detFn` and `perm` is
`detUnrolled` at that `Sub`, so the mechanism that makes `det` straight-line code at `h(1, 1)` to
`h(4, 4)` is the one of `perm`, and `LinAlg.lean` is untouched. The alternative, a `sum` function
parameter of `detStep`, would make the fallback at `n ≥ 5` carry `sum` as a closure and change
`det`; here `det` stays as it is and `perm` needs no `Sub R`.

The value of `permFn` is the same recursion with `unrolledSum` (`permFn_add_two`), because
`unrolledAltSum` at `addAsSub` is `unrolledSum` (`unrolledAltSum_addAsSub`).

Evaluation order: the expansion along the first row, `((A₀₀ M₀₀ + A₀₁ M₀₁) + A₀₂ M₀₂) + …`, each
minor `Mᵢⱼ` expanded the same way.

The exact laws, `perm_eq_permanent` and `perm_eq_sum_prod`, are in `LinAlgLemmas.lean`. -/

section Perm

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

section Recursion

variable [Add R] [Mul R] [Zero R] [One R]

/-- The permanent of the matrix with components `a i j`: `detFn` with every sign `+`. -/
def permFn (n : Nat) (a : Fin n → Fin n → R) : R :=
  @detFn R _ addAsSub _ _ _ n a

/-- The permanent of a square matrix, by Laplace expansion along the first row with every sign
`+`, for every `n`; `perm A = 1` at `n = 0`. -/
@[inline] def perm (A : R^⟦n, n⟧) : R :=
  letI := addAsSub (R := R)
  detUnrolled n fun i j => A[i, j]

/-! ### The recursion -/

end Recursion

end SmallTensor

end Perm

/-! ## The cross product

`SmallTensor.cross A` for `A : R^⟦n, n + 1⟧` (the `n` vectors are the rows) is the vector
whose component `j` is the signed cofactor `(-1)^(n + j) · det (A without column j)`, so that for
every vector `w`, `dot (cross A) w` is the determinant of the matrix with the rows of `A` and `w`
as its **last** row (`cofactorFn_eq` is the component law, in `LinAlgLemmas.lean`). It is orthogonal to
every row of `A`. At `n = 2` it is Mathlib's `⨯₃` (`vecEquiv_cross₃`, in `LinAlgLemmas.lean`).

* `crossFn n a` is the vector built on the component function `a : Fin n → Fin (n + 1) → R`: its
  components are `cofactorFn n a j`, the minors computed by `detUnrolled`, so no minor `SmallTensor`
  is built. `cross` and the binary form `cross₃` are applications of `crossFn`: there is one
  definition.
* The sign is not a negation. For `n ≥ 2` the cofactor of odd parity is the determinant of the
  minor with its first two columns swapped (`swapFirstTwo`), so the code has no `Float.neg`: at
  `Float64`, `cross₃` is 6 multiplications, 3 subtractions and one constructor, no closure
  (`Tests/SmallTensor/Cross.lean`). At `n = 1` the odd cofactor is `-a 0 j'`, one `Float.neg`. -/

section Cross

open Tensor FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs] {n : Nat}

/-- Swaps the indices `0` and `1`. -/
@[inline] def swapFirstTwo {n : Nat} (k : Fin (n + 2)) : Fin (n + 2) :=
  if k.val = 0 then ⟨1, by omega⟩ else if k.val = 1 then ⟨0, by omega⟩ else k

section Cross

variable [Add R] [Sub R] [Mul R] [Neg R] [Zero R] [One R]

/-- The signed cofactor at column `j` of the matrix with components `a i k`, `(-1)^(n + j)` times
the determinant without column `j`. An odd sign is a swap of the first two columns of the minor
for `n ≥ 2`, and a negation for `n = 1`. -/
@[inline] def cofactorFn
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
@[inline] def crossFn
    (n : Nat) (a : Fin n → Fin (n + 1) → R) : R^⟦n + 1⟧ :=
  ⊞ j => cofactorFn n a j

/-- The cross product of the `n` rows of `A`, a vector of dimension `n + 1`. -/
@[inline] def cross
    (A : R^⟦n, n + 1⟧) : R^⟦n + 1⟧ :=
  crossFn n fun i j => A[i, j]

/-- The cross product of two vectors of dimension `3`, Mathlib's `⨯₃`: `crossFn` at `n = 2`. -/
@[inline] def cross₃
    (u v : R^⟦3⟧) : R^⟦3⟧ :=
  crossFn 2 fun i j => if i.val = 0 then u[j] else v[j]

end Cross

/-! ### Rows and appended rows -/

section Rows

variable {m : Nat}

/-- The matrix with the rows of `A` and then the row `w`. -/
@[inline] def snocRow (A : R^⟦m, n⟧) (w : R^⟦n⟧) : R^⟦m + 1, n⟧ :=
  ⊞ i j => if h : i.val < m then A[i.val, j.val] else w[j.val]

/-- The row `i` of `A`, as a vector. -/
@[inline] def row (A : R^⟦m, n⟧) (i : Fin m) : R^⟦n⟧ :=
  ⊞ j => A[i.val, j.val]

end Rows

end SmallTensor

end Cross

end NumLean
