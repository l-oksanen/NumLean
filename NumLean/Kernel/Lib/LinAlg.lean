/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.MatrixLemmas

/-!
# LinAlg: linear algebra to call from kernels

The linear algebra of the kernel language, written **in the kernel language**. Each function is declared with
`kernel_fn`: its specification is the function of NumLean's small tensors, its implementation is kernel notation,
and `correct` proves that they agree in every model (so also bit for bit on floats: the implementation does the
operations of NumLean's definition in the same order).

This file is the place to look to learn how to add a function of your own:

* the binders in braces are **static parameters**: Lean values known when a kernel is built (here the sizes). The
  implementation is built for each of them; the proof is stated once for all;
* `vec% i in [0:n] => e` and `mat% i in [0:m], j in [0:n] => e` build a vector or a matrix from a formula for its
  components, and `sum% l in [0:k], e` is a sum; all three are written out for the sizes of the call. A component
  at such an index (`A[i, l]`) has no bounds test;
* a body may also have `let`, `let mut`, loops and branches, and may call other kernel functions
  (`Tests/Kernel/Lib/Functions.lean` has examples: `horner`, `rayleigh`, `traceRayleigh`);
* `correct` states that running the implementation sets the destination `d` to `spec` of the arguments and
  changes nothing else. For an implementation that is one `return e`, `Stmt.Lemmas.eval_assign_eq` reduces it to
  "`e` evaluates to `spec`", and the lemmas of `IR/MatrixLemmas.lean` say what each piece of the notation evaluates
  to (`Expr.Lemmas.eval_ofFn2` for `mat%`, `eval_sumFin` for `sum%`, `eval_matGet` for `A[i, j]`, …): the proofs below
  follow the shape of the implementation.

`det` and `inv` are the exception: their implementations recurse on the size (a Laplace expansion), which the
kernel notation cannot express yet, so they are built by Lean functions (`Expr.det`, `Expr.inv` in `IR/Matrix.lean`)
through `KFun.ofExpr`, the way to give an implementation as a Lean function on expressions.

A kernel finds these functions by name: a name that is not in scope is looked up in the namespace
`KernelLang.KFun`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The identity matrix in the model: the specification of `eye`. -/
def identity {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (n : Nat) :
    SmallTensor R h(n, n) :=
  SmallTensor.ofFn2 fun i j => if i.val = j.val then (1 : R) else 0

namespace KFun

/-- `matmul(A, B)`: the matrix product; entry `(i, j)` is `A i 0 * B 0 j + A i 1 * B 1 j + …`, left-associated
(NumLean's `SmallTensor.matMul`). -/
kernel_fn matmul {m k n : Nat} (A : real[m, k]) (B : real[k, n]) : real[m, n] where
  spec := SmallTensor.matMul A B
  impl := return mat% i in [0:m], j in [0:n] => sum% l in [0:k], A[i, l] * B[l, j]
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    -- one `return e`: the value of `e` is the specification
    refine Stmt.Lemmas.eval_assign_eq ?_
    -- a `mat%` is `SmallTensor.ofFn2`, entry by entry; a `sum%` is NumLean's sum, term by term
    rw [Expr.Lemmas.eval_ofFn2]
    unfold SmallTensor.matMul
    congr 1
    funext i j
    rw [Expr.Lemmas.eval_sumFin]
    congr 1
    funext l
    exact congrArg₂ (· * ·) (Expr.Lemmas.eval_matGet c ρ _ i l) (Expr.Lemmas.eval_matGet c ρ _ l j)

/-- `matvec(A, v)`: the product of a matrix and a vector (NumLean's `SmallTensor.matVecMul`). -/
kernel_fn matvec {m n : Nat} (A : real[m, n]) (v : real[n]) : real[m] where
  spec := SmallTensor.matVecMul A v
  impl := return vec% i in [0:m] => sum% j in [0:n], A[i, j] * v[j]
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    refine Stmt.Lemmas.eval_assign_eq ?_
    rw [Expr.Lemmas.eval_ofFn1]
    unfold SmallTensor.matVecMul
    congr 1
    funext i
    rw [Expr.Lemmas.eval_sumFin]
    congr 1
    funext j
    exact congrArg₂ (· * ·) (Expr.Lemmas.eval_matGet c ρ _ i j) (Expr.Lemmas.eval_vecGet c ρ _ j)

/-- `transpose(A)` (NumLean's `SmallTensor.transpose`). -/
kernel_fn transpose {m n : Nat} (A : real[m, n]) : real[n, m] where
  spec := SmallTensor.transpose A
  impl := return mat% j in [0:n], i in [0:m] => A[i, j]
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    refine Stmt.Lemmas.eval_assign_eq ?_
    rw [Expr.Lemmas.eval_ofFn2]
    unfold SmallTensor.transpose
    congr 1
    funext j i
    exact Expr.Lemmas.eval_matGet c ρ _ i j

/-- `outer(u, v)`: the matrix `u vᵀ` (NumLean's `SmallTensor.outer`). -/
kernel_fn outer {m n : Nat} (u : real[m]) (v : real[n]) : real[m, n] where
  spec := SmallTensor.outer u v
  impl := return mat% i in [0:m], j in [0:n] => u[i] * v[j]
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    refine Stmt.Lemmas.eval_assign_eq ?_
    rw [Expr.Lemmas.eval_ofFn2]
    unfold SmallTensor.outer
    congr 1
    funext i j
    exact congrArg₂ (· * ·) (Expr.Lemmas.eval_vecGet c ρ _ i) (Expr.Lemmas.eval_vecGet c ρ _ j)

/-- `eye()`: the identity matrix, of the size the context fixes. -/
kernel_fn eye {n : Nat} : real[n, n] where
  spec := identity n
  impl := return mat% i in [0:n], j in [0:n] => select(i == j, 1, 0)
  correct := by
    intro R _ Rt _ S Γ c ρ xs d
    refine Stmt.Lemmas.eval_assign_eq ?_
    rw [Expr.Lemmas.eval_ofFn2]
    unfold identity
    congr 1
    funext i j
    show (bif ((i.val : Int) == (j.val : Int)) then (litNatVal 1 : R) else litNatVal 0) = _
    by_cases h : i.val = j.val
    · simp [h, litNatVal]
    · have h' : ((i.val : Int) == (j.val : Int)) = false := by simpa using h
      simp [h, h', litNatVal]

/-- `det(A)`: the determinant, by Laplace expansion along the first row (NumLean's `SmallTensor.det`), for every
size. The expansion recurses on the size, so the implementation is a Lean function (`Expr.det`). -/
def det {n : Nat} : KFun [.mat n n] .real :=
  ofExpr "det" (fun xs => SmallTensor.det xs.1) (fun xs => Expr.det xs.1) (fun c ρ xs => Expr.Lemmas.eval_det c ρ xs.1)

/-- `inv(A)`: the inverse, the transposed cofactors times `1 / det A` (NumLean's `SmallTensor.inv`), for every
size; its implementation is a Lean function (`Expr.inv`), as for `det`. -/
def inv {n : Nat} : KFun [.mat n n] (.mat n n) :=
  ofExpr "inv" (fun xs => SmallTensor.inv xs.1) (fun xs => Expr.inv xs.1) (fun c ρ xs => Expr.Lemmas.eval_inv c ρ xs.1)

end KFun

end NumLean.KernelLang
