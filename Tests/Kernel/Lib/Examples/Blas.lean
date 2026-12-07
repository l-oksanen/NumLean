/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.IndexLemmas

/-!
# Vector and matrix kernels with one work item per entry of the result

Kernels used by the tests (the theorems of `Tests/Kernel/Lib/BlasTheorems.lean`, and the analyses and the code
generation of `Tests/Kernel/Machine/`, `Tests/Kernel/Codegen/`, `Tests/Kernel/Host/`):

* `vecMat`: `y = x A` for a vector `x` of `K` and a `K x J` matrix `A` (row-major, flat); the work item `j`
  computes the terms `x[k] * A[k, j]` added in the order of `k`, from `0`.
* `outerK`: the outer product, launched over the grid `I x J`: the work item `(i, j)` computes `u[i] * v[j]`.
* `axpyK`: `a x + y`, entry by entry; `addK`, `subK`, `negK`, `scalK`: the operations of the module.

What each computes, in every model: `Blas.Lemmas.…_evalAt`. A launch is `ElemKernel.run` (`Run/ElemKernel.lean`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Examples

open NumLean.KernelLang NumLean.Tensor

/-- The vector-matrix product: the work item `gid` is the column; `K` and `J` are the extents of `A`. -/
def vecMat : ElemKernel .real := kernel% (K J : int) [x, A] =>
  let mut acc : real := 0
  for k in [0:K] do
    acc := acc + x[k] * A[k * J + gid]
  return acc

/-- The outer product `u vᵀ`, launched over the grid of its entries. -/
def outerK : ElemKernel .real := kernel% [u, v] @[i < _I, j < _J] =>
  return u[i] * v[j]

/-- `a x + y`. -/
def axpyK : ElemKernel .real := kernel% (a : real) [x, y] =>
  return a * x[gid] + y[gid]

/-- `x + y`. -/
def addK : ElemKernel .real := kernel% [x, y] => return x[gid] + y[gid]

/-- `x - y`. -/
def subK : ElemKernel .real := kernel% [x, y] => return x[gid] - y[gid]

/-- `-x`. -/
def negK : ElemKernel .real := kernel% [x] => return -x[gid]

/-- `a x`. -/
def scalK : ElemKernel .real := kernel% (a : real) [x] => return a * x[gid]

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `vecMat` computes**: the fold of the `K` terms `x[k] * A[k, j]` in the order of `k`. -/
theorem Blas.Lemmas.vecMat_evalAt (K J : Nat) (x A : BufView R .real) (j : Nat) (odims : List Nat) :
    vecMat.evalAt (R := R) ((K : Int), ((J : Int), ())) (x, (A, ())) j odims
      = accSum 0 (fun k => x.read ((k : Nat) : Int) * A.read (((k * J + j : Nat)) : Int)) K := by
  simp only [vecMat, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, RBin.eval, IBin.eval,
    Expr.loadN]
  rw [Lemmas.forLoop_acc_fst, Int.sub_zero, Int.toNat_natCast]
  refine Lemmas.accSum_congr _ _ fun k _ => ?_
  simp only [Int.zero_add]
  push_cast
  rfl

/-- **What a work item of `outerK` computes**: the product of the entries at its row and its column. -/
theorem Blas.Lemmas.outerK_evalAt (u v : BufView R .real) (gid : Nat) (odims : List Nat) :
    outerK.evalAt (R := R) () (u, (v, ())) gid odims
      = u.read ((gid : Int) / ((odims[1]?.getD 1 : Nat) : Int)) * v.read ((gid : Int).tmod ((odims[1]?.getD 1 : Nat) : Int)) := by
  simp only [outerK, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Bufs.get, RBin.eval, Expr.loadN,
    Expr.Lemmas.axisIndex_two_zero, Expr.Lemmas.axisIndex_two_one]

/-- **What a work item of `axpyK` computes.** -/
theorem Blas.Lemmas.axpyK_evalAt (a : R) (x y : BufView R .real) (i : Nat) (odims : List Nat) :
    axpyK.evalAt (R := R) (a, ()) (x, (y, ())) i odims = a * x.read (i : Int) + y.read (i : Int) := by
  simp only [axpyK, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Bufs.get, RBin.eval, Expr.loadN]

/-- **What a work item of `addK` computes.** -/
theorem Blas.Lemmas.addK_evalAt (x y : BufView R .real) (i : Nat) (odims : List Nat) :
    addK.evalAt (R := R) () (x, (y, ())) i odims = x.read (i : Int) + y.read (i : Int) := by
  simp only [addK, ElemKernel.evalAt, Body.eval, Expr.eval, Bufs.get, RBin.eval, Expr.loadN]

/-- **What a work item of `subK` computes.** -/
theorem Blas.Lemmas.subK_evalAt (x y : BufView R .real) (i : Nat) (odims : List Nat) :
    subK.evalAt (R := R) () (x, (y, ())) i odims = x.read (i : Int) - y.read (i : Int) := by
  simp only [subK, ElemKernel.evalAt, Body.eval, Expr.eval, Bufs.get, RBin.eval, Expr.loadN]

/-- **What a work item of `negK` computes.** -/
theorem Blas.Lemmas.negK_evalAt (x : BufView R .real) (i : Nat) (odims : List Nat) :
    negK.evalAt (R := R) () (x, ()) i odims = -x.read (i : Int) := by
  simp only [negK, ElemKernel.evalAt, Body.eval, Expr.eval, Bufs.get, RUn.eval, Expr.loadN]

/-- **What a work item of `scalK` computes.** -/
theorem Blas.Lemmas.scalK_evalAt (a : R) (x : BufView R .real) (i : Nat) (odims : List Nat) :
    scalK.evalAt (R := R) (a, ()) (x, ()) i odims = a * x.read (i : Int) := by
  simp only [scalK, ElemKernel.evalAt, Body.eval, Expr.eval, Env.get, Bufs.get, RBin.eval, Expr.loadN]

end NumLean.Tests.KernelLang.Examples
