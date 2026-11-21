module

public import NumLean.Kernel.Lib.Blas
public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.IndexLemmas

/-!
# What the vector and matrix kernels compute, in every model

* `Blas.Lemmas.vecMat_evalAt`: the work item `j` of `vecMat` computes the fold of `x[k] * A[k, j]` over `k`;
* `Blas.Lemmas.outerK_evalAt`: the work item at the position `gid` of the grid computes `u[row] * v[column]`;
* `Blas.Lemmas.axpyK_evalAt`: `a * x[i] + y[i]`; `addK_evalAt`, `subK_evalAt`, `negK_evalAt`, `scalK_evalAt`.

The kernels are in `Lib/Blas.lean`; the public list of these theorems is `Lib/BlasLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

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

end NumLean.KernelLang
