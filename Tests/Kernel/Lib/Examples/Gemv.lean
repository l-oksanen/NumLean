/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The matrix-vector product as a per-element kernel

`gemv`: `y = A x` for an `I x K` matrix `A` (row-major, flat) and a vector `x` of `K`. The work item `i` of a
launch over `I` computes the entry `i`: the terms `A[i, k] * x[k]` added in the order of `k`, from `0`. A kernel used
by the tests (`Tests/Kernel/Lib/GemvTheorems.lean`, the analyses of `Tests/Kernel/Machine/`).

`Gemv.Lemmas.evalAt_eq` says so in every model. A launch is `ElemKernel.run` (`Run/ElemKernel.lean`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Examples

open NumLean.KernelLang NumLean.Tensor

/-- The matrix-vector product: the work item `gid` is the row; `K` is the length of a row. -/
def gemv : ElemKernel .real := kernel% (K : int) [A, x] =>
  let mut acc : real := 0
  for k in [0:K] do
    acc := acc + A[gid * K + k] * x[k]
  return acc

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `gemv` computes**: the fold of the `K` terms `A[i, k] * x[k]` in the order of `k`. -/
theorem Gemv.Lemmas.evalAt_eq (K : Nat) (A x : BufView R .real) (i : Nat) (odims : List Nat) :
    gemv.evalAt (R := R) ((K : Int), ()) (A, (x, ())) i odims
      = accSum 0 (fun k => A.read (((i * K + k : Nat)) : Int) * x.read ((k : Nat) : Int)) K := by
  simp only [gemv, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, RBin.eval, IBin.eval,
    Expr.loadN]
  rw [Lemmas.forLoop_acc_fst, Int.sub_zero, Int.toNat_natCast]
  refine Lemmas.accSum_congr _ _ fun k _ => ?_
  simp only [Int.zero_add]
  push_cast
  rfl

end NumLean.Tests.KernelLang.Examples
