module

public import NumLean.Kernel.Lib.Gemv
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The matrix-vector product computes the fold over `k`, in every model

`Gemv.Lemmas.evalAt_eq`: the work item `i` of `gemv` computes `0 + A[i, 0] x[0] + A[i, 1] x[1] + …`, the `K`
terms in the order of `k` (`accSum`), in every model: on the floats this fixes the bits.

The kernel is in `Lib/Gemv.lean`; the public list of these theorems is `Lib/GemvLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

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

end NumLean.KernelLang
