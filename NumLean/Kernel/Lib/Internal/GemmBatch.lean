module

public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.GemmBatch
public import NumLean.Kernel.Lib.Internal.Update

/-!
# The batched matrix product: what a work item computes

* `gemmBatch.Lemmas.evalAt_eq`: the work item `g` of `gemmBatch` (`Lib/GemmBatch.lean`) computes `alpha` times the
  fused fold (`Update.fmaSum`) of the `K` terms `A[b, i, k] * B[b, k, j]` in the order of `k`, in every model.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `gemmBatch` computes**: `alpha` times the fused fold of the `K` terms
`A[b, i, k] * B[b, k, j]` in the order of `k`, for the entry `(b, i, j)` at the row-major position `g`. -/
theorem gemmBatch.Lemmas.evalAt_eq (I J K : Nat) (alpha : R) (A B : BufView R .real) (g : Nat) (odims : List Nat) :
    gemmBatch.evalAt (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) g odims
      = alpha * Update.fmaSum
          (fun k => A.read (((g / (I * J) * (I * K) + g / J % I * K + k : Nat) : Int)))
          (fun k => B.read (((g / (I * J) * (K * J) + k * J + g % J : Nat) : Int))) K := by
  simp only [gemmBatch, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, RBin.eval,
    IBin.eval, Expr.loadN, Prim.Lemmas.eval_call, EArgs.eval, Lib.fma]
  have hb : (g : Int).tdiv ((I : Int) * (J : Int)) = ((g / (I * J) : Nat) : Int) := by
    rw [← Nat.cast_mul, Int.ofNat_tdiv]
  have hi : ((g : Int).tdiv (J : Int)).tmod (I : Int) = ((g / J % I : Nat) : Int) := by
    rw [Int.ofNat_tmod, Int.ofNat_tdiv]
  have hj : (g : Int).tmod (J : Int) = ((g % J : Nat) : Int) := (Int.ofNat_tmod g J).symm
  rw [hb, hi, hj]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Int × Unit) i (acc : R) =>
      ROps.fma (A.read (ρ.2.2.1 * ((I : Int) * (K : Int)) + ρ.2.1 * (K : Int) + i))
        (B.read (ρ.2.2.1 * ((K : Int) * (J : Int)) + i * (J : Int) + ρ.1)) acc)
    (litNatVal 0, ((g % J : Nat) : Int), ((g / J % I : Nat) : Int), ((g / (I * J) : Nat) : Int), ())
  refine congrArg (alpha * ·) ((congrArg Prod.fst key).trans ?_)
  rw [Int.sub_zero, Int.toNat_natCast]
  refine (Update.Lemmas.forLoop_fmaSum _ _ K).trans ?_
  congr 1

end NumLean.KernelLang
