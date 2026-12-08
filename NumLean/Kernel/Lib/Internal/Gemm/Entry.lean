/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.EvalLemmas
public import NumLean.Kernel.IR.IndexLemmas
public import NumLean.Kernel.IR.KFunLemmas
public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Lib.Internal.Gemm.TileC
public import NumLean.Kernel.Lib.Internal.Update
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas

/-!
# The matrix product entry by entry, and the launches on flat matrices: the proofs

* `gemmBatch.Internal.evalAt_eq`: the work item `g` of `gemmBatch` computes `alpha` times the fused fold
  (`Update.fmaSum`) of the `K` terms `A[b, i, k] * B[b, k, j]` in the order of `k`, in every model;
* `gemmEntryA.Internal.evalAt_eq`: what a work item of `gemmEntryA` computes;
* `Gemm.Internal.getElem_entries`, `Gemm.Internal.getElem_tiledC`: the entries of the launches `Gemm.entries` and
  `Gemm.tiledC` (a batch, the operands through their strides), in every model.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **What a work item of `gemmBatch` computes**: `alpha` times the fused fold of the `K` terms
`A[b, i, k] * B[b, k, j]` in the order of `k`, for the entry `(b, i, j)` at the row-major position `g`. -/
theorem gemmBatch.Internal.evalAt_eq (I J K : Nat) (alpha : R) (A B : BufView R .real) (g : Nat) (odims : List Nat) :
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
  refine (Update.Internal.forLoop_fmaSum _ _ K).trans ?_
  congr 1

/-- **What a work item of `gemmEntryA` computes**: for the entry `(i, j)` of an `I x J` launch, `alpha` times the
fused fold over `k`. -/
theorem gemmEntryA.Internal.evalAt_eq (K : Nat) (alpha : R) (A B : BufView R .real) (I J i j : Nat) (hj : j < J) :
    gemmEntryA.evalAt (R := R) ((K : Int), (alpha, ())) (A, (B, ())) (i * J + j) [I, J]
      = alpha * Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int)))
          (fun k => B.read (((k * J + j : Nat) : Int))) K := by
  simp only [gemmEntryA, ElemKernel.evalAt, Body.eval, Stmt.eval, Expr.eval, Env.get, Env.set, Bufs.get, RBin.eval,
    IBin.eval, Expr.loadN, Prim.Lemmas.eval_call, EArgs.eval, Lib.fma]
  simp only [(Gemm.Internal.axisIndex_pair I J i j hj).1, (Gemm.Internal.axisIndex_pair I J i j hj).2,
    List.getD_cons_zero, List.getD_cons_succ]
  have key := NumLean.KernelLang.Lemmas.forLoop_fold_fst_dep 0 ((K : Int) - 0).toNat
    (fun (ρ : Int × Int × Int × Unit) k (acc : R) =>
      ROps.fma (A.read (ρ.2.1 * (K : Int) + k)) (B.read (k * ρ.2.2.1 + ρ.1)) acc)
    (litNatVal 0, (j : Int), (i : Int), (J : Int), ())
  refine congrArg (alpha * ·) ((congrArg Prod.fst key).trans ?_)
  rw [Int.sub_zero, Int.toNat_natCast]
  refine (Update.Internal.forLoop_fmaSum _ _ K).trans ?_
  congr 1

section

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The entries of the product entry by entry, in every model**: `alpha` times the fused fold over `k` of the
products of the entries of the two row-major operands. -/
theorem Gemm.Internal.getElem_entries (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) (i : Fin I)
    (j : Fin J) :
    (Gemm.entries I J K alpha A B)[(i, j)]
      = alpha * Update.fmaSum (fun k => A.view.read (((i.val * K + k : Nat) : Int)))
          (fun k => B.view.read (((k * J + j.val : Nat) : Int))) K := by
  unfold Gemm.entries
  refine (ElemKernel.Lemmas.getElem_run gemmEntryA _ _ (Fin I × Fin J) (i, j)).trans ?_
  have hg : (IndexType.toFin (i, j)).val = i.val * J + j.val := IndexType.val_toFin_pair i j
  show gemmEntryA.evalAt ((K : Int), (alpha, ())) (A.view, (B.view, ()))
    (IndexType.toFin (i, j)).val [I, J] = _
  rw [hg, gemmEntryA.Internal.evalAt_eq K alpha _ _ I J i.val j.val j.isLt]

/-- **The entries of a batch of products by tiles stored into the products, in every model**: for `0 < tm ≤ I`
and `0 < tn ≤ J`, the entry `(i, j)` of the product `b`, at `b (I J) + (i J + j)`, is `alpha` times the fused fold
over `k` of the products of the entries of the operands, read through their strides (`B` at `Gemm.readB`). The
launch is independent and stores this entry (`Gemm.Lemmas.tileC_independent`, `tileC_store_mem`). -/
theorem Gemm.Internal.getElem_tiledC (tm tn NB I J K : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I)
    (hJ : tn ≤ J) (alpha : R) (ao ab ar ac bo bb bg br bq : Int) (A B : AnyBuf R .real) (b : Fin NB) (i : Fin I)
    (j : Fin J) :
    (Gemm.tiledC tm tn NB I J K alpha ao ab ar ac bo bb bg br bq A B)[(⟨b.val * (I * J) + (i.val * J + j.val),
        Gemm.Internal.batch_pos_lt b.isLt i.isLt j.isLt⟩ : Fin (NB * (I * J)))]
      = alpha * Update.fmaSum
          (fun k => A.view.read (ao + (b.val : Int) * ab + (i.val : Int) * ar + (k : Int) * ac))
          (fun k => B.view.read (Gemm.readB tn J bo bb bg br bq b.val k j.val)) K :=
  Kernel.Lemmas.getElem_run_of_store (gemmTileC tm tn) _ (A, (B, ())) _ _ _ (b.val * (I * J) + (i.val * J + j.val))
    _ _ (Gemm.Internal.tileC_store_mem tm tn I J K NB htm htn hI hJ alpha ao ab ar ac bo bb bg br bq A.view B.view
      b.val i.val j.val b.isLt i.isLt j.isLt)

end

end NumLean.KernelLang
