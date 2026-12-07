/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm.Entry
public import NumLean.Kernel.Lib.Gemm.TileCLemmas

/-!
# The matrix product entry by entry, and the launches on flat matrices: what they compute

The theorems about the kernels and the launches of `Lib/Gemm/Entry.lean`, proved in
`Lib/Internal/Gemm/Entry.lean`:

* `gemmBatch.Lemmas.evalAt_eq`: the work item `g` computes `alpha` times the fused fold (`Update.fmaSum`) of the `K`
  terms `A[b, i, k] * B[b, k, j]` in the order of `k`, for the entry `(b, i, j)` at the row-major position `g`, in
  every model. With `ElemKernel.Lemmas.getElem_run` (`Run/ElemKernelLemmas.lean`) it is the entry of the launch;
* `gemmEntryA.Lemmas.evalAt_eq`: the work item `(i, j)` of `gemmEntryA` computes `alpha` times the fused fold over
  `k`;
* **`Gemm.Lemmas.getElem_entries`**: in every model, for every extent, the entry `(i, j)` of
  `Gemm.entries I J K alpha A B` is `alpha * Update.fmaSum (A[i K + k]) (B[k J + j]) K`. `Gemm.entries` is a launch
  of a per-element kernel (`ElemKernel.run`): a work item stores its element at its own position, and
  `ElemKernel.Lemmas.independent_toKernel` is the proof, which the launch takes by itself;
* **`Gemm.Lemmas.getElem_tiledC`**: in every model, for `0 < tm ≤ I` and `0 < tn ≤ J`, the entry of
  `Gemm.tiledC tm tn I J K alpha A B` at `i * J + j` is `alpha * Update.fmaSum (A[i K + k]) (B[k J + j]) K`: the
  fold of `gemmBatch` (`Ops.Lemmas.getElem_gemmNew`) and of `Gemm.entry` (`Ops.Lemmas.entry_eq_fmaSum`).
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
          (fun k => B.read (((g / (I * J) * (K * J) + k * J + g % J : Nat) : Int))) K :=
  gemmBatch.Internal.evalAt_eq I J K alpha A B g odims

/-- **What a work item of `gemmEntryA` computes**: for the entry `(i, j)` of an `I x J` launch, `alpha` times the
fused fold over `k`. -/
theorem gemmEntryA.Lemmas.evalAt_eq (K : Nat) (alpha : R) (A B : BufView R .real) (I J i j : Nat) (hj : j < J) :
    gemmEntryA.evalAt (R := R) ((K : Int), (alpha, ())) (A, (B, ())) (i * J + j) [I, J]
      = alpha * Update.fmaSum (fun k => A.read (((i * K + k : Nat) : Int)))
          (fun k => B.read (((k * J + j : Nat) : Int))) K :=
  gemmEntryA.Internal.evalAt_eq K alpha A B I J i j hj

section

variable {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-- **The entries of the product entry by entry, in every model**: `alpha` times the fused fold over `k` of the
products of the entries of the two row-major operands. -/
theorem Gemm.Lemmas.getElem_entries (I J K : Nat) (alpha : R) (A B : AnyBuf R .real) (i : Fin I)
    (j : Fin J) :
    (Gemm.entries I J K alpha A B)[(i, j)]
      = alpha * Update.fmaSum (fun k => A.view.read (((i.val * K + k : Nat) : Int)))
          (fun k => B.view.read (((k * J + j.val : Nat) : Int))) K :=
  Gemm.Internal.getElem_entries I J K alpha A B i j

/-- **The entries of the product by tiles stored into the product, in every model**: for `0 < tm ≤ I` and
`0 < tn ≤ J`, the entry `(i, j)`, at `i * J + j`, is `alpha` times the fused fold over `k` of the products of the
entries of the two row-major operands. The launch is independent and stores this entry
(`Gemm.Lemmas.tileC_independent`, `tileC_store_mem`). -/
theorem Gemm.Lemmas.getElem_tiledC (tm tn I J K : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (A B : AnyBuf R .real) (i : Fin I) (j : Fin J) :
    (Gemm.tiledC tm tn I J K alpha A B)[(⟨i.val * J + j.val,
        Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt j.isLt⟩ : Fin (I * J))]
      = alpha * Update.fmaSum (fun k => A.view.read (((i.val * K + k : Nat) : Int)))
          (fun k => B.view.read (((k * J + j.val : Nat) : Int))) K :=
  Gemm.Internal.getElem_tiledC tm tn I J K htm htn hI hJ alpha A B i j

end

end NumLean.KernelLang
