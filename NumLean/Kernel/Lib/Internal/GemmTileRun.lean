module

public import NumLean.Kernel.Lib.GemmTileRun

/-!
# The matrix product by tiles stored into the product: its entries

`Gemm.Lemmas.getElem_tiledC`: the entries of `Gemm.tiledC` (`Lib/GemmTileRun.lean`), in every model.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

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
  Kernel.Lemmas.getElem_run_of_store (gemmTileC tm tn) _ (A, (B, ())) _ _ _ (i.val * J + j.val) _ _
    (Gemm.Lemmas.tileC_store_mem tm tn I J K htm htn hI hJ alpha A.view B.view i.val j.val i.isLt j.isLt)

end NumLean.KernelLang
