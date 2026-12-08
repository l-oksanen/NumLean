/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Internal.Gemm.Packed

/-!
# The matrix product on packed panels of `B`: what it computes

* **`Gemm.Lemmas.read_packB`**: in every model, the panels of a batch (`Gemm.packB`) read where the tiles read
  them (`Gemm.readB` with the parameters of the panels) are the entries of `B` through its offset and strides.
* **`Gemm.Lemmas.getElem_tiledCP`**: in every model, for `0 < tm ≤ I` and `0 < tn ≤ J`, the entries of
  `Gemm.tiledCP` are those of `Gemm.tiledC` (`Gemm.Lemmas.getElem_tiledC`), bit for bit: the same terms in the
  order of `k`, read from the panels. Proved in `Lib/Internal/Gemm/Packed.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The panels of a batch hold the entries of `B` where the tiles read them**, in every model: for `0 < tn ≤ J`,
`b < NB`, `k < K`, `j < J`, the panels read at `Gemm.readB` with the parameters of the panels
(`Gemm.Lemmas.readB_panels`) are `B` read at `bo + b bb + k br + j bc`. -/
theorem Gemm.Lemmas.read_packB (tn NB J K : Nat) (htn : 0 < tn) (hJ : tn ≤ J) (bo bb br bc : Int)
    (B : AnyBuf R .real) (b k j : Nat) (hb : b < NB) (hk : k < K) (hj : j < J) :
    (AnyBuf.ofTensor (Gemm.packB tn NB J K bo bb br bc B)).view.read
        (Gemm.readB tn J 0 ((((J + tn - 1) / tn) * K * tn : Nat) : Int) ((K * tn : Nat) : Int) (tn : Int) 0 b k j)
      = B.view.read (bo + (b : Int) * bb + (k : Int) * br + (j : Int) * bc) :=
  Gemm.Internal.read_packB tn NB J K htn hJ bo bb br bc B b k j hb hk hj

/-- **The entries of the product on the panels of `B`, in every model**: those of `Gemm.tiledC`, bit for bit: the
fused fold over `k` of `A[i K + k]` and of `B` at `bo + k br + j bc`. -/
theorem Gemm.Lemmas.getElem_tiledCP (tm tn mb I J K : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (A : AnyBuf R .real) (bo br bc : Int) (B : AnyBuf R .real) (i : Fin I) (j : Fin J) :
    (Gemm.tiledCP tm tn mb I J K alpha A bo br bc B)[(⟨i.val * J + j.val,
        Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt j.isLt⟩ : Fin (I * J))]
      = alpha * Update.fmaSum (fun k => A.view.read (((i.val * K + k : Nat) : Int)))
          (fun k => B.view.read (bo + (k : Int) * br + (j.val : Int) * bc)) K :=
  Gemm.Internal.getElem_tiledCP tm tn mb I J K htm htn hI hJ alpha A bo br bc B i j

end NumLean.KernelLang
