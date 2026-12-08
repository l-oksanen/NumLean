/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Lib.Gemm.Packed
public import NumLean.Kernel.Lib.Internal.Gemm.TileCP

/-!
# The matrix product on packed panels of `B`: the proof of its entries

`Gemm.Internal.read_packB` and `Gemm.Internal.getElem_tiledCP`, stated in `Lib/Gemm/PackedLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The panels of a batch hold the entries of `B` where the tiles read them**, in every model: for `0 < tn ≤ J`
and a matrix `b < NB`, `k < K`, `j < J`, the panels read at the position of `Gemm.readB` with the parameters of
the panels (`Gemm.Lemmas.readB_panels`, `GX = ⌈J / tn⌉`) are `B` read at `bo + b bb + k br + j bc`. -/
theorem Gemm.Internal.read_packB (tn NB J K : Nat) (htn : 0 < tn) (hJ : tn ≤ J) (bo bb br bc : Int)
    (B : AnyBuf R .real) (b k j : Nat) (hb : b < NB) (hk : k < K) (hj : j < J) :
    (AnyBuf.ofTensor (Gemm.packB tn NB J K bo bb br bc B)).view.read
        (Gemm.readB tn J 0 ((((J + tn - 1) / tn) * K * tn : Nat) : Int) ((K * tn : Nat) : Int) (tn : Int) 0 b k j)
      = B.view.read (bo + (b : Int) * bb + (k : Int) * br + (j : Int) * bc) := by
  obtain ⟨hc1, hc2, hc3⟩ := Gemm.Internal.tile_of J tn j htn hJ hj
  have hpos : Gemm.readB tn J 0 ((((J + tn - 1) / tn) * K * tn : Nat) : Int) ((K * tn : Nat) : Int) (tn : Int) 0 b k j
      = ((((b * ((J + tn - 1) / tn) + j / tn) * K + k) * tn + (j - min (j / tn * tn) (J - tn)) : Nat) : Int) := by
    rw [Gemm.Lemmas.readB_panels, Gemm.Internal.tileStart_eq J tn _ hJ]
    have ej : ((min (j / tn * tn) (J - tn) : Nat) : Int) + ((j - min (j / tn * tn) (J - tn) : Nat) : Int) = (j : Int) := by
      omega
    rw [← ej]
    push_cast
    ring
  have hlt : ((b * ((J + tn - 1) / tn) + j / tn) * K + k) * tn + (j - min (j / tn * tn) (J - tn))
      < NB * ((J + tn - 1) / tn * K * tn) := by
    have h1 : (b * ((J + tn - 1) / tn) + j / tn) * K + k < NB * ((J + tn - 1) / tn) * K :=
      Nat.mul_add_lt_mul_of_lt_of_lt_right (Nat.mul_add_lt_mul_of_lt_of_lt_right hb hc3) hk
    have h2 := Nat.mul_add_lt_mul_of_lt_of_lt_right h1 hc2
    exact lt_of_lt_of_eq h2 (by ring)
  rw [hpos, AnyBuf.Lemmas.read_ofTensor (Gemm.packB tn NB J K bo bb br bc B) ⟨_, hlt⟩]
  unfold Gemm.packB
  exact Kernel.Lemmas.getElem_run_of_store (gemmPackB tn) ((J : Int), ((K : Int), (bo, (bb, (br, (bc, ()))))))
    (B, ()) [NB, K, (J + tn - 1) / tn] _ _ _ _ hlt
    (Gemm.Internal.packB_store_mem tn J K NB htn hJ bo bb br bc B.view b j k hb hj hk)

/-- **The entries of the product on the panels of `B`, in every model**: those of `Gemm.tiledC`
(`Gemm.Lemmas.getElem_tiledC`), bit for bit: for `0 < tm ≤ I` and `0 < tn ≤ J`, the entry `(i, j)`, at
`i * J + j`, is `alpha` times the fused fold over `k` of the products of the entries of the two row-major operands,
in the order of `k`. -/
theorem Gemm.Internal.getElem_tiledCP (tm tn mb I J K : Nat) (htm : 0 < tm) (htn : 0 < tn) (hI : tm ≤ I) (hJ : tn ≤ J)
    (alpha : R) (A : AnyBuf R .real) (bo br bc : Int) (B : AnyBuf R .real) (i : Fin I) (j : Fin J) :
    (Gemm.tiledCP tm tn mb I J K alpha A bo br bc B)[(⟨i.val * J + j.val,
        Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt j.isLt⟩ : Fin (I * J))]
      = alpha * Update.fmaSum (fun k => A.view.read (((i.val * K + k : Nat) : Int)))
          (fun k => B.view.read (bo + (k : Int) * br + (j.val : Int) * bc)) K := by
  obtain ⟨hMB, hcov⟩ := Gemm.Lemmas.rowBlocks_cover ((I + tm - 1) / tm) mb (Nat.div_pos (by omega) htm)
  have hs := Gemm.Internal.tileCP_store_mem tm tn I J K _ _ htm htn hI hJ hMB hcov alpha A.view
    (AnyBuf.ofTensor (Gemm.packB tn 1 J K bo 0 br bc B)).view i.val j.val i.isLt j.isLt
  unfold Gemm.tiledCP
  refine (Kernel.Lemmas.getElem_run_of_store (gemmTileCP tm tn)
    ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (AnyBuf.ofTensor (Gemm.packB tn 1 J K bo 0 br bc B), ()))
    _ _ _ (i.val * J + j.val) _ _ hs).trans ?_
  congr 1
  refine Gemm.Internal.fmaSum_congr K fun k hk => ⟨rfl, ?_⟩
  obtain ⟨hc1, hc2, hc3⟩ := Gemm.Internal.tile_of J tn j.val htn hJ j.isLt
  -- the position of the panels that the tile reads, as a natural number below their size
  have hpos : (((j.val / tn : Nat) : Int) * (K : Int) + (k : Int)) * (tn : Int)
        + ((j.val - min (j.val / tn * tn) (J - tn) : Nat) : Int)
      = ((((0 * ((J + tn - 1) / tn) + j.val / tn) * K + k) * tn + (j.val - min (j.val / tn * tn) (J - tn)) : Nat) : Int) := by
    push_cast; ring
  have hlt : ((0 * ((J + tn - 1) / tn) + j.val / tn) * K + k) * tn + (j.val - min (j.val / tn * tn) (J - tn))
      < 1 * ((J + tn - 1) / tn * K * tn) := by
    have h1 : j.val / tn * K + k < (J + tn - 1) / tn * K := by
      have := Nat.mul_le_mul_right K (show j.val / tn + 1 ≤ (J + tn - 1) / tn by omega)
      rw [Nat.add_mul, Nat.one_mul] at this
      omega
    have := Nat.mul_le_mul_right tn (show j.val / tn * K + k + 1 ≤ (J + tn - 1) / tn * K by omega)
    rw [Nat.add_mul, Nat.one_mul] at this
    simp only [Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    omega
  rw [hpos]
  refine (AnyBuf.Lemmas.read_ofTensor (Gemm.packB tn 1 J K bo 0 br bc B) ⟨_, hlt⟩).trans ?_
  unfold Gemm.packB
  have hm := Gemm.Internal.packB_store_mem tn J K 1 htn hJ bo 0 br bc B.view 0 j.val k Nat.one_pos j.isLt hk
  refine (Kernel.Lemmas.getElem_run_of_store (gemmPackB tn) ((J : Int), ((K : Int), (bo, ((0 : Int), (br, (bc, ()))))))
    (B, ()) [1, K, (J + tn - 1) / tn] _ _ _ _ hlt hm).trans ?_
  congr 1
  push_cast
  ring

end NumLean.KernelLang
