/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Internal.Dense
public import NumLean.Kernel.Complex.Internal.GemmTiled
public import NumLean.Kernel.Complex.Internal.Ops
public import NumLean.Kernel.Complex.Internal.Products
public import NumLean.Kernel.Lib.GemmLemmas
public import NumLean.Kernel.Complex.Ops.GemmTiled
public import NumLean.Kernel.Complex.ReprLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.LaunchLemmas

/-!
# The batched complex matrix product by tiles: it is the launch of `cgemmK`

The proofs of the theorems of `Complex/Ops/GemmTiledLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- An index below `n` is inside `⌈n / t⌉` tiles of `t`. -/
theorem Cx.Tile.Internal.lt_tiles {i n t : Nat} (ht : 0 < t) (h : i < n) : i < (n + t - 1) / t * t := by
  have h1 := Nat.div_add_mod (n + t - 1) t
  have h2 := Nat.mod_lt (n + t - 1) ht
  rw [Nat.mul_comm] at h1
  omega

/-- **The product by tiles is the launch of `cgemmK`**: the same tensor, in every model and on every backend. The
entry `e` of both is `alpha` times the fold `Cx.mulSum` of the terms `op(A[b, i, k]) * op(B[b, k, j])`, `k < K`,
with `b = e / (I J)`, `i = e / J % I`, `j = e % J`. For `N ≤ nb I J`. -/
theorem Cx.Tile.Internal.tiled_eq (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) :
    Cx.tiled conjA conjB nb I J K alpha A B N
      = (cgemmK conjA conjB).runArr ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) (Fin N) := by
  refine Tensor.Lemmas.ext fun e => ?_
  refine Eq.trans ?_ (ElemKernel.Lemmas.getElem_runArr (cgemmK conjA conjB) _ _ (Fin N) e).symm
  show _ = (cgemmK conjA conjB).evalAt ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A.view, (B.view, ()))
    e.val [N]
  rw [Cx.Internal.cgemmK_evalAt]
  have he : e.val < nb * (I * J) := Nat.lt_of_lt_of_le e.isLt hN
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero (fun h => by rw [h] at he; simp at he)
  have hI : 0 < I := Nat.pos_of_ne_zero (fun h => by rw [h] at hIJ; simp at hIJ)
  have hJ : 0 < J := Nat.pos_of_ne_zero (fun h => by rw [h] at hIJ; simp at hIJ)
  have hb : e.val / (I * J) < nb := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hi : e.val / J % I < I := Nat.mod_lt _ hI
  have hj : e.val % J < J := Nat.mod_lt _ hJ
  have hpos : (e.val / (I * J) * I + e.val / J % I) * J + e.val % J = e.val := by
    have h1 : e.val / (I * J) = e.val / J / I := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [h1, Nat.div_add_mod' (e.val / J) I, Nat.div_add_mod' e.val J]
  have hmem : ∀ c : Nat, c < 2 →
      (((2 * e.val + c : Nat) : Int),
        Cx.part c (Cx.mul alpha (Cx.Tile.entry conjA conjB A.view B.view I J K (e.val / (I * J)) (e.val / J % I)
          (e.val % J) K)))
      ∈ (cgemmTiled conjA conjB 16).outStores (R := R) ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
          (A.view, (B.view, ())) [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] 0 := by
    intro c hc
    have h := Cx.Tile.Internal.store_mem conjA conjB 16 I J K nb ((I + 16 - 1) / 16) ((J + 16 - 1) / 16) alpha
      A.view B.view (e.val / (I * J)) (e.val / J % I) (e.val % J) c hb hi hj
      (Cx.Tile.Internal.lt_tiles (by decide) hi) (Cx.Tile.Internal.lt_tiles (by decide) hj) hc
    rw [hpos] at h
    have ec : ((2 * e.val + c : Nat) : Int) = (2 : Int) * ((e.val : Nat) : Int) + (c : Int) := by push_cast; rfl
    rw [ec]
    exact h
  have hnew : Cx.tiled conjA conjB nb I J K alpha A B N
      = Cx.pairsOfFlat ((cgemmTiled16 conjA conjB).runNew ((I : Int), ((J : Int), ((K : Int), (alpha, ()))))
          (A, (B, ())) [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] (N * 2)
          (Cx.Tile.Lemmas.independent conjA conjB 16 I J K nb _ _ alpha _ _ (N * 2))) := by
    unfold Cx.tiled
    split
    · exact congrArg Cx.pairsOfFlat (Kernel.Lemmas.runNewCovered_eq_runNew _ _ _ _ _ _ _)
    · rfl
  rw [hnew, Cx.Lemmas.getElem_pairsOfFlat]
  have h0 := Kernel.Lemmas.getElem_runNew_of_store (cgemmTiled conjA conjB 16)
    ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] (N * 2)
    (Cx.Tile.Internal.independent conjA conjB 16 I J K nb _ _ alpha _ _ (N * 2)) (2 * e.val + 0) _
    (by have := e.isLt; omega) (hmem 0 (by decide))
  have h1 := Kernel.Lemmas.getElem_runNew_of_store (cgemmTiled conjA conjB 16)
    ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) [nb, (I + 16 - 1) / 16, (J + 16 - 1) / 16] (N * 2)
    (Cx.Tile.Internal.independent conjA conjB 16 I J K nb _ _ alpha _ _ (N * 2)) (2 * e.val + 1) _
    (by have := e.isLt; omega) (hmem 1 (by decide))
  refine (congrArg₂ Cx.mk h0 h1).trans ?_
  exact Cx.Lemmas.mk_re_im _

/-- **The register-blocked product is the launch of `cgemmK`**: the same tensor, in every model and on every
backend. The entry `e` of both is `alpha` times the fold `Cx.mulSum` of the terms `op(A[b, i, k]) * op(B[b, k, j])`, `k < K`,
with `b = e / (I J)`, `i = e / J % I`, `j = e % J`. For `N ≤ nb I J`. -/
theorem Cx.RegB.Internal.regB_eq (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) :
    Cx.regB conjA conjB nb I J K alpha A B N
      = (cgemmK conjA conjB).runArr ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) (Fin N) := by
  refine Tensor.Lemmas.ext fun e => ?_
  refine Eq.trans ?_ (ElemKernel.Lemmas.getElem_runArr (cgemmK conjA conjB) _ _ (Fin N) e).symm
  show _ = (cgemmK conjA conjB).evalAt ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A.view, (B.view, ()))
    e.val [N]
  rw [Cx.Internal.cgemmK_evalAt]
  have he : e.val < nb * (I * J) := Nat.lt_of_lt_of_le e.isLt hN
  have hIJ : 0 < I * J := Nat.pos_of_ne_zero (fun h => by rw [h] at he; simp at he)
  have hI : 0 < I := Nat.pos_of_ne_zero (fun h => by rw [h] at hIJ; simp at hIJ)
  have hJ : 0 < J := Nat.pos_of_ne_zero (fun h => by rw [h] at hIJ; simp at hIJ)
  have hb : e.val / (I * J) < nb := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hi : e.val / J % I < I := Nat.mod_lt _ hI
  have hj : e.val % J < J := Nat.mod_lt _ hJ
  have hpos : (e.val / (I * J) * I + e.val / J % I) * J + e.val % J = e.val := by
    have h1 : e.val / (I * J) = e.val / J / I := by rw [Nat.mul_comm, Nat.div_div_eq_div_mul]
    rw [h1, Nat.div_add_mod' (e.val / J) I, Nat.div_add_mod' e.val J]
  have hmem : ∀ c : Nat, c < 2 →
      (((2 * e.val + c : Nat) : Int),
        Cx.part c (Cx.mul alpha (Cx.Tile.entry conjA conjB A.view B.view I J K (e.val / (I * J)) (e.val / J % I)
          (e.val % J) K)))
      ∈ (cgemmRegB conjA conjB 16 16 4 4 8).outStores (R := R) (Cx.RegB.params I J K (Cx.blocks64 I) alpha)
          (A.view, (B.view, ())) [nb * Cx.blocks64 I, Cx.blocks64 J] 0 := by
    intro c hc
    have h := Cx.RegB.Lemmas.store_mem conjA conjB 16 16 4 4 8 (by decide) I J K (Cx.blocks64 I) nb
      (Cx.blocks64 J) alpha A.view B.view (e.val / (I * J)) (e.val / J % I) (e.val % J) c hb hi hj
      (Cx.Tile.Internal.lt_tiles (by decide) hi) (Cx.Tile.Internal.lt_tiles (by decide) hj) hc
    rw [hpos] at h
    have ec : ((2 * e.val + c : Nat) : Int) = (2 : Int) * ((e.val : Nat) : Int) + (c : Int) := by push_cast; rfl
    rw [ec]
    exact h
  have hnew : Cx.regB conjA conjB nb I J K alpha A B N
      = Cx.pairsOfFlat ((cgemmRegB64 conjA conjB).runNew (Cx.RegB.params I J K (Cx.blocks64 I) alpha)
          (A, (B, ())) [nb * Cx.blocks64 I, Cx.blocks64 J] (N * 2)
          (Cx.RegB.Lemmas.independent conjA conjB 16 16 4 4 8 (by decide) I J K _ alpha _ _ _ _ (N * 2))) := by
    unfold Cx.regB
    split
    · exact congrArg Cx.pairsOfFlat (Kernel.Lemmas.runNewCovered_eq_runNew _ _ _ _ _ _ _)
    · rfl
  rw [hnew, Cx.Lemmas.getElem_pairsOfFlat]
  have h0 := Kernel.Lemmas.getElem_runNew_of_store (cgemmRegB conjA conjB 16 16 4 4 8)
    (Cx.RegB.params I J K (Cx.blocks64 I) alpha) (A, (B, ())) [nb * Cx.blocks64 I, Cx.blocks64 J] (N * 2)
    (Cx.RegB.Lemmas.independent conjA conjB 16 16 4 4 8 (by decide) I J K _ alpha _ _ _ _ (N * 2)) (2 * e.val + 0) _
    (by have := e.isLt; omega) (hmem 0 (by decide))
  have h1 := Kernel.Lemmas.getElem_runNew_of_store (cgemmRegB conjA conjB 16 16 4 4 8)
    (Cx.RegB.params I J K (Cx.blocks64 I) alpha) (A, (B, ())) [nb * Cx.blocks64 I, Cx.blocks64 J] (N * 2)
    (Cx.RegB.Lemmas.independent conjA conjB 16 16 4 4 8 (by decide) I J K _ alpha _ _ _ _ (N * 2)) (2 * e.val + 1) _
    (by have := e.isLt; omega) (hmem 1 (by decide))
  refine (congrArg₂ Cx.mk h0 h1).trans ?_
  exact Cx.Lemmas.mk_re_im _

/-- **The product on a device is the launch of `cgemmK`**, whichever kernel `Cx.regBPick` takes. -/
theorem Cx.Internal.gemmDevice_eq (conjA conjB : Bool) (nb I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) {N : Nat} (hN : N ≤ nb * (I * J)) (tune : DeviceTune := {}) :
    Cx.gemmDevice conjA conjB nb I J K alpha A B N tune
      = (cgemmK conjA conjB).runArr ((I : Int), ((J : Int), ((K : Int), (alpha, ())))) (A, (B, ())) (Fin N) := by
  unfold Cx.gemmDevice
  split
  · exact Cx.RegB.Internal.regB_eq conjA conjB nb I J K alpha A B hN
  · exact Cx.Tile.Internal.tiled_eq conjA conjB nb I J K alpha A B hN

end Pairs

namespace Ops.Internal

open Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- **Inside the shape, an operand passed to the product is read as its gathered pairs**: a plain layout selects
the entry `e` at the position `e`. -/
theorem read_operandPairs {q : Rank} {shape : Shape q} {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (e : Nat) (he : e < shape.numel) :
    (operandPairs (R := R) xs xmap).view.read (e : Int)
      = (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) xs) xmap)).view.read (e : Int) := by
  unfold operandPairs
  split
  · rename_i h
    have hlt : e < n := by
      have := FinHTupleMap.Lemmas.eval_toScalar_lt xmap _ (IndexType.fromFin (I := FinHTuple shape) ⟨e, he⟩).isLt
      rw [Layout.Lemmas.pos_plain xmap h ⟨e, he⟩] at this
      exact this
    rw [Ops.Internal.read_ofTensorArr _ ⟨e, hlt⟩, Ops.Internal.read_ofTensorArr _ ⟨e, he⟩, Cx.Internal.getElem_gather,
      Cx.Internal.atLayout_eq_fin]
    congr 2
    exact (Layout.Lemmas.pos_plain xmap h ⟨e, he⟩).symm
  · rfl

/-- The fresh product by tiles is the fresh product of `cgemmK`, as buffers of `real[2]`, in every model. -/
theorem cgemmNewByTilesPairs_eq_cgemmNewPairs {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    cgemmNewByTilesPairs (R := R) conjA conjB alpha A amap B bmap tune = cgemmNewPairs conjA conjB alpha A amap B bmap := by
  unfold cgemmNewByTilesPairs
  rw [Cx.Internal.gemmDevice_eq conjA conjB bs.numel is.numel js.numel ks.numel _ _ _
    (N := (bs.prod (is.prod js)).numel) (Nat.le_refl _) tune]
  unfold cgemmNewPairs
  refine Tensor.Lemmas.ext fun e => ?_
  refine (ElemKernel.Lemmas.getElem_runArr (cgemmK conjA conjB) _ _ _ e).trans
    (Eq.trans ?_ (ElemKernel.Lemmas.getElem_runArr (cgemmK conjA conjB) _ _ _ e).symm)
  refine ((Cx.Internal.cgemmK_evalAt conjA conjB is.numel js.numel ks.numel (Cx.toPair alpha)
    (operandPairs (R := R) A amap).view (operandPairs (R := R) B bmap).view _ _).trans ?_).trans
    (Cx.Internal.cgemmK_evalAt conjA conjB is.numel js.numel ks.numel (Cx.toPair alpha)
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) A) amap)).view
      (AnyBuf.ofTensorArr (Cx.gather (Cx.toPairs (R := R) B) bmap)).view _ _).symm
  have he : e.val < bs.numel * (is.numel * js.numel) := e.isLt
  have hIJ : 0 < is.numel * js.numel := Nat.pos_of_ne_zero fun h => by rw [h] at he; simp at he
  have hb : e.val / (is.numel * js.numel) < bs.numel :=
    Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact he)
  have hi : e.val / js.numel % is.numel < is.numel := Nat.mod_lt _ (Nat.pos_of_mul_pos_right hIJ)
  have hj : e.val % js.numel < js.numel := Nat.mod_lt _ (Nat.pos_of_mul_pos_left hIJ)
  congr 1
  refine Cx.Internal.mulSum_congr _ fun k hk => ⟨?_, ?_⟩
  · congr 1
    have hp := Gemm.Lemmas.slot_lt hb (Gemm.Lemmas.slot_lt hi hk)
    rw [← Nat.add_assoc] at hp
    exact read_operandPairs A amap _ hp
  · congr 1
    have hp := Gemm.Lemmas.slot_lt hb (Gemm.Lemmas.slot_lt hk hj)
    rw [← Nat.add_assoc] at hp
    exact read_operandPairs B bmap _ hp

/-- **`cgemmNewByTiles` is `cgemmNew`**: the same tensor, in every model (floats included) and on every backend. -/
theorem cgemmNewByTiles_eq_cgemmNew {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (tune : DeviceTune := {}) :
    cgemmNewByTiles conjA conjB alpha A amap B bmap tune = cgemmNew conjA conjB alpha A amap B bmap :=
  congrArg Cx.ofPairs (cgemmNewByTilesPairs_eq_cgemmNewPairs (R := R) conjA conjB alpha A amap B bmap tune)

/-- **`cgemmByTiles` is `cgemm`**: the same tensor, in every model (floats included) and on every backend. -/
theorem cgemmByTiles_eq_cgemm {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) (tune : DeviceTune := {}) :
    cgemmByTiles conjA conjB alpha beta A amap B bmap C cmap hc tune
      = cgemm conjA conjB alpha beta A amap B bmap C cmap hc :=
  congrArg (fun P => cscatterOpt beta P C cmap hc)
    (cgemmNewByTilesPairs_eq_cgemmNewPairs (R := R) conjA conjB alpha A amap B bmap tune)

end Ops.Internal

end NumLean.KernelLang
