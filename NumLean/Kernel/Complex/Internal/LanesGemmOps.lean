module

public import NumLean.Kernel.Complex.Internal.Dense
public import NumLean.Kernel.Complex.Internal.LanesGemm
public import NumLean.Kernel.Complex.Ops.LanesGemm
public import NumLean.Kernel.Complex.ReprLemmas
public import NumLean.Kernel.Run.ElemKernelLemmas
public import NumLean.Kernel.Run.TensorLemmas

/-!
# The batched complex matrix product by tiles: it is the launch of `cgemmK`

The proofs of the theorems of `Complex/Ops/LanesGemmLemmas.lean`.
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
  unfold Cx.tiled
  rw [Cx.Lemmas.getElem_pairsOfFlat]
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

end Pairs

namespace Ops.Internal

open Ops.Lemmas

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The fresh product by tiles is the fresh product of `cgemmK`, as buffers of `real[2]`, in every model. -/
theorem cgemmNewLP_eq_cgemmNewP {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNewLP (R := R) conjA conjB alpha A amap B bmap = cgemmNewP conjA conjB alpha A amap B bmap :=
  Cx.Tile.Internal.tiled_eq conjA conjB bs.numel is.numel js.numel ks.numel _ _ _ (Nat.le_refl _)

/-- **`cgemmNewL` is `cgemmNewR`**: the same tensor, in every model (floats included) and on every backend. -/
theorem cgemmNewL_eq_cgemmNewR {an bn : Nat} (conjA conjB : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNewL conjA conjB alpha A amap B bmap = cgemmNewR conjA conjB alpha A amap B bmap :=
  congrArg Cx.ofPairs (cgemmNewLP_eq_cgemmNewP (R := R) conjA conjB alpha A amap B bmap)

/-- **`cgemmL` is `cgemmR`**: the same tensor, in every model (floats included) and on every backend. -/
theorem cgemmL_eq_cgemmR {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    cgemmL conjA conjB alpha beta A amap B bmap C cmap hc = cgemmR conjA conjB alpha beta A amap B bmap C cmap hc :=
  congrArg (fun P => cscatterOpt beta P C cmap hc) (cgemmNewLP_eq_cgemmNewP (R := R) conjA conjB alpha A amap B bmap)

end Ops.Internal

end NumLean.KernelLang
