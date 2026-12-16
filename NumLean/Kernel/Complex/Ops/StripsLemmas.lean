/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.StripLemmas
public import NumLean.Kernel.Complex.Ops.Strips

/-!
# The complex products by strips: they are the plain products

In the namespace `Ops.Lemmas`, for any strips, in every model and on every backend: `cgemvNewByStripsPairs_eq`,
`cgemvNewByStrips_eq`, `cgemvByStrips_eq`, `cgemmNewByStripsPairs_eq`, `cgemmNewByStrips_eq`, `cgemmByStrips_eq`: **the product by
strips is the plain product**, every entry the fold of `cgemmK`, `cgemvK` in its order (`Cx.Lemmas.stripped_eq`,
`Cx.Lemmas.vstripped_eq`). So the theorems of `Complex/Ops/ProductsLemmas.lean` hold for them.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The strips that are picked are not higher than the product. -/
theorem Cx.Lemmas.pickVStrip_le (l : List Cx.VStrip) (I : Nat) (S : Cx.VStrip) (h : Cx.pickVStrip l I = some S) :
    S.tm ≤ I := by
  have := List.find?_some h
  simpa using this

/-- The strips that are picked are not wider than the product. -/
theorem Cx.Lemmas.pickStrip_le (l : List Cx.Strip) (J : Nat) (S : Cx.Strip) (h : Cx.pickStrip l J = some S) :
    S.tn ≤ J := by
  have := List.find?_some h
  simpa using this

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The kernel objects that are launched do not change the product by strips. -/
theorem Cx.Lemmas.stripped_built (conjA conjB : Bool) (tn Rn I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) (S : Kernel) (hS : S = (cgemmStrip conjA conjB tn).toKernel) (U : Kernel)
    (hU : U = (cuntile tn).toKernel) :
    Cx.stripped conjA conjB tn Rn I J K alpha A B S hS U hU = Cx.stripped conjA conjB tn Rn I J K alpha A B := by
  subst hS hU
  rfl

/-- The kernel objects that are launched do not change the matrix-vector product by strips. -/
theorem Cx.Lemmas.vstripped_built (conjA : Bool) (tm I K : Nat) (alpha : SmallTensor R h(2)) (A x : AnyBuf R (.vec 2))
    (S : Kernel) (hS : S = (cgemvStrip conjA tm).toKernel) (U : Kernel) (hU : U = (cuntileV tm).toKernel) :
    Cx.vstripped conjA tm I K alpha A x S hS U hU = Cx.vstripped conjA tm I K alpha A x := by
  subst hS hU
  rfl

end

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

section Gemv

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The fresh matrix-vector product by strips of rows is `cgemvNewPairs`. -/
theorem Lemmas.cgemvNewByStripsPairs_eq (strips : List Cx.VStrip) {an xn : Nat} (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    cgemvNewByStripsPairs strips conjA alpha A amap x xmap = cgemvNewPairs conjA alpha A amap x xmap := by
  unfold cgemvNewByStripsPairs
  split
  · rename_i S hS
    rw [Cx.Lemmas.vstripped_built]
    exact Cx.Lemmas.vstripped_eq conjA S.tm rows.numel cols.numel S.tm_pos (Cx.Lemmas.pickVStrip_le _ _ S hS) _ _ _
  · rfl

/-- **The fresh matrix-vector product by strips of rows is `cgemvNew`.** -/
theorem Lemmas.cgemvNewByStrips_eq (strips : List Cx.VStrip) {an xn : Nat} (conjA : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    cgemvNewByStrips strips conjA alpha A amap x xmap = cgemvNew conjA alpha A amap x xmap := by
  unfold cgemvNewByStrips cgemvNew
  rw [Lemmas.cgemvNewByStripsPairs_eq]

/-- **The matrix-vector product by strips of rows is `cgemv`.** -/
theorem Lemmas.cgemvByStrips_eq (strips : List Cx.VStrip) {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn))
    (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    cgemvByStrips strips conjA alpha beta A amap x xmap y ymap hy = cgemv conjA alpha beta A amap x xmap y ymap hy := by
  unfold cgemvByStrips cgemv
  rw [Lemmas.cgemvNewByStripsPairs_eq]

end Gemv

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The fresh batched product by strips is `cgemmNewPairs`. -/
theorem Lemmas.cgemmNewByStripsPairs_eq (strips : List Cx.Strip) {an bn : Nat} (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNewByStripsPairs strips conjA conjB alpha A amap B bmap = cgemmNewPairs conjA conjB alpha A amap B bmap := by
  unfold cgemmNewByStripsPairs
  split
  · rename_i S hS
    rw [Cx.Lemmas.stripped_built]
    exact Cx.Lemmas.stripped_eq conjA conjB S.tn bs.numel is.numel js.numel ks.numel S.tn_pos
      (Cx.Lemmas.pickStrip_le _ _ S hS) _ _ _ Lemmas.numel_rows
  · rfl

/-- **The fresh batched product by strips is `cgemmNew`.** -/
theorem Lemmas.cgemmNewByStrips_eq (strips : List Cx.Strip) {an bn : Nat} (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNewByStrips strips conjA conjB alpha A amap B bmap = cgemmNew conjA conjB alpha A amap B bmap := by
  unfold cgemmNewByStrips cgemmNew
  rw [Lemmas.cgemmNewByStripsPairs_eq]

/-- **The batched product by strips is `cgemm`.** -/
theorem Lemmas.cgemmByStrips_eq (strips : List Cx.Strip) {an bn cn : Nat} (conjA conjB : Bool) (alpha : K)
    (beta : Option K) (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    cgemmByStrips strips conjA conjB alpha beta A amap B bmap C cmap hc
      = cgemm conjA conjB alpha beta A amap B bmap C cmap hc := by
  unfold cgemmByStrips cgemm
  rw [Lemmas.cgemmNewByStripsPairs_eq]

end Gemm

end Ops

end NumLean.KernelLang
