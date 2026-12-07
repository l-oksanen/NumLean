/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.StripLemmas
public import NumLean.Kernel.Complex.Ops.ProductsLemmas
public import NumLean.Kernel.Host.Complex.Ops
public import NumLean.Kernel.Host.Ops.GemmLemmas
public import NumLean.Kernel.Host.OpsLemmas

/-!
# Complex operations with compiled launches: they are the operations of `Complex/`

In the namespace `Host.Ops.Lemmas`: `cupdFlat_eq`, `cupd_eq`, `cupdRow_eq`, `cscatterOpt_eq`, `caxpy_eq`,
`cmul_eq`, `cscal_eq`, `caxpySelf_eq`, `cger_eq`, `cgemvNewPK_eq`, `cgemvNewPairs_eq` (by strips of rows or row by row), `cgemvNew_eq`, `cgemv_eq`,
`cgemmNewPK_eq`, `cgemmNewPairs_eq` (by strips or entry by entry), `cgemmNew_eq`, `cgemm_eq`, `cdot_eq`, `csum_eq`; in the namespace `Host.Cx.Lemmas`:
`gather_eq`, `rowMajor_eq` (a plain operand that covers its storage is its own gathered tensor), `outer_eq`. **An operation of `Host/Complex/Ops.lean`, for any codes `L`, is the operation of
`Complex/Ops.lean` or `Complex/Ops/Products.lean` it copies**, through any instance of `KernelOps R`. So the
theorems of `Complex/OpsLemmas.lean` and `Complex/Ops/ProductsLemmas.lean` (the entries in every model, the
`Vector` specifications of `LawfulTensorRingOps`) hold for the compiled operations.

The complex gather rests on `Host.Family.Lemmas.runArrElemKernel_eq` (`Host/Compiled/KernelsLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

section Pairs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q}

/-- A launch of a per-element kernel of small arrays on equal parameters. -/
theorem Ops.Lemmas.runArr_congr {r : Rank} {s : Shape r} (k : ElemKernel (.arr s)) {p p' : Env R k.sig.params}
    (hp : p = p') (ins : Ins R k.sig.bufs) (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q}
    [TensorIndexType J nJ q sh] : k.runArr p ins J = k.runArr p' ins J := by
  subst hp
  rfl

/-- An update in place of a kernel on equal parameters. -/
theorem Ops.Lemmas.runInPlaceK_congr (k : Kernel) {p p' : Env R k.sig.params} (hp : p = p')
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent p (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace p (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs' : k.InPlace p' (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    k.runInPlace p ins gdims j h hs = k.runInPlace p' ins gdims j h' hs' := by
  subst hp
  rfl

/-- The launch of the complex gather on axes and a list of integers is `Cx.gather`. -/
theorem Cx.Lemmas.gatherWith_eq (L : CxCodes R) {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) (d : List Nat) (hd : d = Layout.dims1 xmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    Cx.gatherWith L P xmap d hd l hl = KernelLang.Cx.gather P xmap := by
  subst hd
  refine (Family.Lemmas.runArrElemKernel_eq _ _ _ _ _).trans ?_
  exact Ops.Lemmas.runArr_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _

/-- The compiled `Cx.gather` is `Cx.gather`. -/
theorem Cx.Lemmas.gather_eq (L : CxCodes R) {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Cx.gather L P xmap = KernelLang.Cx.gather P xmap :=
  Cx.Lemmas.gatherWith_eq L P xmap _ rfl _ (Layout.Lemmas.ints1List_ints1 xmap)

/-- **The row-major buffer of an operand is its gathered tensor**: a plain layout that covers its storage selects
the entry `e` at the position `e`, so the operand is the tensor that the gather computes. -/
theorem Cx.Lemmas.rowMajor_eq (L : CxCodes R) {n : Nat} (P : Tensor (SmallTensor R h(2)) (Fin n))
    (xmap : Layout shape h(n)) : Cx.rowMajor L P xmap = KernelLang.Cx.gather P xmap := by
  unfold Cx.rowMajor
  split
  · rename_i h
    obtain ⟨hp, hn⟩ := h
    subst hn
    refine Tensor.Lemmas.ext fun e => ?_
    rw [KernelLang.Cx.Lemmas.getElem_gather, KernelLang.Cx.Lemmas.atLayout_eq_fin]
    have hpos := Layout.Lemmas.pos_plain xmap hp e
    show P[e] = _
    congr 1
    exact Fin.ext hpos.symm
  · exact Cx.Lemmas.gather_eq L P xmap

/-- The compiled `Cx.outer` is `Cx.outer`. -/
theorem Cx.Lemmas.outer_eq (L : CxCodes R) {I J : Nat} (alpha : SmallTensor R h(2))
    (u : Tensor (SmallTensor R h(2)) (Fin I)) (v : Tensor (SmallTensor R h(2)) (Fin J)) (N : Nat) :
    Cx.outer L alpha u v N = KernelLang.Cx.outer alpha u v N :=
  ElemKernel.Lemmas.runArrHost_eq _ _ _ _ _

/-- The compiled `Cx.stripsH` is `Cx.strips`. -/
theorem Cx.Lemmas.stripsH_eq (S : CxStrip R) (conjA conjB : Bool) (Rn I J K : Nat) (A B : AnyBuf R (.vec 2)) :
    Cx.stripsH S conjA conjB Rn I J K A B = KernelLang.Cx.strips conjA conjB S.tn Rn I J K A B :=
  Code.Lemmas.run_eq_run _ _ _ _ _ _

/-- The compiled `Cx.strippedH` is `Cx.stripped`. -/
theorem Cx.Lemmas.strippedH_eq (S : CxStrip R) (conjA conjB : Bool) (Rn I J K : Nat) (alpha : SmallTensor R h(2))
    (A B : AnyBuf R (.vec 2)) :
    Cx.strippedH S conjA conjB Rn I J K alpha A B = KernelLang.Cx.stripped conjA conjB S.tn Rn I J K alpha A B := by
  unfold Cx.strippedH KernelLang.Cx.stripped
  rw [Cx.Lemmas.stripsH_eq]
  exact ElemKernel.Lemmas.runArrHost_eq _ _ _ _ _

/-- The compiled `Cx.vstripsH` is `Cx.vstrips`. -/
theorem Cx.Lemmas.vstripsH_eq (S : CxVStrip R) (conjA : Bool) (I K : Nat) (A x : AnyBuf R (.vec 2)) :
    Cx.vstripsH S conjA I K A x = KernelLang.Cx.vstrips conjA S.tm I K A x :=
  Code.Lemmas.run_eq_run _ _ _ _ _ _

/-- The compiled `Cx.vstrippedH` is `Cx.vstripped`. -/
theorem Cx.Lemmas.vstrippedH_eq (S : CxVStrip R) (conjA : Bool) (I K : Nat) (alpha : SmallTensor R h(2))
    (A x : AnyBuf R (.vec 2)) :
    Cx.vstrippedH S conjA I K alpha A x = KernelLang.Cx.vstripped conjA S.tm I K alpha A x := by
  unfold Cx.vstrippedH KernelLang.Cx.vstripped
  rw [Cx.Lemmas.vstripsH_eq]
  exact ElemKernel.Lemmas.runArrHost_eq _ _ _ _ _

omit [ROps R] [KernelOps R] in
/-- The strips of rows that are picked are not higher than the product. -/
theorem Lemmas.pickVStrip_le (l : List (CxVStrip R)) (I : Nat) (S : CxVStrip R) (h : pickVStrip l I = some S) :
    S.tm ≤ I := by
  have := List.find?_some h
  simpa using this

omit [ROps R] [KernelOps R] in
/-- The strips that are picked are not wider than the product. -/
theorem Lemmas.pickStrip_le (l : List (CxStrip R)) (J : Nat) (S : CxStrip R) (h : pickStrip l J = some S) :
    S.tn ≤ J := by
  have := List.find?_some h
  simpa using this

namespace Ops

/-- The update in place of the member `r` of the compiled family of `cupdN op` is the update in place of
`cupdN op r`, on equal integer parameters. -/
theorem Lemmas.cupdRun_eq (L : CxCodes R) (op : Cx.Op) (r : Nat) (a : SmallTensor R h(2))
    {p p' : Env R (List.replicate (2 * r + 2) Ty.int)} (hp : p = p') {m k : Nat} (ys : Tensor R (Fin (m * 2)))
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (n : Grid)
    (h : (cupdN op r).Independent (R := R) (a, p)
      (Ins.views _ (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ()))) n (m * 2))
    (hs : (cupdN op r).InPlace (R := R) (a, p)
      (Ins.views _ (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ()))) n (m * 2) 0)
    (h' : (cupdN op r).Independent (R := R) (a, p')
      (Ins.views _ (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ()))) n (m * 2))
    (hs' : (cupdN op r).InPlace (R := R) (a, p')
      (Ins.views _ (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ()))) n (m * 2) 0) {team : Nat} :
    (L.cupdN op).runInPlaceStoreKernel r (a, p) (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) n .here h hs team
      = (cupdN op r).runInPlace (a, p') (AnyBuf.ofTensor ys, (AnyBuf.ofTensorArr P, ())) n .here h' hs'
          (K := cupdN.built op r) := by
  subst hp
  exact Family.Lemmas.runInPlaceStoreKernel_eq (L.cupdN op) r _ _ n .here h hs

/-- The launch of `cupdFlat` on a grid and a list of integers is `Ops.cupdFlat`. -/
theorem Lemmas.cupdWith_eq (L : CxCodes R) (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2))
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2)))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap) :
    cupdWith L op a P xmap ys ymap hymap g hg l hl = KernelLang.Ops.cupdFlat op a P xmap ys ymap hymap := by
  subst hg
  exact Lemmas.cupdRun_eq L op (Layout.grid2 xmap ymap).dims.length a (by rw [KernelLang.Lemmas.ofList_eq, hl]) ys P
    (Layout.grid2 xmap ymap) _ _ _ _

/-- The compiled `cupdFlat` is `Ops.cupdFlat`. -/
theorem Lemmas.cupdFlat_eq (L : CxCodes R) (op : Cx.Op) {n m k : Nat} (a : SmallTensor R h(2))
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor R (Fin (m * 2)))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    cupdFlat L op a P xmap ys ymap hymap = KernelLang.Ops.cupdFlat op a P xmap ys ymap hymap := by
  unfold cupdFlat
  split
  · split <;> exact Lemmas.cupdWith_eq L op a P _ ys _ _ _ _ _ _
  · exact Lemmas.cupdWith_eq L op a P _ ys _ _ _ rfl _ rfl

end Ops

end Pairs

namespace Ops

variable {R K Rs Ks : Type} [ROps R] [RCOps R K] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [ArrayType Rs R] [ArrayType Ks K] [HasDefaultFlatRepr R Rs] [HasDefaultFlatRepr K Ks] [PairStorage R K Rs Ks]
  [KernelOps R]

section Update

variable {q : Rank} {shape : Shape q}

/-- The compiled `cupd` is `Ops.cupd`. -/
theorem Lemmas.cupd_eq (L : CxCodes R) (op : Cx.Op) {n m k : Nat} (a : K)
    (P : Tensor (SmallTensor R h(2)) (Fin k)) (xmap : Layout shape h(n)) (ys : Tensor K (Fin m))
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    cupd L op a P xmap ys ymap hymap = KernelLang.Ops.cupd op a P xmap ys ymap hymap := by
  unfold cupd KernelLang.Ops.cupd
  rw [Lemmas.cupdFlat_eq]

/-- The compiled `caxpy` is `Ops.caxpy`. -/
theorem Lemmas.caxpy_eq (L : CxCodes R) {n m : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    caxpy L a xs xmap ys ymap hymap = KernelLang.Ops.caxpy a xs xmap ys ymap hymap :=
  Lemmas.cupd_eq L _ _ _ _ _ _ _

/-- The compiled `cmul` is `Ops.cmul`. -/
theorem Lemmas.cmul_eq (L : CxCodes R) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    cmul L xs xmap ys ymap hymap = KernelLang.Ops.cmul xs xmap ys ymap hymap :=
  Lemmas.cupd_eq L _ _ _ _ _ _ _

/-- The compiled `cscal` is `Ops.cscal`. -/
theorem Lemmas.cscal_eq (L : CxCodes R) {n : Nat} (a : K) (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (hxmap : xmap.Injective) : cscal L a xs xmap hxmap = KernelLang.Ops.cscal a xs xmap hxmap :=
  Lemmas.cupd_eq L _ _ _ _ _ _ _

/-- The compiled `cupdRow` is `Ops.cupdRow`. -/
theorem Lemmas.cupdRow_eq (L : CxCodes R) (op : Cx.Op) {m : Nat} (a : K)
    (P : Tensor (SmallTensor R h(2)) (Fin shape.numel)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : cupdRow L op a P ys ymap hymap = KernelLang.Ops.cupdRow op a P ys ymap hymap :=
  Lemmas.cupd_eq L _ _ _ _ _ _ _

/-- The compiled `cscatterOpt` is `Ops.cscatterOpt`. -/
theorem Lemmas.cscatterOpt_eq (L : CxCodes R) {m : Nat} (beta : Option K)
    (P : Tensor (SmallTensor R h(2)) (Fin shape.numel)) (ys : Tensor K (Fin m)) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) :
    cscatterOpt L beta P ys ymap hymap = KernelLang.Ops.cscatterOpt beta P ys ymap hymap := by
  cases beta <;> exact Lemmas.cupdRow_eq L _ _ _ _ _ _

/-- The compiled `caxpySelf` is `Ops.caxpySelf`. -/
theorem Lemmas.caxpySelf_eq (L : CxCodes R) {n : Nat} (a : K) (data : Tensor K (Fin n))
    (srcMap dstMap : Layout shape h(n)) (hd : dstMap.Injective) :
    caxpySelf L a data srcMap dstMap hd = KernelLang.Ops.caxpySelf a data srcMap dstMap hd := by
  unfold caxpySelf KernelLang.Ops.caxpySelf
  rw [Cx.Lemmas.rowMajor_eq, Lemmas.cupdRow_eq]

/-- The compiled `cdot` is `Ops.cdot`. -/
theorem Lemmas.cdot_eq (L : CxCodes R) {n m : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n))
    (ys : Tensor K (Fin m)) (ymap : Layout shape h(m)) :
    cdot L xs xmap ys ymap = KernelLang.Ops.cdot xs xmap ys ymap := by
  unfold cdot KernelLang.Ops.cdot
  rw [Cx.Lemmas.rowMajor_eq, Cx.Lemmas.rowMajor_eq]
  exact congrArg (fun t : Tensor (SmallTensor R h(2)) (Fin 1) => (Cx.ofPair t[(0 : Fin 1)] : K))
    (ElemKernel.Lemmas.runArrHost_eq cdotK L.cdotK _ _ (Fin 1))

/-- The compiled `csum` is `Ops.csum`. -/
theorem Lemmas.csum_eq (L : CxCodes R) {n : Nat} (xs : Tensor K (Fin n)) (xmap : Layout shape h(n)) :
    csum L xs xmap = KernelLang.Ops.csum xs xmap := by
  unfold csum KernelLang.Ops.csum
  rw [Cx.Lemmas.rowMajor_eq]
  exact congrArg (fun t : Tensor (SmallTensor R h(2)) (Fin 1) => (Cx.ofPair t[(0 : Fin 1)] : K))
    (ElemKernel.Lemmas.runArrHost_eq csumK L.csumK _ _ (Fin 1))

end Update

section Ger

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The compiled `cger` is `Ops.cger`. -/
theorem Lemmas.cger_eq (L : CxCodes R) {an xn yn : Nat} (alpha : K) (x : Tensor K (Fin xn))
    (xmap : Layout rows h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout cols h(yn)) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    cger L alpha x xmap y ymap A amap ha = KernelLang.Ops.cger alpha x xmap y ymap A amap ha := by
  unfold cger KernelLang.Ops.cger
  rw [Cx.Lemmas.rowMajor_eq, Cx.Lemmas.rowMajor_eq, Cx.Lemmas.outer_eq, Lemmas.cupdRow_eq]

/-- The compiled `cgemvNewPK` is `Ops.cgemvNewPairs`. -/
theorem Lemmas.cgemvNewPK_eq (L : CxCodes R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    cgemvNewPK L conjA alpha A amap x xmap = KernelLang.Ops.cgemvNewPairs conjA alpha A amap x xmap := by
  unfold cgemvNewPK KernelLang.Ops.cgemvNewPairs
  rw [Cx.Lemmas.rowMajor_eq, Cx.Lemmas.rowMajor_eq]
  exact ElemKernel.Lemmas.runArrHost_eq _ _ _ _ _

/-- **The compiled `cgemvNewPairs` is `Ops.cgemvNewPairs`**, by strips of rows or row by row: the strips compute the fold
of `cgemvK` for every entry (`Cx.Lemmas.vstripped_eq`). -/
theorem Lemmas.cgemvNewPairs_eq (L : CxCodes R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    cgemvNewPairs L conjA alpha A amap x xmap = KernelLang.Ops.cgemvNewPairs conjA alpha A amap x xmap := by
  unfold cgemvNewPairs
  split
  · rename_i S hS
    rw [Cx.Lemmas.vstrippedH_eq, Cx.Lemmas.rowMajor_eq, Cx.Lemmas.rowMajor_eq]
    exact KernelLang.Cx.Lemmas.vstripped_eq conjA S.tm rows.numel cols.numel S.tm_pos
      (Host.Lemmas.pickVStrip_le _ _ S hS) _ _ _
  · exact Lemmas.cgemvNewPK_eq L conjA alpha A amap x xmap

/-- The compiled `cgemvNew` is `Ops.cgemvNew`. -/
theorem Lemmas.cgemvNew_eq (L : CxCodes R) {an xn : Nat} (conjA : Bool) (alpha : K) (A : Tensor K (Fin an))
    (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn)) (xmap : Layout cols h(xn)) :
    cgemvNew L conjA alpha A amap x xmap = KernelLang.Ops.cgemvNew conjA alpha A amap x xmap := by
  unfold cgemvNew KernelLang.Ops.cgemvNew
  rw [Lemmas.cgemvNewPairs_eq]

/-- The compiled `cgemv` is `Ops.cgemv`. -/
theorem Lemmas.cgemv_eq (L : CxCodes R) {an xn yn : Nat} (conjA : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod rows cols) h(an)) (x : Tensor K (Fin xn))
    (xmap : Layout cols h(xn)) (y : Tensor K (Fin yn)) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    cgemv L conjA alpha beta A amap x xmap y ymap hy
      = KernelLang.Ops.cgemv conjA alpha beta A amap x xmap y ymap hy := by
  unfold cgemv KernelLang.Ops.cgemv
  rw [Lemmas.cgemvNewPairs_eq, Lemmas.cscatterOpt_eq]

end Ger

section Gemm

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The compiled `cgemmNewPK` is `Ops.cgemmNewPairs`. -/
theorem Lemmas.cgemmNewPK_eq (L : CxCodes R) {an bn : Nat} (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNewPK L conjA conjB alpha A amap B bmap = KernelLang.Ops.cgemmNewPairs conjA conjB alpha A amap B bmap := by
  unfold cgemmNewPK KernelLang.Ops.cgemmNewPairs
  rw [Cx.Lemmas.rowMajor_eq, Cx.Lemmas.rowMajor_eq]
  exact ElemKernel.Lemmas.runArrHost_eq _ _ _ _ _

/-- **The compiled `cgemmNewPairs` is `Ops.cgemmNewPairs`**, by strips or entry by entry: the strips compute the fold of
`cgemmK` for every entry (`Cx.Lemmas.stripped_eq`). -/
theorem Lemmas.cgemmNewPairs_eq (L : CxCodes R) {an bn : Nat} (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNewPairs L conjA conjB alpha A amap B bmap = KernelLang.Ops.cgemmNewPairs conjA conjB alpha A amap B bmap := by
  unfold cgemmNewPairs
  split
  · rename_i S hS
    rw [Cx.Lemmas.strippedH_eq, Cx.Lemmas.rowMajor_eq, Cx.Lemmas.rowMajor_eq]
    exact KernelLang.Cx.Lemmas.stripped_eq conjA conjB S.tn bs.numel is.numel js.numel ks.numel S.tn_pos
      (Host.Lemmas.pickStrip_le _ _ S hS) _ _ _ Lemmas.numel_rows
  · exact Lemmas.cgemmNewPK_eq L conjA conjB alpha A amap B bmap

/-- The compiled `cgemmNew` is `Ops.cgemmNew`. -/
theorem Lemmas.cgemmNew_eq (L : CxCodes R) {an bn : Nat} (conjA conjB : Bool) (alpha : K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    cgemmNew L conjA conjB alpha A amap B bmap = KernelLang.Ops.cgemmNew conjA conjB alpha A amap B bmap := by
  unfold cgemmNew KernelLang.Ops.cgemmNew
  rw [Lemmas.cgemmNewPairs_eq]

/-- The compiled `cgemm` is `Ops.cgemm`. -/
theorem Lemmas.cgemm_eq (L : CxCodes R) {an bn cn : Nat} (conjA conjB : Bool) (alpha : K) (beta : Option K)
    (A : Tensor K (Fin an)) (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : Tensor K (Fin bn))
    (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (C : Tensor K (Fin cn))
    (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective) :
    cgemm L conjA conjB alpha beta A amap B bmap C cmap hc
      = KernelLang.Ops.cgemm conjA conjB alpha beta A amap B bmap C cmap hc := by
  unfold cgemm KernelLang.Ops.cgemm
  rw [Lemmas.cgemmNewPairs_eq, Lemmas.cscatterOpt_eq]

end Gemm

end Ops

end NumLean.KernelLang.Host
