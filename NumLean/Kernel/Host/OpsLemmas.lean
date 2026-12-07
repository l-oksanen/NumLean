/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Compiled.KernelsLemmas
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.UpdateLemmas
public import NumLean.Kernel.Ops.GerLemmas

/-!
# Operations with compiled launches: they are the operations of `Ops/`

`Host.Ops.Lemmas.update_eq`, `axpy_eq`, `gather_eq`, `scalAll_eq`, `scal_eq`, `mul_eq`, `scatterOp_eq`,
`scatterSet_eq`, `scatterXpby_eq`, `scatterOpt_eq`, `gerGathered_eq`: **an operation of `Host/Ops.lean`, for any
codes `L`, is the operation of `Ops/` of the same name**, through any instance of `KernelOps R`
(`Host.Ops.update op F … = Ops.update op …`). So the theorems of `Ops/*Lemmas.lean` (the entries in every model,
the equality with NumLean's `TensorRingOps` over the reals) and the rounding bounds of `Ring/` hold for the
compiled operations. The forms `…With` have their own (`updateWith_eq`, `scalWith_eq`, …), and
`run_congr`, `runInPlace_congr`, `runElemKernel_congr` rewrite the parameters of a launch.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Ops

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R] {q : Rank} {shape : Shape q}

/-- An update in place of a store kernel on equal parameters. -/
theorem Lemmas.runInPlace_congr (k : StoreKernel) {p p' : Env R k.sig.params} (hp : p = p')
    (ins : Ins R k.sig.bufs) (n : Grid) (j : Var k.sig.bufs .real)
    (h : k.Independent p (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs : k.InPlace p (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) n (ins.get j).size)
    (hs' : k.InPlace p' (Ins.views k.sig.bufs ins) n (ins.get j).size j.idx) :
    k.runInPlace p ins n j h hs = k.runInPlace p' ins n j h' hs' := by
  subst hp
  rfl

/-- A launch of a kernel on equal parameters. -/
theorem Lemmas.run_congr (k : Kernel) {p p' : Env R k.sig.params} (hp : p = p') (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : R^[m]) (h : k.Independent p (Ins.views k.sig.bufs ins) gdims m)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) gdims m) :
    k.run p ins gdims init h = k.run p' ins gdims init h' := by
  subst hp
  rfl

/-- A launch of a per-element kernel of reals on equal parameters. -/
theorem Lemmas.runElemKernel_congr (k : ElemKernel .real) {p p' : Env R k.sig.params} (hp : p = p') (ins : Ins R k.sig.bufs)
    (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] :
    k.run p ins J = k.run p' ins J := by
  subst hp
  rfl

/-- The launch of `update` on a grid and a list of integers is `Ops.update`. -/
theorem Lemmas.updateWith_eq (op : Update.Op) (F : Family (fun r => (updN op r).toKernel) R) {n m : Nat} (c : R)
    (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap)
    {team : Nat} :
    updateWith op F c xs xmap ys ymap hymap g hg l hl team = KernelLang.Ops.update op c xs xmap ys ymap hymap := by
  subst hg
  refine (Family.Lemmas.runInPlaceStoreKernel_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)

/-- The compiled `update` is `Ops.update`. -/
theorem Lemmas.update_eq (op : Update.Op) (F : Family (fun r => (updN op r).toKernel) R) {n m : Nat} (c : R)
    (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    {team : Nat} : update op F c xs xmap ys ymap hymap team = KernelLang.Ops.update op c xs xmap ys ymap hymap := by
  unfold update
  split
  · split <;> exact Lemmas.updateWith_eq op F c xs _ ys _ _ _ _ _ _
  · exact Lemmas.updateWith_eq op F c xs _ ys _ _ _ rfl _ rfl

/-- The compiled `axpy` is `Ops.axpy`. -/
theorem Lemmas.axpy_eq (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpy L a xs xmap ys ymap hymap = KernelLang.Ops.axpy a xs xmap ys ymap hymap :=
  Lemmas.update_eq .axpy L.updAxpy a xs xmap ys ymap hymap

/-- The launch of `gather` on axes and a list of integers is `Layout.gather`. -/
theorem Lemmas.gatherWith_eq (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (hd : d = Layout.dims1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    gatherWith L xs xmap d hd l hl = Layout.gather xs xmap := by
  subst hd
  refine (Family.Lemmas.runElemKernel_eq _ _ _ _ _).trans ?_
  exact Lemmas.runElemKernel_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _

/-- The compiled `gather` is `Layout.gather`. -/
theorem Lemmas.gather_eq (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    gather L xs xmap = Layout.gather xs xmap :=
  Lemmas.gatherWith_eq L xs xmap _ rfl _ (Layout.Lemmas.ints1List_ints1 xmap)

/-- The compiled `scalAll` is `Ops.scalAll`. -/
theorem Lemmas.scalAll_eq (L : LibCodes R) {m : Nat} (a : R) (y : R^[m]) : scalAll L a y = KernelLang.Ops.scalAll a y :=
  StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

/-- The launch of `scal` on a grid and a list of integers is `Ops.scal`. -/
theorem Lemmas.scalWith_eq (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (g : Grid) (hg : g = Layout.grid1 xmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) :
    scalWith L a xs xmap hx g hg l hl = KernelLang.Ops.scal a xs xmap hx := by
  subst hg
  refine (Family.Lemmas.runInPlaceStoreKernel_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- The compiled `scal` is `Ops.scal`. -/
theorem Lemmas.scal_eq (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : scal L a xs xmap hx = KernelLang.Ops.scal a xs xmap hx := by
  unfold scal
  split
  · split <;> exact Lemmas.scalWith_eq L a xs _ _ _ _ _ _
  · exact Lemmas.scalWith_eq L a xs _ _ _ rfl _ rfl

/-- The compiled `mul` is `Ops.mul`. -/
theorem Lemmas.mul_eq (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mul L xs xmap ys ymap hy = KernelLang.Ops.mul xs xmap ys ymap hy :=
  Lemmas.update_eq .mul L.updMul 0 xs xmap ys ymap hy

/-- The launch of `scatterOp` on a grid and a list of integers is `Ops.scatterOp`. -/
theorem Lemmas.scatterOpWith_eq (op : Update.Op) (F : Family (fun r => (updN op r true).toKernel) R) {cn : Nat}
    (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 cmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) {team : Nat} :
    scatterOpWith op F c P C cmap hc g hg l hl team = KernelLang.Ops.scatterOp op c P C cmap hc := by
  subst hg
  refine (Family.Lemmas.runInPlaceStoreKernel_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)

/-- The compiled `scatterOp` is `Ops.scatterOp`. -/
theorem Lemmas.scatterOp_eq (op : Update.Op) (F : Family (fun r => (updN op r true).toKernel) R) {cn : Nat}
    (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn)) (hc : cmap.Injective) {team : Nat} :
    scatterOp op F c P C cmap hc team = KernelLang.Ops.scatterOp op c P C cmap hc :=
  Lemmas.scatterOpWith_eq op F c P C cmap hc _ rfl _ rfl

/-- The compiled `scatterSet` is `Ops.scatterSet`. -/
theorem Lemmas.scatterSet_eq (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterSet L P C cmap hc = KernelLang.Ops.scatterSet P C cmap hc :=
  Lemmas.scatterOp_eq .set L.updSetRow 0 P C cmap hc

/-- The compiled `scatterXpby` is `Ops.scatterXpby`. -/
theorem Lemmas.scatterXpby_eq (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterXpby L beta P C cmap hc = KernelLang.Ops.scatterXpby beta P C cmap hc :=
  Lemmas.scatterOp_eq .xpby L.updXpbyRow beta P C cmap hc

/-- The compiled `scatterOpt` is `Ops.scatterOpt`. -/
theorem Lemmas.scatterOpt_eq (L : LibCodes R) {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterOpt L beta P C cmap hc = KernelLang.Ops.scatterOpt beta P C cmap hc := by
  cases beta with
  | none => exact Lemmas.scatterSet_eq L P C cmap hc
  | some β => exact Lemmas.scatterXpby_eq L β P C cmap hc

section

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The launch of `gerGathered` on gathered vectors, a grid and a list of integers is the launch of `Ops.gerGathered`. -/
theorem Lemmas.gerWith_eq (L : LibCodes R) {an : Nat} (alpha : R) (gx : R^[rows.numel]) (gy : R^[cols.numel])
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (g : Grid)
    (hg : g = Layout.grid1 amap) (l : List Int) (hl : (fun j => l.getD j 0) = gerInts amap) :
    gerWith L alpha gx gy A amap ha g hg l hl =
      (gerN (Layout.grid1 amap).dims.length).runInPlace (alpha, Env.ints (gerInts amap) _)
        (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, (AnyBuf.ofTensor gy, ()))) (Layout.grid1 amap) .here
        (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (KernelLang.Ops.Lemmas.ger_posA_inj amap ha))
        (Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an) := by
  subst hg
  refine (Family.Lemmas.runInPlaceStoreKernel_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _ _ _

/-- The compiled `gerGathered` is `Ops.gerGathered`. -/
theorem Lemmas.gerGathered_eq (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn))
    (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (ha : amap.Injective) :
    gerGathered L alpha x xmap y ymap A amap ha = KernelLang.Ops.gerGathered alpha x xmap y ymap A amap ha := by
  unfold gerGathered gerG
  rw [Lemmas.gather_eq, Lemmas.gather_eq]
  exact Lemmas.gerWith_eq L alpha _ _ A amap ha _ rfl _ rfl

end

end NumLean.KernelLang.Host.Ops
