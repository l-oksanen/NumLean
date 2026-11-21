module

public import NumLean.Kernel.Host.FrontLemmas
public import NumLean.Kernel.Host.Ops

/-!
# Operations with compiled launches: they are the operations of `Ops/`

`Host.Ops.Lemmas.axpyR_eq`, `sumPartials_eq`, `sumPartialsR_eq`, `sumR_eq`, `dotPartials_eq`, `dotPartialsR_eq`,
`dotR_eq`, `gather_eq`, `scalAll_eq`, `gemmNewR_eq`, `gemmNewFast_eq`, `scatterOp_eq`, `scalR_eq`, `mulR_eq`,
`axpySelfR_eq`, `scatterR_eq`, `scatterAddR_eq`, `scatterOpt_eq`, `gemvRows_eq`, `gemvNewR_eq`, `gemvR_eq`,
`gerR_eq`, `sliceT_eq`, `placeT_eq`, `gemmPart_eq`, `gemmNewLoop_eq`, `gemmNew_eq`, `gemmR_eq`: an operation of
`Host/Ops.lean`, for any codes `L`, is the operation of `Ops/` it copies, through any instance of `KernelOps R`. So the theorems of
`Ops/*Lemmas.lean` (the entries in every model, the equality with NumLean's `TensorRingOps` over the reals) and
the rounding bounds of `Ring/` hold for the compiled operations.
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

/-- A launch of a store kernel on equal parameters. -/
theorem Lemmas.runS_congr (k : StoreKernel) {p p' : Env R k.sig.params} (hp : p = p') (ins : Ins R k.sig.bufs)
    (n : Grid) {m : Nat} (init : R^[m]) (h : k.Independent p (Ins.views k.sig.bufs ins) n m)
    (h' : k.Independent p' (Ins.views k.sig.bufs ins) n m) : k.run p ins n init h = k.run p' ins n init h' := by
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
theorem Lemmas.runE_congr (k : ElemKernel .real) {p p' : Env R k.sig.params} (hp : p = p') (ins : Ins R k.sig.bufs)
    (J : Type) {nJ : Nat} [IndexType J nJ] {q : Rank} {sh : Shape q} [TensorIndexType J nJ q sh] :
    k.run p ins J = k.run p' ins J := by
  subst hp
  rfl

/-- The launch of `axpyR` on a grid and a list of integers is `Ops.axpyR`. -/
theorem Lemmas.axpyWith_eq (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) :
    axpyWith L a xs xmap ys ymap hymap g hg l hl = KernelLang.Ops.axpyR a xs xmap ys ymap hymap := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ _
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (KernelLang.Ops.Lemmas.axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- The compiled `axpyR` is `Ops.axpyR`. -/
theorem Lemmas.axpyR_eq (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpyR L a xs xmap ys ymap hymap = KernelLang.Ops.axpyR a xs xmap ys ymap hymap := by
  unfold axpyR
  split
  · split <;> exact Lemmas.axpyWith_eq L a xs _ ys _ _ _ _ _ _
  · exact Lemmas.axpyWith_eq L a xs _ ys _ _ _ rfl _ rfl

/-- The compiled `sumPartials` is `sumPartials`. -/
theorem Lemmas.sumPartials_eq (L : LibCodes R) (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) :
    sumPartials L G x zero = KernelLang.sumPartials G x zero :=
  Code.Lemmas.run_eq_run _ _ _ _ _ _

/-- The launch of `sumPartialsR` on axes and a list of integers is `Ops.sumPartialsR`. -/
theorem Lemmas.sumPartialsWith_eq (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (zero : R^[G]) (d : List Nat) (hd : d = Layout.dims1 xmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    sumPartialsWith L G xs xmap zero d hd l hl = KernelLang.Ops.sumPartialsR G xs xmap zero := by
  subst hd
  refine (Family.Lemmas.run_eq_run _ _ _ _ _ _ _).trans ?_
  exact Lemmas.run_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ (Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- The compiled `sumPartialsR` is `Ops.sumPartialsR`. -/
theorem Lemmas.sumPartialsR_eq (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (zero : R^[G]) : sumPartialsR L G xs xmap zero = KernelLang.Ops.sumPartialsR G xs xmap zero :=
  Lemmas.sumPartialsWith_eq L G xs xmap zero _ rfl _ (Lemmas.layoutList_ints1 xmap)

/-- The compiled `sumR` is `Ops.sumR`. -/
theorem Lemmas.sumR_eq (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G])
    (zero1 : R^[1]) : sumR L G xs xmap zero zero1 = KernelLang.Ops.sumR G xs xmap zero zero1 := by
  unfold sumR KernelLang.Ops.sumR
  rw [Lemmas.sumPartials_eq, Lemmas.sumPartialsR_eq]

/-- The compiled `dotPartials` is `dotPartials`. -/
theorem Lemmas.dotPartials_eq (L : LibCodes R) (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) :
    dotPartials L G x y zero = KernelLang.dotPartials G x y zero :=
  Code.Lemmas.run_eq_run _ _ _ _ _ _

/-- The launch of `dotPartialsR` on axes and a list of integers is `Ops.dotPartialsR`. -/
theorem Lemmas.dotPartialsWith_eq (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (zero : R^[G]) (d : List Nat) (hd : d = dotDims xmap ymap)
    (l : List Int) (hl : (fun j => l.getD j 0) = dotInts xmap ymap) :
    dotPartialsWith L G xs xmap ys ymap zero d hd l hl = KernelLang.Ops.dotPartialsR G xs xmap ys ymap zero := by
  subst hd
  refine (Family.Lemmas.run_eq_run _ _ _ _ _ _ _).trans ?_
  exact Lemmas.run_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ (Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- The compiled `dotPartialsR` is `Ops.dotPartialsR`. -/
theorem Lemmas.dotPartialsR_eq (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n))
    (ys : R^[m]) (ymap : Layout shape h(m)) (zero : R^[G]) :
    dotPartialsR L G xs xmap ys ymap zero = KernelLang.Ops.dotPartialsR G xs xmap ys ymap zero :=
  Lemmas.dotPartialsWith_eq L G xs xmap ys ymap zero _ rfl _ rfl

/-- The compiled `dotR` is `Ops.dotR`. -/
theorem Lemmas.dotR_eq (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (zero1 : R^[1]) :
    dotR L G xs xmap ys ymap zero zero1 = KernelLang.Ops.dotR G xs xmap ys ymap zero zero1 := by
  unfold dotR KernelLang.Ops.dotR
  rw [Lemmas.sumPartials_eq, Lemmas.dotPartialsR_eq]

/-- The launch of `gather` on axes and a list of integers is `Layout.gather`. -/
theorem Lemmas.gatherWith_eq (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (hd : d = Layout.dims1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    gatherWith L xs xmap d hd l hl = Layout.gather xs xmap := by
  subst hd
  refine (Family.Lemmas.runE_eq _ _ _ _ _).trans ?_
  exact Lemmas.runE_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _

/-- The compiled `gather` is `Layout.gather`. -/
theorem Lemmas.gather_eq (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    gather L xs xmap = Layout.gather xs xmap :=
  Lemmas.gatherWith_eq L xs xmap _ rfl _ (Lemmas.layoutList_ints1 xmap)

/-- The compiled `scalAll` is `Ops.scalAll`. -/
theorem Lemmas.scalAll_eq (L : LibCodes R) {m : Nat} (a : R) (y : R^[m]) : scalAll L a y = KernelLang.Ops.scalAll a y :=
  StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- The compiled `gemmNewR` is `Ops.gemmNewR`. -/
theorem Lemmas.gemmNewR_eq (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) :
    gemmNewR L alpha A amap B bmap = KernelLang.Ops.gemmNewR alpha A amap B bmap := by
  unfold gemmNewR KernelLang.Ops.gemmNewR
  rw [Lemmas.gather_eq, Lemmas.gather_eq]
  exact ElemKernel.Lemmas.runHost_eq _ _ _ _ _

/-- The compiled `gemmNewFast` is `Ops.gemmNewFast`. -/
theorem Lemmas.gemmNewFast_eq (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmNewFast L alpha A amap B bmap zero = KernelLang.Ops.gemmNewFast alpha A amap B bmap zero := by
  unfold gemmNewFast KernelLang.Ops.gemmNewFast
  rw [Lemmas.scalAll_eq]
  simp only [Lemmas.gather_eq]
  exact congrArg _ (Code.Lemmas.run_eq_run _ _ _ _ _ _)

/-- The launch of `scatterOp` on a grid and a list of integers is `Ops.scatterOp`. -/
theorem Lemmas.scatterOpWith_eq (L : LibCodes R) {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) :
    scatterOpWith L op c P C cmap hc g hg l hl = KernelLang.Ops.scatterOp op c P C cmap hc := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scatterOpN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.scatterOpN_inPlace op _ c _ _ _ _ cn)

/-- The compiled `scatterOp` is `Ops.scatterOp`. -/
theorem Lemmas.scatterOp_eq (L : LibCodes R) {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterOp L op c P C cmap hc = KernelLang.Ops.scatterOp op c P C cmap hc := by
  unfold scatterOp
  split
  · split <;> exact Lemmas.scatterOpWith_eq L op c P C _ _ _ _ _ _
  · exact Lemmas.scatterOpWith_eq L op c P C _ _ _ rfl _ rfl

/-- The compiled `scalR` is `Ops.scalR`. -/
theorem Lemmas.scalR_eq (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : scalR L a xs xmap hx = KernelLang.Ops.scalR a xs xmap hx :=
  Lemmas.scatterOp_eq L _ _ _ _ _ _

/-- The launch of `mulR` on a grid and a list of integers is `Ops.mulR`. -/
theorem Lemmas.mulWith_eq (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) :
    mulWith L xs xmap ys ymap hy g hg l hl = KernelLang.Ops.mulR xs xmap ys ymap hy := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (KernelLang.Ops.Lemmas.axpy_posY_inj xmap ymap hy))
    (Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- The compiled `mulR` is `Ops.mulR`. -/
theorem Lemmas.mulR_eq (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mulR L xs xmap ys ymap hy = KernelLang.Ops.mulR xs xmap ys ymap hy := by
  unfold mulR
  split
  · split <;> exact Lemmas.mulWith_eq L xs _ ys _ _ _ _ _ _
  · exact Lemmas.mulWith_eq L xs _ ys _ _ _ rfl _ rfl

/-- The compiled `axpySelfR` is `Ops.axpySelfR`. -/
theorem Lemmas.axpySelfR_eq (L : LibCodes R) {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) :
    axpySelfR L a data srcMap dstMap hd = KernelLang.Ops.axpySelfR a data srcMap dstMap hd := by
  unfold axpySelfR KernelLang.Ops.axpySelfR
  rw [Lemmas.gather_eq, Lemmas.scatterOp_eq]

/-- The launch of `scatterR` on a grid and a list of integers is `Ops.scatterR`. -/
theorem Lemmas.scatterWith_eq (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) :
    scatterWith L P C cmap hc g hg l hl = KernelLang.Ops.scatterR P C cmap hc := by
  subst hg
  refine (Family.Lemmas.runS_eq _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runS_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _
    (Update.Lemmas.scatterN_independent _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))

/-- The launch of `scatterAddR` on a grid and a list of integers is `Ops.scatterAddR`. -/
theorem Lemmas.scatterAddWith_eq (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) :
    scatterAddWith L beta P C cmap hc g hg l hl = KernelLang.Ops.scatterAddR beta P C cmap hc := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scatterAddN_independent _ beta _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (Update.Lemmas.scatterAddN_inPlace _ beta _ _ _ _ cn)

/-- The compiled `scatterR` is `Ops.scatterR`. -/
theorem Lemmas.scatterR_eq (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterR L P C cmap hc = KernelLang.Ops.scatterR P C cmap hc :=
  Lemmas.scatterWith_eq L P C cmap hc _ rfl _ rfl

/-- The compiled `scatterAddR` is `Ops.scatterAddR`. -/
theorem Lemmas.scatterAddR_eq (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterAddR L beta P C cmap hc = KernelLang.Ops.scatterAddR beta P C cmap hc :=
  Lemmas.scatterAddWith_eq L beta P C cmap hc _ rfl _ rfl

/-- The compiled `scatterOpt` is `Ops.scatterOpt`. -/
theorem Lemmas.scatterOpt_eq (L : LibCodes R) {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) :
    scatterOpt L beta P C cmap hc = KernelLang.Ops.scatterOpt beta P C cmap hc := by
  cases beta with
  | none => exact Lemmas.scatterR_eq L P C cmap hc
  | some β => exact Lemmas.scatterAddR_eq L β P C cmap hc

section

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The launch of `gemvRows` on a gathered vector, axes and a list of integers is the launch of
`Ops.gemvRows`. -/
theorem Lemmas.gemvRowsWith_eq (L : LibCodes R) {an : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (gx : R^[cols.numel]) (zero : R^[rows.numel]) (d : List Nat) (hd : d = Layout.dims1 amap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints1 amap) :
    gemvRowsWith L A amap gx zero d hd l hl =
      (gemvLanesN8 (Layout.dims1 amap).length).run ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
        (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, ())) [rows.numel] zero
        (Reduce.Lemmas.gemvN_independent 8 _ _ _ _ _ rows.numel rows.numel) := by
  subst hd
  refine (Family.Lemmas.run_eq_run _ _ _ _ _ _ _).trans ?_
  exact Lemmas.run_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ _

/-- The compiled `gemvRows` is `Ops.gemvRows`. -/
theorem Lemmas.gemvRows_eq (L : LibCodes R) {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvRows L A amap x xmap zero = KernelLang.Ops.gemvRows A amap x xmap zero := by
  unfold gemvRows gemvRowsG gemvRowsAx
  rw [Lemmas.gather_eq]
  exact Lemmas.gemvRowsWith_eq L A amap _ zero _ rfl _ (Lemmas.layoutList_ints1 amap)

/-- The compiled `gemvNewR` is `Ops.gemvNewR`. -/
theorem Lemmas.gemvNewR_eq (L : LibCodes R) {an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    gemvNewR L alpha A amap x xmap zero = KernelLang.Ops.gemvNewR alpha A amap x xmap zero := by
  unfold gemvNewR KernelLang.Ops.gemvNewR
  rw [Lemmas.scalAll_eq, Lemmas.gemvRows_eq]

/-- The compiled `gemvR` is `Ops.gemvR`. -/
theorem Lemmas.gemvR_eq (L : LibCodes R) {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) :
    gemvR L alpha beta A amap x xmap y ymap hy zero = KernelLang.Ops.gemvR alpha beta A amap x xmap y ymap hy zero := by
  unfold gemvR KernelLang.Ops.gemvR
  rw [Lemmas.scatterOpt_eq, Lemmas.gemvNewR_eq]

/-- The launch of `gerR` on gathered vectors, a grid and a list of integers is the launch of `Ops.gerR`. -/
theorem Lemmas.gerWith_eq (L : LibCodes R) {an : Nat} (alpha : R) (gx : R^[rows.numel]) (gy : R^[cols.numel])
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (g : Grid)
    (hg : g = Layout.grid1 amap) (l : List Int) (hl : (fun j => l.getD j 0) = gerInts amap) :
    gerWith L alpha gx gy A amap ha g hg l hl =
      (gerK (Layout.grid1 amap).dims.length).runInPlace (alpha, Env.ints (gerInts amap) _)
        (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, (AnyBuf.ofTensor gy, ()))) (Layout.grid1 amap) .here
        (Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (KernelLang.Ops.Lemmas.ger_posA_inj amap ha))
        (Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an) := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [Lemmas.intsL_eq, hl]) _ _ _ _ _ _ _

/-- The compiled `gerR` is `Ops.gerR`. -/
theorem Lemmas.gerR_eq (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn))
    (y : R^[yn]) (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (ha : amap.Injective) :
    gerR L alpha x xmap y ymap A amap ha = KernelLang.Ops.gerR alpha x xmap y ymap A amap ha := by
  unfold gerR gerG
  rw [Lemmas.gather_eq, Lemmas.gather_eq]
  exact Lemmas.gerWith_eq L alpha _ _ A amap ha _ rfl _ rfl

end

/-- The compiled `sliceT` is `sliceT`. -/
theorem Lemmas.sliceT_eq (L : LibCodes R) {n : Nat} (off len : Nat) (x : R^[n]) :
    sliceT L off len x = KernelLang.sliceT off len x :=
  ElemKernel.Lemmas.runHost_eq _ _ _ _ _

/-- The compiled `placeT` is `placeT`. -/
theorem Lemmas.placeT_eq (L : LibCodes R) {k m : Nat} (off : Nat) (x : R^[k]) (y : R^[m]) :
    placeT L off x y = KernelLang.placeT off x y :=
  StoreKernel.Lemmas.runHost_eq _ _ _ _ _ _ _

/-- The compiled `gemmPart` is `Ops.gemmPart`. -/
theorem Lemmas.gemmPart_eq (L : LibCodes R) {na nb : Nat} (I J K : Nat) (GA : R^[na]) (GB : R^[nb]) (b : Nat)
    (zeroB : R^[I * J]) : gemmPart L I J K GA GB b zeroB = KernelLang.Ops.gemmPart I J K GA GB b zeroB := by
  unfold gemmPart
  rw [Lemmas.sliceT_eq, Lemmas.sliceT_eq]
  exact Code.Lemmas.run_eq_run _ _ _ _ _ _

/-- The compiled `gemmNewLoop` is `Ops.gemmNewLoop`. -/
theorem Lemmas.gemmNewLoop_eq (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmNewLoop L alpha A amap B bmap zero = KernelLang.Ops.gemmNewLoop alpha A amap B bmap zero := by
  unfold gemmNewLoop KernelLang.Ops.gemmNewLoop
  simp only [Lemmas.scalAll_eq, Lemmas.gather_eq, Lemmas.sliceT_eq, Lemmas.placeT_eq, Lemmas.gemmPart_eq]

/-- The compiled `gemmNew` is `Ops.gemmNew`. -/
theorem Lemmas.gemmNew_eq (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmNew L alpha A amap B bmap zero = KernelLang.Ops.gemmNew alpha A amap B bmap zero := by
  unfold gemmNew KernelLang.Ops.gemmNew
  rw [Lemmas.gemmNewFast_eq, Lemmas.gemmNewLoop_eq, Lemmas.gemmNewR_eq]

/-- The compiled `gemmR` is `Ops.gemmR`. -/
theorem Lemmas.gemmR_eq (L : LibCodes R) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : R^[(bs.prod (is.prod js)).numel]) :
    gemmR L alpha beta A amap B bmap C cmap hc zero = KernelLang.Ops.gemmR alpha beta A amap B bmap C cmap hc zero := by
  unfold gemmR KernelLang.Ops.gemmR
  rw [Lemmas.scatterOpt_eq, Lemmas.gemmNew_eq]

end NumLean.KernelLang.Host.Ops
