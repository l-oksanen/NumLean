module

public import NumLean.Kernel.Host.FrontLemmas
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.AxpyLemmas
public import NumLean.Kernel.Ops.GerLemmas
public import NumLean.Kernel.Ops.UpdateLemmas

/-!
# Operations with compiled launches: they are the operations of `Ops/`

`Host.Ops.Lemmas.axpy_eq`, `gather_eq`, `scalAll_eq`, `scal_eq`, `mul_eq`, `scatterR_eq`, `scatterAddR_eq`,
`scatterOpt_eq`, `gerGathered_eq`: an operation of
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

/-- The launch of `axpy` on a grid and a list of integers is `Ops.axpyRef`. -/
theorem Lemmas.axpyWith_eq (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) :
    axpyWith L a xs xmap ys ymap hymap g hg l hl = KernelLang.Ops.axpyRef a xs xmap ys ymap hymap := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.axpyN_independent _ a _ _ _ _ m (KernelLang.Ops.Lemmas.axpy_posY_inj xmap ymap hymap))
    (Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- The compiled `axpy` is `Ops.axpy`. -/
theorem Lemmas.axpy_eq (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) :
    axpy L a xs xmap ys ymap hymap = KernelLang.Ops.axpy a xs xmap ys ymap hymap := by
  rw [KernelLang.Ops.Internal.axpy_eq]
  unfold axpy
  split
  · split <;> exact Lemmas.axpyWith_eq L a xs _ ys _ _ _ _ _ _
  · exact Lemmas.axpyWith_eq L a xs _ ys _ _ _ rfl _ rfl

/-- The launch of `gather` on axes and a list of integers is `Layout.gather`. -/
theorem Lemmas.gatherWith_eq (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (hd : d = Layout.dims1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    gatherWith L xs xmap d hd l hl = Layout.gather xs xmap := by
  subst hd
  refine (Family.Lemmas.runE_eq _ _ _ _ _).trans ?_
  exact Lemmas.runE_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _

/-- The compiled `gather` is `Layout.gather`. -/
theorem Lemmas.gather_eq (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) :
    gather L xs xmap = Layout.gather xs xmap :=
  Lemmas.gatherWith_eq L xs xmap _ rfl _ (KernelLang.Ops.Lemmas.layoutList_ints1 xmap)

/-- The compiled `scalAll` is `Ops.scalAll`. -/
theorem Lemmas.scalAll_eq (L : LibCodes R) {m : Nat} (a : R) (y : R^[m]) : scalAll L a y = KernelLang.Ops.scalAll a y :=
  StoreKernel.Lemmas.runInPlaceHost_eq _ _ _ _ _ _ _ _

/-- The launch of `scal` on a grid and a list of integers is `Ops.scalRef`. -/
theorem Lemmas.scalWith_eq (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (g : Grid) (hg : g = Layout.grid1 xmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) :
    scalWith L a xs xmap hx g hg l hl = KernelLang.Ops.scalRef a xs xmap hx := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scatterOpN_independent .scal _ a _ _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (Update.Lemmas.scatterOpN_inPlace .scal _ a _ _ _ _ n)

/-- The compiled `scal` is `Ops.scal`: the launch of `scatterOp .scal`, the tensor of the launch of `scalN`. -/
theorem Lemmas.scal_eq (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : scal L a xs xmap hx = KernelLang.Ops.scal a xs xmap hx := by
  rw [KernelLang.Ops.Internal.scal_eq]
  unfold scal
  split
  · split <;> exact Lemmas.scalWith_eq L a xs _ _ _ _ _ _
  · exact Lemmas.scalWith_eq L a xs _ _ _ rfl _ rfl

/-- The launch of `mul` on a grid and a list of integers is `Ops.mulRef`. -/
theorem Lemmas.mulWith_eq (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) :
    mulWith L xs xmap ys ymap hy g hg l hl = KernelLang.Ops.mulRef xs xmap ys ymap hy := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
    (Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (KernelLang.Ops.Lemmas.axpy_posY_inj xmap ymap hy))
    (Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- The compiled `mul` is `Ops.mul`. -/
theorem Lemmas.mul_eq (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) :
    mul L xs xmap ys ymap hy = KernelLang.Ops.mul xs xmap ys ymap hy := by
  rw [KernelLang.Ops.Internal.mul_eq]
  unfold mul
  split
  · split <;> exact Lemmas.mulWith_eq L xs _ ys _ _ _ _ _ _
  · exact Lemmas.mulWith_eq L xs _ ys _ _ _ rfl _ rfl

/-- The launch of `scatterR` on a grid and a list of integers is `Ops.scatterR`. -/
theorem Lemmas.scatterWith_eq (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) :
    scatterWith L P C cmap hc g hg l hl = KernelLang.Ops.scatterR P C cmap hc := by
  subst hg
  refine (Family.Lemmas.runS_eq _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runS_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _
    (Update.Lemmas.scatterN_independent _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))

/-- The launch of `scatterAddR` on a grid and a list of integers is `Ops.scatterAddR`. -/
theorem Lemmas.scatterAddWith_eq (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) :
    scatterAddWith L beta P C cmap hc g hg l hl = KernelLang.Ops.scatterAddR beta P C cmap hc := by
  subst hg
  refine (Family.Lemmas.runInPlaceS_eq _ _ _ _ _ _ _ _).trans ?_
  exact Lemmas.runInPlace_congr _ (by rw [KernelLang.Lemmas.ofList_eq, hl]) _ _ _ _ _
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

/-- The launch of `gerGathered` on gathered vectors, a grid and a list of integers is the launch of `Ops.gerGathered`. -/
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
