/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Codes
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.Ger

/-!
# The updates, scatters and gathers of `Ops/` with compiled launches

`Host.LibCodes R` is the compiled code of the kernels of the library at the scalar `R` that the instance path of
the host launches through a layout (`Host.codes32`, `Host.codes64` in `Host/Lib.lean` are the two values).

An operation of `Ops/` is written with the launches of `KernelOps`. **Its compiled form is its text with every
launch replaced by the compiled launch** of `Host/Compiled/Kernels.lean`, and takes the codes `L : Host.LibCodes R`. The
forms here are the ones that `Host.tensorRingOps` (`Host/Ring.lean`) reaches, directly or as the fallback of a
launch on the operands (`Host/Ops/Direct.lean`), of the matrix-vector product (`Host/Ops/Gemv.lean`) and of the
products by tiles (`Host/Ops/Gemm.lean`):

| `Ops/` | compiled form |
|---|---|
| `Ops.update` | `Host.Ops.update op F`, for the compiled family `F` of `updN op` |
| `Ops.axpy`, `Ops.mul` | `Host.Ops.axpy L`, `mul L` (`update` with `L.updAxpy`, `L.updMul`) |
| `Layout.gather`, `Ops.scalAll` | `Host.Ops.gather L`, `scalAll L` |
| `Ops.scal` | `Host.Ops.scal L` (`scalN`, one buffer) |
| `Ops.scatterOp` | `Host.Ops.scatterOp op F` |
| `Ops.scatterSet`, `Ops.scatterXpby`, `Ops.scatterOpt` | `Host.Ops.scatterSet L`, `scatterXpby L`, `scatterOpt L` (`scatterOp` with `L.updSetRow`, `L.updXpbyRow`) |
| `Ops.gerGathered` | `Host.Ops.gerGathered L` |

**The numbers of a launch are computed once**, with the helpers of `Run/Layout.lean`: a launch through a layout
takes its grid and its integer parameters from one normalisation of the axes (the forms `…With`: `updateWith`,
`scalWith`, `scatterOpWith`, `gatherWith`, `gerWith`, with the grid `Grid.ofAxes` and the parameters built from
a list, `Env.ofList`, `Layout.ints1List`), and `update`, `scal` over a shape of one axis take them from the
layouts without normalising (`Layout.leafStride`, `Layout.Lemmas.one_grid2`, …). On the specification side the
same is done by the run-time bodies `Ops.Internal.updateImpl`, `Ops.Internal.scalImpl`
(`Ops/Internal/UpdateImpl.lean`).

Each is equal to the operation it copies, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.axpy_eq`, … in `Host/OpsLemmas.lean`), so every theorem about the operation holds for it.

The other compiled operations: `Host/Ops/AxpySelf.lean`, `Host/Ops/Copy.lean`, `Host/Ops/Reduce.lean`,
`Host/Ops/Gemv.lean`, `Host/Ops/Ger.lean`, `Host/Ops/Gemm.lean`, `Host/Ops/Map.lean`, `Host/Ops/MapMax.lean`,
`Host/ScatterAdd.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-! ### The numbers of a launch, computed once

An operation of `Ops/` names the grid of its launch and its integer parameters by functions of the layouts
(`Layout.grid2 xmap ymap`, `Layout.ints2 xmap ymap : Nat → Int`), each of which normalises the axes of the layouts
(`Axes.normOf`); read that way, a launch over `r` axes normalises them `4 r + 6` times. The compiled forms
normalise **once**: the form `…With` of a launch takes the grid `g` and the list `l` of its integers with the
proofs that they are those of the operation, and the operation computes both from one normalisation. -/

/-- The launch of `update` (the compiled family `F` of `updN op`) on the grid `g` and the integers `l` of the two
layouts. -/
@[specialize] def updateWith (op : Update.Op) (F : Family (fun r => (updN op r).toKernel) R) {n m : Nat} (c : R)
    (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (g : Grid) (hg : g = Layout.grid2 xmap ymap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints2 xmap ymap)
    (team : Nat := 1) : R^[m] :=
  F.runInPlaceStoreKernel g.dims.length (c, Env.ofList l _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_independent op _ c _ _ _ _ m (Layout.Lemmas.posN_ints2_y_inj xmap ymap hymap))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_inPlace op _ c _ _ _ _ m)
    team

/-- `Ops.update` with the compiled launch of the family `F` of `updN op`: **`ys[ymap t] := op.eval c ys[ymap t]
xs[xmap t]` through two layouts of any shape**, in place. The axes are normalised once, and not at all for a shape
of one axis. -/
@[specialize] def update (op : Update.Op) (F : Family (fun r => (updN op r).toKernel) R) {n m : Nat} (c : R)
    (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m)) (hymap : ymap.Injective)
    (team : Nat := 1) : R^[m] :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if he : e = 1 then
      updateWith op F c xs xmap ys ymap hymap (Layout.grid2 xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (Layout.axes2 xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (Layout.axes2 xmap ymap) 1)) rfl team
    else
      updateWith op F c xs xmap ys ymap hymap ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, Layout.leafStride xmap, Layout.offZ ymap, Layout.leafStride ymap]
        (Layout.Lemmas.one_ints2 xmap ymap he) team
  | _, shape, xmap, ymap, hymap =>
    let ax := Layout.axes2 xmap ymap
    updateWith op F c xs xmap ys ymap hymap (Grid.ofAxes shape.numel ax (Layout.grid2 xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl team

/-- `Ops.axpy` with the compiled launch: **`y := a x + y` through two layouts of any shape**, in place. -/
@[specialize] def axpy (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  update .axpy L.updAxpy a xs xmap ys ymap hymap (L.team shape.numel)

/-- The launch of `gather` on the axes `d` and the integers `l` of the layout. -/
@[specialize] def gatherWith (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (_hd : d = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    R^[shape.numel] :=
  L.gatherN.runElemKernel d.length (Env.ofList l _) (AnyBuf.ofTensor xs, ()) (Fin shape.numel) (L.team shape.numel)

/-- `Layout.gather` with the compiled launch: **the entries a layout selects, as a fresh row-major tensor**. -/
@[specialize] def gather (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[shape.numel] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  gatherWith L xs xmap d rfl (Layout.ints1List d (Layout.offZ xmap) (Axes.strides ax 0)) (Layout.Lemmas.ints1List_ints1 xmap)

/-- `Ops.scalAll` with the compiled launch: `y := a * y`, every entry, in place. -/
@[specialize] def scalAll (L : LibCodes R) {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlaceHost L.scalS (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)
    (L.team m)

/-! ### The updates through one layout, and the scatters -/

/-- The launch of `scal` (`scalN`) on the grid `g` and the integers `l` of the layout. -/
@[specialize] def scalWith (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (g : Grid) (hg : g = Layout.grid1 xmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) : R^[n] :=
  L.scalN.runInPlaceStoreKernel g.dims.length (a, Env.ofList l _) (AnyBuf.ofTensor xs, ()) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_inPlace _ a _ _ _ n)
    (L.team shape.numel)

/-- `Ops.scal` with the compiled launch: **`xs[xmap t] := a * xs[xmap t]`**, in place. The axes are normalised
once, and not at all for a shape of one axis. -/
@[specialize] def scal (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf e, xmap, hx =>
    if he : e = 1 then
      scalWith L a xs xmap hx (Layout.grid1 xmap) rfl
        (Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0) rfl
    else
      scalWith L a xs xmap hx ⟨e, [e], rfl⟩ (Layout.Lemmas.one_grid1 xmap he)
        [Layout.offZ xmap, Layout.leafStride xmap] (Layout.Lemmas.one_ints0 xmap he)
  | _, shape, xmap, hx =>
    let ax := Layout.axes1 xmap
    scalWith L a xs xmap hx (Grid.ofAxes shape.numel ax (Layout.grid1 xmap).n_eq) rfl
      (Layout.offZ xmap :: Axes.strides ax 0) rfl

/-- `Ops.mul` with the compiled launch: **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**. -/
@[specialize] def mul (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) : R^[m] :=
  update .mul L.updMul 0 xs xmap ys ymap hy (L.team shape.numel)

/-- The launch of `scatterOp` on the grid `g` and the integers `l` of the layout. -/
@[specialize] def scatterOpWith (op : Update.Op) (F : Family (fun r => (updN op r true).toKernel) R) {cn : Nat}
    (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 cmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) (team : Nat := 1) :
    R^[cn] :=
  F.runInPlaceStoreKernel g.dims.length (c, Env.ofList l _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.updN_inPlace op _ c _ _ _ _ cn)
    team

/-- `Ops.scatterOp` with the compiled launch of the family `F` of `updN op r true`: the row-major operand `P` into
the layout `cmap`, the axes normalised once. -/
@[specialize] def scatterOp (op : Update.Op) (F : Family (fun r => (updN op r true).toKernel) R) {cn : Nat}
    (c : R) (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn)) (hc : cmap.Injective) (team : Nat := 1) :
    R^[cn] :=
  let ax := Layout.axes1 cmap
  scatterOpWith op F c P C cmap hc (Grid.ofAxes shape.numel ax (Layout.grid1 cmap).n_eq) rfl
    (Layout.offZ cmap :: Axes.strides ax 0) rfl team

/-- `Ops.scatterSet` with the compiled launch: `C[cmap t] := P[t]`. -/
@[specialize] def scatterSet (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  scatterOp .set L.updSetRow 0 P C cmap hc (L.team shape.numel)

/-- `Ops.scatterXpby` with the compiled launch: `C[cmap t] := β * C[cmap t] + P[t]`, fused, in place. -/
@[specialize] def scatterXpby (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  scatterOp .xpby L.updXpbyRow beta P C cmap hc (L.team shape.numel)

/-- `Ops.scatterOpt` with the compiled launches: **a row-major tensor into a destination layout**, overwriting
(`none`) or added to `β` times the destination (`some β`). -/
@[specialize] def scatterOpt (L : LibCodes R) {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none => scatterSet L P C cmap hc
  | some β => scatterXpby L β P C cmap hc

/-! ### The matrix-vector product and the rank-one update -/

section

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The launch of `gerGathered` on the gathered vectors, the grid `g` and the integers `l` of the layout. -/
@[specialize] def gerWith (L : LibCodes R) {an : Nat} (alpha : R) (gx : R^[rows.numel]) (gy : R^[cols.numel]) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (g : Grid) (hg : g = Layout.grid1 amap)
    (l : List Int) (hl : (fun j => l.getD j 0) = gerInts amap) : R^[an] :=
  L.gerN.runInPlaceStoreKernel g.dims.length (alpha, Env.ofList l _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, (AnyBuf.ofTensor gy, ()))) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (Ops.Lemmas.ger_posA_inj amap ha))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an)
    (L.team (rows.prod cols).numel)

/-- The launch of `gerGathered` on the gathered vectors `gx`, `gy`. -/
@[specialize] def gerG (L : LibCodes R) {an : Nat} (alpha : R) (gx : R^[rows.numel]) (gy : R^[cols.numel]) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  let ax := Layout.axes1 amap
  gerWith L alpha gx gy A amap ha (Grid.ofAxes (rows.prod cols).numel ax (Layout.grid1 amap).n_eq) rfl
    ((cols.numel : Int) :: Layout.offZ amap :: Axes.strides ax 0) rfl

/-- `Ops.gerGathered` with the compiled launches: **`A := alpha x yᵀ + A` through layouts of any rank**, in place. -/
@[specialize] def gerGathered (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    R^[an] :=
  gerG L alpha (gather L x xmap) (gather L y ymap) A amap ha

end

end Ops

end NumLean.KernelLang.Host
