module

public import NumLean.Kernel.Host.Front
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.GerRows
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Ops.Update

/-!
# Operations of `Ops/` with compiled launches

`Host.LibCodes R` is the compiled code of the kernels of the library at the scalar `R` that the instance path of
the host launches through a layout (`Host.codes32`, `Host.codes64` in `Host/Lib.lean` are the two values).

An operation of `Ops/` is written with the launches of `KernelOps`. **Its compiled form is its text with every
launch replaced by the compiled launch** of `Host/Front.lean`, and takes the codes `L : Host.LibCodes R`. The
forms here are the ones that `Host.tensorRingOps` (`Host/Ring.lean`) reaches, directly or as the fallback of a
launch on the operands (`Host/Direct.lean`), of the matrix-vector product (`Host/GemvMat.lean`) and of the
products by tiles (`Host/GemmFast.lean`):

| `Ops/` | compiled form |
|---|---|
| `Ops.axpyR` | `Host.Ops.axpyR L` |
| `Layout.gather`, `Ops.scalAll` | `Host.Ops.gather L`, `scalAll L` |
| `Ops.scalR` (`Ops.scatterOp .scal`), `Ops.mulR` | `Host.Ops.scalR L`, `mulR L` |
| `Ops.scatterR`, `Ops.scatterAddR`, `Ops.scatterOpt` | `Host.Ops.scatterR L`, `scatterAddR L`, `scatterOpt L` |
| `Ops.gerR` | `Host.Ops.gerR L` |

(The lane reductions, the register-blocked and sliced matrix products and the gathered `axpySelf` were compiled
here too; they were measured slower than the forms on the instance path and retired.)

**The numbers of a launch are computed once.** A launch through a layout takes its grid and its integer
parameters from one normalisation of the axes (the forms `…With`: `axpyWith`, `scalWith`, `mulWith`,
`scatterWith`, `scatterAddWith`, `gatherWith`, `gerWith`, with the parameters built from a list, `Env.intsL`), and
`axpyR`, `scalR`, `mulR` over a shape of one axis take them from the layouts without normalising
(`Ops.leafStride`).

Each is equal to the operation it copies, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.axpyR_eq`, … in `Host/OpsLemmas.lean`), so every theorem about the operation holds for it.

Proof obligations kept here, for the launches `…With` and the shapes of one axis: `Host.Ops.Lemmas.intsL_eq`,
`layoutList_ints1`, `axes2_leaf`, `axes1_leaf`, `grid2_leaf`, `ints2_leaf`, `grid1_leaf`, `ints0_leaf`.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

/-- **The compiled code of the kernels of the library** at the scalar `R`: every kernel that an operation of
`Ops/` launches. -/
structure LibCodes (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- `y := a x + y` through two layouts of `r` axes (`Ops.axpyR`). -/
  axpyN : Family (fun r => (axpyN r).toKernel) R
  /-- `y := a y` through a layout of `r` axes (`Ops.scalR`, the update `scatterOpK .scal`). -/
  scalK : Family (fun r => (scatterOpK .scal r).toKernel) R
  /-- The entry-wise product through two layouts of `r` axes (`Ops.mulR`). -/
  mulK : Family (fun r => (mulK r).toKernel) R
  /-- The scatter through a layout of `r` axes (`Ops.scatterR`). -/
  scatterK : Family (fun r => (scatterK r).toKernel) R
  /-- The fused scatter-add through a layout of `r` axes (`Ops.scatterAddR`). -/
  scatterAddK : Family (fun r => (scatterAddK r).toKernel) R
  /-- The rank-one update through a layout of `r` axes (`Ops.gerR`). -/
  gerK : Family (fun r => (gerK r).toKernel) R
  /-- `y := a * y` (`Ops.scalAll`). -/
  scalS : Code scalS.toKernel R
  /-- The entries a layout of `r` axes selects (`Layout.gather`). -/
  gatherK : Family (fun r => (gatherK r).toKernel) R
  /-- The batched matrix product, entry by entry (`Host.gemmNewTile` with a batch). -/
  gemmBatch : Code gemmBatch.toKernel R

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] {q : Rank} {shape : Shape q}

/-! ### The numbers of a launch, computed once

An operation of `Ops/` names the grid of its launch and its integer parameters by functions of the layouts
(`axpyGrid xmap ymap`, `axpyInts xmap ymap : Nat → Int`), each of which normalises the axes of the layouts
(`Axes.normOf`); read that way, a launch over `r` axes normalises them `4 r + 6` times. The compiled forms
normalise **once**: the form `…With` of a launch takes the grid `g` and the list `l` of its integers with the
proofs that they are those of the operation, and the operation computes both from one normalisation. -/

/-- The values of `N` integer parameters from a list (`0` beyond its end): `Env.ints` of the entries of the
list (`Lemmas.intsL_eq`), in one pass. -/
@[specialize] def _root_.NumLean.KernelLang.Env.intsL : List Int → (N : Nat) → Env R (List.replicate N Ty.int)
  | _, 0 => ()
  | l, N + 1 => (l.headD 0, Env.intsL l.tail N)

omit [ROps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The parameters from a list are the parameters from its entries. (Proof obligation of the launches `…With`:
the theorems about the kernels are stated with `Env.ints`.) -/
theorem Lemmas.intsL_eq : ∀ (N : Nat) (l : List Int), (Env.intsL l N : Env R _) = Env.ints (fun j => l.getD j 0) N
  | 0, _ => rfl
  | N + 1, l => by
    show (l.headD 0, Env.intsL l.tail N) = (l.getD 0 0, Env.ints (fun j => l.getD (j + 1) 0) N)
    rw [Lemmas.intsL_eq N l.tail]
    cases l <;> simp

/-- The launch of `axpyR` on the grid `g` and the integers `l` of the two layouts. -/
@[specialize] def axpyWith (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) : R^[m] :=
  L.axpyN.runInPlaceS g.dims.length (a, Env.intsL l _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.axpyN_independent _ a _ _ _ _ m (Ops.Lemmas.axpy_posY_inj xmap ymap hymap))
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- The grid of a launch over the normalised axes `ax` of a shape: `axpyGrid`, `Layout.grid1`. -/
@[specialize] def gridOf (numel : Nat) (ax : List (Nat × List Int)) (h : numel = axesSize (ax.map (·.1))) : Grid :=
  ⟨numel, ax.map (·.1), h⟩

/-! ### One axis: nothing to normalise

A shape of one axis of an extent other than `1` is its own normalised axis, with the strides of the layouts
(`Lemmas.axes2_leaf`, `Lemmas.axes1_leaf`): the operations on vectors take the grid and the integers from the
layouts, without the lists of `Axes.normOf`. -/

/-- The normalised axes of two layouts of one axis of an extent other than `1`. (Proof obligation of the
operations on vectors.) -/
theorem Lemmas.axes2_leaf {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    axpyAxes xmap ymap = [(e, [leafStride xmap, leafStride ymap])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := xmap
  obtain ⟨⟨oy, sy⟩, hy⟩ := ymap
  cases sx with | leaf sx =>
  cases sy with | leaf sy =>
  simp [axpyAxes, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, leafStride]

/-- The normalised axes of a layout of one axis of an extent other than `1`. (Proof obligation of the operations
on vectors.) -/
theorem Lemmas.axes1_leaf {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    Layout.axes1 l = [(e, [leafStride l])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := l
  cases sx with | leaf sx =>
  simp [Layout.axes1, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, leafStride]

/-- The grid of two layouts of one axis. (Proof obligation of the operations on vectors.) -/
theorem Lemmas.grid2_leaf {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = axpyGrid xmap ymap := by
  simp [axpyGrid, Lemmas.axes2_leaf xmap ymap he, HTuple.numel]

/-- The integers of two layouts of one axis. (Proof obligation of the operations on vectors.) -/
theorem Lemmas.ints2_leaf {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (fun j => [Layout.offZ xmap, leafStride xmap, Layout.offZ ymap, leafStride ymap].getD j 0) = axpyInts xmap ymap := by
  unfold axpyInts
  rw [Lemmas.axes2_leaf xmap ymap he]
  rfl

/-- The grid of a layout of one axis. (Proof obligation of the operations on vectors.) -/
theorem Lemmas.grid1_leaf {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = Layout.grid1 l := by
  simp [Layout.grid1, Layout.dims1, Lemmas.axes1_leaf l he, HTuple.numel]

/-- The integers of a layout of one axis, for a kernel that stores at the position of its work item. (Proof
obligation of the operations on vectors.) -/
theorem Lemmas.ints0_leaf {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (fun j => [Layout.offZ l, leafStride l].getD j 0) = Layout.ints0 l := by
  unfold Layout.ints0
  rw [Lemmas.axes1_leaf l he]
  rfl

/-- `Ops.axpyR` with the compiled launch: **`y := a x + y` through two layouts of any shape**, in place. The axes
are normalised once, and not at all for a shape of one axis. -/
@[specialize] def axpyR (L : LibCodes R) {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if he : e = 1 then
      axpyWith L a xs xmap ys ymap hymap (axpyGrid xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)) rfl
    else
      axpyWith L a xs xmap ys ymap hymap ⟨e, [e], rfl⟩ (Lemmas.grid2_leaf xmap ymap he)
        [Layout.offZ xmap, leafStride xmap, Layout.offZ ymap, leafStride ymap] (Lemmas.ints2_leaf xmap ymap he)
  | _, shape, xmap, ymap, hymap =>
    let ax := axpyAxes xmap ymap
    axpyWith L a xs xmap ys ymap hymap (gridOf shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- The integers of one layout on the axes `d` (`Axes.layoutInts`, `Layout.ints1`), as a list: the row-major
strides of the axes, their extents, the offset and the strides of the layout. -/
@[specialize] def layoutList (d : List Nat) (off : Int) (strs : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ off :: strs)

/-- The list of the integers of a layout on its normalised axes has the entries `Layout.ints1`. (Proof obligation
of the launches that read a layout by row-major positions.) -/
theorem Lemmas.layoutList_ints1 {n : Nat} (l : Layout shape h(n)) :
    (fun j => (layoutList ((Layout.axes1 l).map (·.1)) (Layout.offZ l) (Axes.strides (Layout.axes1 l) 0)).getD j 0)
      = Layout.ints1 l := rfl

/-- The launch of `gather` on the axes `d` and the integers `l` of the layout. -/
@[specialize] def gatherWith (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (d : List Nat)
    (_hd : d = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) :
    R^[shape.numel] :=
  L.gatherK.runE d.length (Env.intsL l _) (AnyBuf.ofTensor xs, ()) (Fin shape.numel)

/-- `Layout.gather` with the compiled launch: **the entries a layout selects, as a fresh row-major tensor**. -/
@[specialize] def gather (L : LibCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) : R^[shape.numel] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  gatherWith L xs xmap d rfl (layoutList d (Layout.offZ xmap) (Axes.strides ax 0)) (Lemmas.layoutList_ints1 xmap)

/-- `Ops.scalAll` with the compiled launch: `y := a * y`, every entry, in place. -/
@[specialize] def scalAll (L : LibCodes R) {m : Nat} (a : R) (y : R^[m]) : R^[m] :=
  scalS.runInPlaceHost L.scalS (a, (0, (1, ()))) (AnyBuf.ofTensor y, ()) m .here
    (Update.Lemmas.scalS_independent a 0 1 (by decide) _ m m) (Update.Lemmas.scalS_inPlace a 0 1 _ m m)

/-! ### The updates through one layout, and the scatters -/

/-- The launch of `scalR` (`Ops.scatterOp .scal`) on the grid `g` and the integers `l` of the layout. -/
@[specialize] def scalWith (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) (g : Grid) (hg : g = Layout.grid1 xmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) : R^[n] :=
  L.scalK.runInPlaceS g.dims.length (a, Env.intsL l _)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor (Tensor.replicate 0 : R^[1]), ())) g .here
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterOpN_independent .scal _ a _ _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterOpN_inPlace .scal _ a _ _ _ _ n)

/-- `Ops.scalR` with the compiled launch: **`xs[xmap t] := a * xs[xmap t]`**, in place. The axes are normalised
once, and not at all for a shape of one axis. -/
@[specialize] def scalR (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n))
    (hx : xmap.Injective) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf e, xmap, hx =>
    if he : e = 1 then
      scalWith L a xs xmap hx (Layout.grid1 xmap) rfl
        (Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0) rfl
    else
      scalWith L a xs xmap hx ⟨e, [e], rfl⟩ (Lemmas.grid1_leaf xmap he)
        [Layout.offZ xmap, leafStride xmap] (Lemmas.ints0_leaf xmap he)
  | _, shape, xmap, hx =>
    let ax := Layout.axes1 xmap
    scalWith L a xs xmap hx (gridOf shape.numel ax (Layout.grid1 xmap).n_eq) rfl
      (Layout.offZ xmap :: Axes.strides ax 0) rfl

/-- The launch of `mulR` on the grid `g` and the integers `l` of the two layouts. -/
@[specialize] def mulWith (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) : R^[m] :=
  L.mulK.runInPlaceS g.dims.length ((0 : R), Env.intsL l _) (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (Ops.Lemmas.axpy_posY_inj xmap ymap hy))
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- `Ops.mulR` with the compiled launch: **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**. -/
@[specialize] def mulR (L : LibCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hy : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hy with
  | _, .leaf e, xmap, ymap, hy =>
    if he : e = 1 then
      mulWith L xs xmap ys ymap hy (axpyGrid xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)) rfl
    else
      mulWith L xs xmap ys ymap hy ⟨e, [e], rfl⟩ (Lemmas.grid2_leaf xmap ymap he)
        [Layout.offZ xmap, leafStride xmap, Layout.offZ ymap, leafStride ymap] (Lemmas.ints2_leaf xmap ymap he)
  | _, shape, xmap, ymap, hy =>
    let ax := axpyAxes xmap ymap
    mulWith L xs xmap ys ymap hy (gridOf shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- The launch of `scatterR` on the grid `g` and the integers `l` of the layout. -/
@[specialize] def scatterWith (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) : R^[cn] :=
  L.scatterK.runS g.dims.length (Env.intsL l _) (AnyBuf.ofTensor P, ()) g C
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterN_independent _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))

/-- The launch of `scatterAddR` on the grid `g` and the integers `l` of the layout. -/
@[specialize] def scatterAddWith (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) : R^[cn] :=
  L.scatterAddK.runInPlaceS g.dims.length (beta, Env.intsL l _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) g .here
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterAddN_independent _ beta _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterAddN_inPlace _ beta _ _ _ _ cn)

/-- `Ops.scatterR` with the compiled launch: `C[cmap t] := P[t]`. -/
@[specialize] def scatterR (L : LibCodes R) {cn : Nat} (P : R^[shape.numel]) (C : R^[cn]) (cmap : Layout shape h(cn))
    (hc : cmap.Injective) : R^[cn] :=
  let ax := Layout.axes1 cmap
  scatterWith L P C cmap hc (gridOf shape.numel ax (Layout.grid1 cmap).n_eq) rfl
    (Layout.offZ cmap :: Axes.strides ax 0) rfl

/-- `Ops.scatterAddR` with the compiled launch: `C[cmap t] := β * C[cmap t] + P[t]`, fused, in place. -/
@[specialize] def scatterAddR (L : LibCodes R) {cn : Nat} (beta : R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  let ax := Layout.axes1 cmap
  scatterAddWith L beta P C cmap hc (gridOf shape.numel ax (Layout.grid1 cmap).n_eq) rfl
    (Layout.offZ cmap :: Axes.strides ax 0) rfl

/-- `Ops.scatterOpt` with the compiled launches: **a row-major tensor into a destination layout**, overwriting
(`none`) or added to `β` times the destination (`some β`). -/
@[specialize] def scatterOpt (L : LibCodes R) {cn : Nat} (beta : Option R) (P : R^[shape.numel]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  match beta with
  | none => scatterR L P C cmap hc
  | some β => scatterAddR L β P C cmap hc

/-! ### The matrix-vector product and the rank-one update -/

section

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The launch of `gerR` on the gathered vectors, the grid `g` and the integers `l` of the layout. -/
@[specialize] def gerWith (L : LibCodes R) {an : Nat} (alpha : R) (gx : R^[rows.numel]) (gy : R^[cols.numel]) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) (g : Grid) (hg : g = Layout.grid1 amap)
    (l : List Int) (hl : (fun j => l.getD j 0) = gerInts amap) : R^[an] :=
  L.gerK.runInPlaceS g.dims.length (alpha, Env.intsL l _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, (AnyBuf.ofTensor gy, ()))) g .here
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.gerN_independent _ alpha _ _ _ _ _ an (Ops.Lemmas.ger_posA_inj amap ha))
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.gerN_inPlace _ alpha _ _ _ _ _ an)

/-- The launch of `gerR` on the gathered vectors `gx`, `gy`. -/
@[specialize] def gerG (L : LibCodes R) {an : Nat} (alpha : R) (gx : R^[rows.numel]) (gy : R^[cols.numel]) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) : R^[an] :=
  let ax := Layout.axes1 amap
  gerWith L alpha gx gy A amap ha (gridOf (rows.prod cols).numel ax (Layout.grid1 amap).n_eq) rfl
    ((cols.numel : Int) :: Layout.offZ amap :: Axes.strides ax 0) rfl

/-- `Ops.gerR` with the compiled launches: **`A := alpha x yᵀ + A` through layouts of any rank**, in place. -/
@[specialize] def gerR (L : LibCodes R) {an xn yn : Nat} (alpha : R) (x : R^[xn]) (xmap : Layout rows h(xn)) (y : R^[yn])
    (ymap : Layout cols h(yn)) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (ha : amap.Injective) :
    R^[an] :=
  gerG L alpha (gather L x xmap) (gather L y ymap) A amap ha

end

end Ops

end NumLean.KernelLang.Host
