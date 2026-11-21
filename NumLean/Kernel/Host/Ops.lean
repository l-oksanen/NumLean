module

public import NumLean.Kernel.Host.Front
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Ger
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Ops.Update

/-!
# Operations of `Ops/` with compiled launches

`Host.LibCodes R` is the compiled code of the kernels of the library at the scalar `R`: one `Host.Code` or
`Host.Family` per kernel that an operation of `NumLean/Kernel/Ops/` launches (`Host.codes32`, `Host.codes64` in
`Host/Lib.lean` are the two values).

An operation of `Ops/` is written with the launches of `KernelOps`. **Its compiled form is its text with every
launch replaced by the compiled launch** of `Host/Front.lean`, and takes the codes `L : Host.LibCodes R`. Written
here, as the first set and as the pattern for the rest:

| `Ops/` | compiled form |
|---|---|
| `Ops.axpyR` | `Host.Ops.axpyR L` |
| `sumPartials`, `Ops.sumPartialsR`, `Ops.sumR` | `Host.Ops.sumPartials L`, `sumPartialsR L`, `sumR L` |
| `dotPartials`, `Ops.dotPartialsR`, `Ops.dotR` | `Host.Ops.dotPartials L`, `dotPartialsR L`, `dotR L` |
| `Layout.gather` | `Host.Ops.gather L` |
| `Ops.scalAll`, `Ops.gemmNewR`, `Ops.gemmNewFast` | `Host.Ops.scalAll L`, `gemmNewR L`, `gemmNewFast L` |
| `Ops.scatterOp`, `Ops.scalR`, `Ops.mulR`, `Ops.axpySelfR` | `Host.Ops.scatterOp L`, `scalR L`, `mulR L`, `axpySelfR L` |
| `Ops.scatterR`, `Ops.scatterAddR`, `Ops.scatterOpt` | `Host.Ops.scatterR L`, `scatterAddR L`, `scatterOpt L` |
| `Ops.gemvRows`, `Ops.gemvNewR`, `Ops.gemvR` | `Host.Ops.gemvRows L`, `gemvNewR L`, `gemvR L` |
| `Ops.gerR` | `Host.Ops.gerR L` |
| `sliceT`, `placeT`, `Ops.gemmPart`, `Ops.gemmNewLoop`, `Ops.gemmNew`, `Ops.gemmR` | `Host.Ops.sliceT L`, `placeT L`, `gemmPart L`, `gemmNewLoop L`, `gemmNew L`, `gemmR L` |

**The numbers of a launch are computed once.** A launch through a layout takes its grid and its integer
parameters from one normalisation of the axes (the forms `…With`: `axpyWith`, `mulWith`, `scatterOpWith`,
`scatterWith`, `scatterAddWith`, `gatherWith`, `sumPartialsWith`, `dotPartialsWith`, `gemvRowsWith`, `gerWith`,
with the parameters built from a list, `Env.intsL`), and `axpyR`, `mulR`, `scatterOp` (`scalR`, `axpySelfR`) over a
shape of one axis take them from the layouts without normalising (`stride1`).

Each is equal to the operation it copies, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.axpyR_eq`, … in `Host/OpsLemmas.lean`), so every theorem about the operation holds for it.
Every operation behind `tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`) has its compiled form here;
`Host/Ring.lean` makes the `TensorRingOps` of them.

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
  /-- The update `op` through a layout of `r` axes (`Ops.scatterOp`: `scalR`, `axpySelfR`). -/
  scatterOpK : (op : Update.Op) → Family (fun r => (scatterOpK op r).toKernel) R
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
  /-- A part put at its place (`placeT`). -/
  placeS : Code placeS.toKernel R
  /-- The partial sums of a vector (`sumPartials`). -/
  sumLanes8 : Code sumLanes8 R
  /-- The partial dot products of two vectors (`dotPartials`). -/
  dotLanes8 : Code dotLanes8 R
  /-- The partial sums through a layout of `r` axes (`Ops.sumPartialsR`). -/
  sumLanesN8 : Family sumLanesN8 R
  /-- The partial dot products through two layouts of `r` axes (`Ops.dotPartialsR`). -/
  dotLanesN8 : Family dotLanesN8 R
  /-- The rows of a matrix-vector product through a layout of `r` axes (`Ops.gemvRows`). -/
  gemvLanesN8 : Family gemvLanesN8 R
  /-- The entries a layout of `r` axes selects (`Layout.gather`). -/
  gatherK : Family (fun r => (gatherK r).toKernel) R
  /-- The batched matrix product, entry by entry (`Ops.gemmNewR`). -/
  gemmBatch : Code gemmBatch.toKernel R
  /-- A part taken out (`sliceT`). -/
  sliceK : Code sliceK.toKernel R
  /-- The register-blocked matrix product (`Ops.gemmNewFast`, `Ops.gemmPart`). -/
  gemmRegStd : Code gemmRegStd R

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

/-- The stride of a layout of one axis, as an integer of a kernel. -/
@[inline] def stride1 {e n : Nat} (l : Layout (.leaf e) h(n)) : Int := ((l.stride.toScalar.toScalar : Nat) : Int)

/-- The normalised axes of two layouts of one axis of an extent other than `1`. (Proof obligation of the
operations on vectors.) -/
theorem Lemmas.axes2_leaf {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    axpyAxes xmap ymap = [(e, [stride1 xmap, stride1 ymap])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := xmap
  obtain ⟨⟨oy, sy⟩, hy⟩ := ymap
  cases sx with | leaf sx =>
  cases sy with | leaf sy =>
  simp [axpyAxes, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, stride1]

/-- The normalised axes of a layout of one axis of an extent other than `1`. (Proof obligation of the operations
on vectors.) -/
theorem Lemmas.axes1_leaf {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    Layout.axes1 l = [(e, [stride1 l])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := l
  cases sx with | leaf sx =>
  simp [Layout.axes1, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, stride1]

/-- The grid of two layouts of one axis. (Proof obligation of the operations on vectors.) -/
theorem Lemmas.grid2_leaf {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = axpyGrid xmap ymap := by
  simp [axpyGrid, Lemmas.axes2_leaf xmap ymap he, HTuple.numel]

/-- The integers of two layouts of one axis. (Proof obligation of the operations on vectors.) -/
theorem Lemmas.ints2_leaf {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (fun j => [Layout.offZ xmap, stride1 xmap, Layout.offZ ymap, stride1 ymap].getD j 0) = axpyInts xmap ymap := by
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
    (fun j => [Layout.offZ l, stride1 l].getD j 0) = Layout.ints0 l := by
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
        [Layout.offZ xmap, stride1 xmap, Layout.offZ ymap, stride1 ymap] (Lemmas.ints2_leaf xmap ymap he)
  | _, shape, xmap, ymap, hymap =>
    let ax := axpyAxes xmap ymap
    axpyWith L a xs xmap ys ymap hymap (gridOf shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- `sumPartials` with the compiled launch: the partial sums of `x` over `G` groups of `256` lanes. -/
@[specialize] def sumPartials (L : LibCodes R) (G : Nat) {n : Nat} (x : R^[n]) (zero : R^[G]) : R^[G] :=
  L.sumLanes8.run ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, ()) [G] zero
    (Reduce.Lemmas.sum_independent 8 _ _ _ G G)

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

/-- The integers of the axes `d` followed by `tail` (`Axes.axesInts`), as a list. -/
@[specialize] def axesList (d : List Nat) (tail : List Int) : List Int :=
  ((List.range d.length).map fun k => ((axisStride d d.length k : Nat) : Int)) ++
    ((d.map fun e => ((e : Nat) : Int)) ++ tail)

/-- The launch of `sumPartialsR` on the axes `d` and the integers `l` of the layout. -/
@[specialize] def sumPartialsWith (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G])
    (d : List Nat) (_hd : d = Layout.dims1 xmap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = Layout.ints1 xmap) : R^[G] :=
  L.sumLanesN8.run d.length ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.intsL l _))
    (AnyBuf.ofTensor xs, ()) [G] zero (by rw [Lemmas.intsL_eq]; exact Reduce.Lemmas.sumN_independent 8 _ _ _ _ _ G G)

/-- `Ops.sumPartialsR` with the compiled launch: the partial sums of the entries of a layout. -/
@[specialize] def sumPartialsR (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G]) :
    R^[G] :=
  let ax := Layout.axes1 xmap
  let d := ax.map (·.1)
  sumPartialsWith L G xs xmap zero d rfl (layoutList d (Layout.offZ xmap) (Axes.strides ax 0))
    (Lemmas.layoutList_ints1 xmap)

/-- `Ops.sumR` with the compiled launches: **the sum of the entries of a layout of any shape**. -/
@[specialize] def sumR (L : LibCodes R) (G : Nat) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero : R^[G])
    (zero1 : R^[1]) : R^[1] :=
  sumPartials L 1 (sumPartialsR L G xs xmap zero) zero1

/-- `dotPartials` with the compiled launch: the partial dot products of `x` and `y` over `G` groups. -/
@[specialize] def dotPartials (L : LibCodes R) (G : Nat) {n : Nat} (x y : R^[n]) (zero : R^[G]) : R^[G] :=
  L.dotLanes8.run ((n : Int), (((G * 2 ^ 8 : Nat) : Int), ())) (AnyBuf.ofTensor x, (AnyBuf.ofTensor y, ())) [G]
    zero (Reduce.Lemmas.dot_independent 8 _ _ _ _ G G)

/-- The launch of `dotPartialsR` on the axes `d` and the integers `l` of the two layouts. -/
@[specialize] def dotPartialsWith (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (d : List Nat) (_hd : d = dotDims xmap ymap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = dotInts xmap ymap) : R^[G] :=
  L.dotLanesN8.run d.length ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.intsL l _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] zero
    (by rw [Lemmas.intsL_eq]; exact Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- `Ops.dotPartialsR` with the compiled launch: the partial dot products of the entries of two layouts. -/
@[specialize] def dotPartialsR (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) : R^[G] :=
  let ax := dotAxes xmap ymap
  let d := ax.map (·.1)
  dotPartialsWith L G xs xmap ys ymap zero d rfl
    (axesList d (Layout.offZ xmap :: Axes.strides ax 0 ++ Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- `Ops.dotR` with the compiled launches: **the dot product of the entries of two layouts of any shape**. -/
@[specialize] def dotR (L : LibCodes R) (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials L 1 (dotPartialsR L G xs xmap ys ymap zero) zero1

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

variable {rb ri rj rk : Rank} {bs : Shape rb} {is : Shape ri} {js : Shape rj} {ks : Shape rk}

/-- `Ops.gemmNewR` with the compiled launches: **the batched product through layouts of any rank**, into a fresh
row-major tensor. -/
@[specialize] def gemmNewR (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) : R^[(bs.prod (is.prod js)).numel] :=
  gemmBatch.runHost L.gemmBatch ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), (alpha, ()))))
    (AnyBuf.ofTensor (gather L A amap), (AnyBuf.ofTensor (gather L B bmap), ()))
    (Fin (bs.prod (is.prod js)).numel)

/-- `Ops.gemmNewFast` with the compiled launches: **the product without a batch, by the register-blocked
kernel**. -/
@[specialize] def gemmNewFast (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) : R^[(bs.prod (is.prod js)).numel] :=
  scalAll L alpha
    (L.gemmRegStd.run ((is.numel : Int), ((js.numel : Int), ((ks.numel : Int), ())))
      (AnyBuf.ofTensor (gather L A amap), (AnyBuf.ofTensor (gather L B bmap), ()))
      [(is.numel + 128 - 1) / 128, (js.numel + 128 - 1) / 128] zero
      (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _))

/-! ### The updates through one layout, and the scatters -/

/-- The launch of `scatterOp` on the grid `g` and the integers `l` of the layout. -/
@[specialize] def scatterOpWith (L : LibCodes R) {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) (g : Grid) (hg : g = Layout.grid1 cmap) (l : List Int)
    (hl : (fun j => l.getD j 0) = Layout.ints0 cmap) : R^[cn] :=
  (L.scatterOpK op).runInPlaceS g.dims.length (c, Env.intsL l _) (AnyBuf.ofTensor C, (AnyBuf.ofTensor P, ())) g .here
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterOpN_independent op _ c _ _ _ _ cn (Layout.Lemmas.posN_ints0_inj cmap hc))
    (by
      subst hg
      rw [Lemmas.intsL_eq, hl]
      exact Update.Lemmas.scatterOpN_inPlace op _ c _ _ _ _ cn)

/-- `Ops.scatterOp` with the compiled launch: **an update of the entries of a destination layout from a row-major
operand**, in place. -/
@[specialize] def scatterOp (L : LibCodes R) {cn k : Nat} (op : Update.Op) (c : R) (P : R^[k]) (C : R^[cn])
    (cmap : Layout shape h(cn)) (hc : cmap.Injective) : R^[cn] :=
  match q, shape, cmap, hc with
  | _, .leaf e, cmap, hc =>
    if he : e = 1 then
      scatterOpWith L op c P C cmap hc (Layout.grid1 cmap) rfl
        (Layout.offZ cmap :: Axes.strides (Layout.axes1 cmap) 0) rfl
    else
      scatterOpWith L op c P C cmap hc ⟨e, [e], rfl⟩ (Lemmas.grid1_leaf cmap he)
        [Layout.offZ cmap, stride1 cmap] (Lemmas.ints0_leaf cmap he)
  | _, shape, cmap, hc =>
    let ax := Layout.axes1 cmap
    scatterOpWith L op c P C cmap hc (gridOf shape.numel ax (Layout.grid1 cmap).n_eq) rfl
      (Layout.offZ cmap :: Axes.strides ax 0) rfl

/-- `Ops.scalR` with the compiled launch: **`xs[xmap t] := a * xs[xmap t]`**. -/
@[specialize] def scalR (L : LibCodes R) {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) :
    R^[n] :=
  scatterOp L .scal a (Tensor.ofFn (fun _ => 0) : R^[1]) xs xmap hx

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
        [Layout.offZ xmap, stride1 xmap, Layout.offZ ymap, stride1 ymap] (Lemmas.ints2_leaf xmap ymap he)
  | _, shape, xmap, ymap, hy =>
    let ax := axpyAxes xmap ymap
    mulWith L xs xmap ys ymap hy (gridOf shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-- `Ops.axpySelfR` with the compiled launches: **`data[dst t] := a * data[src t] + data[dst t]`**, the source
gathered first. -/
@[specialize] def axpySelfR (L : LibCodes R) {n : Nat} (a : R) (data : R^[n]) (srcMap dstMap : Layout shape h(n))
    (hd : dstMap.Injective) : R^[n] :=
  scatterOp L .axpy a (gather L data srcMap) data dstMap hd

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

/-- The launch of `gemvRows` on the gathered vector `gx`, the axes `d` and the integers `l` of the layout. -/
@[specialize] def gemvRowsWith (L : LibCodes R) {an : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (gx : R^[cols.numel]) (zero : R^[rows.numel]) (d : List Nat) (_hd : d = Layout.dims1 amap) (l : List Int)
    (_hl : (fun j => l.getD j 0) = Layout.ints1 amap) : R^[rows.numel] :=
  L.gemvLanesN8.run d.length ((cols.numel : Int), Env.intsL l _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, ())) [rows.numel] zero
    (by rw [Lemmas.intsL_eq]; exact Reduce.Lemmas.gemvN_independent 8 _ _ _ _ _ rows.numel rows.numel)

/-- The launch of `gemvRows` on the gathered vector `gx` and the normalised axes `ax` of the layout. -/
@[specialize] def gemvRowsAx (L : LibCodes R) {an : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (gx : R^[cols.numel]) (zero : R^[rows.numel]) (ax : List (Nat × List Int)) (hax : ax = Layout.axes1 amap) :
    R^[rows.numel] :=
  gemvRowsWith L A amap gx zero (ax.map (·.1)) (by subst hax; rfl)
    (layoutList (ax.map (·.1)) (Layout.offZ amap) (Axes.strides ax 0))
    (by subst hax; exact Lemmas.layoutList_ints1 amap)

/-- The launch of `gemvRows` on the gathered vector `gx`. -/
@[specialize] def gemvRowsG (L : LibCodes R) {an : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (gx : R^[cols.numel]) (zero : R^[rows.numel]) : R^[rows.numel] :=
  gemvRowsAx L A amap gx zero (Layout.axes1 amap) rfl

/-- `Ops.gemvRows` with the compiled launches: the rows of `A x`, row-major over `rows`, into `zero`. -/
@[specialize] def gemvRows (L : LibCodes R) {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  gemvRowsG L A amap (gather L x xmap) zero

/-- `Ops.gemvNewR` with the compiled launches: the fresh product `alpha * A x`, row-major over `rows`. -/
@[specialize] def gemvNewR (L : LibCodes R) {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  scalAll L alpha (gemvRows L A amap x xmap zero)

/-- `Ops.gemvR` with the compiled launches: **`y := alpha A x + beta y` through layouts of any rank**. -/
@[specialize] def gemvR (L : LibCodes R) {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt L beta (gemvNewR L alpha A amap x xmap zero) y ymap hy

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

/-! ### The products of a batch of large matrices, and into a destination layout -/

/-- `sliceT` with the compiled launch: the `len` entries of `x` from the position `off`, as a fresh tensor. -/
@[specialize] def sliceT (L : LibCodes R) {n : Nat} (off len : Nat) (x : R^[n]) : R^[len] :=
  sliceK.runHost L.sliceK ((off : Int), ()) (AnyBuf.ofTensor x, ()) (Fin len)

/-- `placeT` with the compiled launch: `y` with the `k` entries of `x` put at the positions
`off, …, off + k - 1`. -/
@[specialize] def placeT (L : LibCodes R) {k m : Nat} (off : Nat) (x : R^[k]) (y : R^[m]) : R^[m] :=
  placeS.runHost L.placeS ((off : Int), ()) (AnyBuf.ofTensor x, ()) k y (placeS.Lemmas.independent _ _ k m)

/-- The register-blocked product of two row-major matrices `I x K` and `K x J`, into `zero`. -/
@[specialize] def gemmReg (L : LibCodes R) (I J K : Nat) {na nb : Nat} (GA : R^[na]) (GB : R^[nb]) {m : Nat} (zero : R^[m]) :
    R^[m] :=
  L.gemmRegStd.run ((I : Int), ((J : Int), ((K : Int), ()))) (AnyBuf.ofTensor GA, (AnyBuf.ofTensor GB, ()))
    [(I + 128 - 1) / 128, (J + 128 - 1) / 128] zero
    (Gemm.Lemmas.reg_independent 16 16 2 2 4 4 (by decide) (by decide) _ _ _ _ _ _ _ _)

/-- `Ops.gemmPart` with the compiled launches: the product of the batch element `b`, by the register-blocked
kernel. -/
@[specialize] def gemmPart (L : LibCodes R) {na nb : Nat} (I J K : Nat) (GA : R^[na]) (GB : R^[nb]) (b : Nat)
    (zeroB : R^[I * J]) : R^[I * J] :=
  gemmReg L I J K (sliceT L (b * (I * K)) (I * K) GA) (sliceT L (b * (K * J)) (K * J) GB) zeroB

/-- `Ops.gemmNewLoop` with the compiled launches: **the batched product by the register-blocked kernel, one batch
element after the other**. -/
@[specialize] def gemmNewLoop (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (zero : R^[(bs.prod (is.prod js)).numel]) : R^[(bs.prod (is.prod js)).numel] :=
  let GA := gather L A amap
  let GB := gather L B bmap
  let zeroB : R^[is.numel * js.numel] := sliceT L 0 (is.numel * js.numel) zero
  scalAll L alpha ((List.range bs.numel).foldl
    (fun (P : R^[(bs.prod (is.prod js)).numel]) b =>
      placeT L (b * (is.numel * js.numel)) (gemmPart L is.numel js.numel ks.numel GA GB b zeroB) P) zero)

/-- `Ops.gemmNew` with the compiled launches: **the product through layouts of any rank**, by the register-blocked
kernel when there is no batch or for every element of a batch of large matrices, else by the batched kernel. -/
@[specialize] def gemmNew (L : LibCodes R) {an bn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod bs (.prod is ks)) h(an))
    (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn)) (zero : R^[(bs.prod (is.prod js)).numel]) :
    R^[(bs.prod (is.prod js)).numel] :=
  if bs.numel = 1 then gemmNewFast L alpha A amap B bmap zero
  else if gemmLoopWorth is.numel js.numel ks.numel then gemmNewLoop L alpha A amap B bmap zero
  else gemmNewR L alpha A amap B bmap

/-- `Ops.gemmR` with the compiled launches: **the batched product into a destination layout**. -/
@[specialize] def gemmR (L : LibCodes R) {an bn cn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod bs (.prod is ks)) h(an)) (B : R^[bn]) (bmap : Layout (.prod bs (.prod ks js)) h(bn))
    (C : R^[cn]) (cmap : Layout (.prod bs (.prod is js)) h(cn)) (hc : cmap.Injective)
    (zero : R^[(bs.prod (is.prod js)).numel]) : R^[cn] :=
  scatterOpt L beta (gemmNew L alpha A amap B bmap zero) C cmap hc

end Ops

end NumLean.KernelLang.Host
