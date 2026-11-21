module

public import NumLean.Kernel.Lib.ScalNLemmas
public import NumLean.Kernel.Ops.Axpy
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Run.LayoutLemmas

/-!
# The updates in place with the numbers of a launch computed once

An operation of `Ops/` names the grid of its launch and its integer parameters by functions of the layouts
(`axpyGrid xmap ymap`, `axpyInts xmap ymap : Nat → Int`), each of which normalises the axes of the layouts
(`Axes.normOf`); read that way, a launch over `r` axes normalises them several times per parameter. A backend
that launches on a device pays that on the host at every call, where the launch itself takes a few microseconds.
The operations here are the same launches with the numbers computed **once**:

* `Env.ofList l N`: the values of `N` integer parameters from a list, in one pass (`Lemmas.ofList_eq`: it is
  `Env.ints` of the entries of the list);
* `axpyD a xs xmap ys ymap hy` is `axpyR` (`Ops.Lemmas.axpyD_eq`), `mulD xs xmap ys ymap hy` is `mulR`
  (`Ops.Lemmas.mulD_eq`): the axes are normalised once, and not at all for a shape of one axis of an extent other
  than `1` (a vector: the grid and the integers are read from the layouts);
* `scalD a xs xmap hx` is `scalR` (`Ops.Lemmas.scalD_eq`): one launch of `scalN` (`Lib/ScalN.lean`), which has
  the one buffer `xs`: `scalR` launches `scatterOpN .scal`, whose second buffer (not read) it makes at every
  call.

`tensorRingOpsOfKernels` (`Ring/TensorRingOps.lean`) takes these. The theorems are in `Ops/OnceLemmas.lean`,
proved in `Ops/Internal/Once.lean`.

Proof obligations kept here (what the launches take): `Lemmas.ofList_eq`; `Ops.Lemmas.one_axes2`, `one_axes1`,
`one_grid2`, `one_ints2`, `one_grid1`, `one_ints0` (a shape of one axis of an extent other than `1` is its own
normalised axis).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The values of `N` integer parameters from a list (`0` beyond its end): `Env.ints` of the entries of the list
(`Lemmas.ofList_eq`), in one pass. -/
def Env.ofList : List Int → (N : Nat) → Env R (List.replicate N Ty.int)
  | _, 0 => ()
  | l, N + 1 => (l.headD 0, Env.ofList l.tail N)

/-- The parameters from a list are the parameters from its entries. (Proof obligation of the launches on a
list of integers: the theorems about the kernels are stated with `Env.ints`.) -/
theorem Lemmas.ofList_eq : ∀ (N : Nat) (l : List Int), (Env.ofList l N : Env R _) = Env.ints (fun j => l.getD j 0) N
  | 0, _ => rfl
  | N + 1, l => by
    show (l.headD 0, Env.ofList l.tail N) = (l.getD 0 0, Env.ints (fun j => l.getD (j + 1) 0) N)
    rw [Lemmas.ofList_eq N l.tail]
    cases l <;> simp

namespace Ops

variable {q : Rank} {shape : Shape q}

/-- The grid of a launch over the normalised axes `ax` of a shape: `axpyGrid`, `Layout.grid1`. -/
def gridD (numel : Nat) (ax : List (Nat × List Int)) (h : numel = axesSize (ax.map (·.1))) : Grid :=
  ⟨numel, ax.map (·.1), h⟩

/-- The stride of a layout of one axis, as an integer of a kernel. -/
@[inline] def strideD {e n : Nat} (l : Layout (.leaf e) h(n)) : Int := ((l.stride.toScalar.toScalar : Nat) : Int)

/-! ### Proof obligations: one axis has nothing to normalise -/

/-- The normalised axes of two layouts of one axis of an extent other than `1`. -/
theorem Lemmas.one_axes2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    axpyAxes xmap ymap = [(e, [strideD xmap, strideD ymap])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := xmap
  obtain ⟨⟨oy, sy⟩, hy⟩ := ymap
  cases sx with | leaf sx =>
  cases sy with | leaf sy =>
  simp [axpyAxes, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, strideD]

/-- The normalised axes of a layout of one axis of an extent other than `1`. -/
theorem Lemmas.one_axes1 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    Layout.axes1 l = [(e, [strideD l])] := by
  obtain ⟨⟨ox, sx⟩, hx⟩ := l
  cases sx with | leaf sx =>
  simp [Layout.axes1, Axes.normOf, Axes.ofLayouts, Layout.strsZ, HTuple.toList, Axes.norm, he, HTuple.toScalar, strideD]

/-- The grid of two layouts of one axis. -/
theorem Lemmas.one_grid2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = axpyGrid xmap ymap := by
  simp [axpyGrid, Lemmas.one_axes2 xmap ymap he, HTuple.numel]

/-- The integers of two layouts of one axis. -/
theorem Lemmas.one_ints2 {e n m : Nat} (xmap : Layout (.leaf e) h(n)) (ymap : Layout (.leaf e) h(m)) (he : e ≠ 1) :
    (fun j => [Layout.offZ xmap, strideD xmap, Layout.offZ ymap, strideD ymap].getD j 0) = axpyInts xmap ymap := by
  unfold axpyInts
  rw [Lemmas.one_axes2 xmap ymap he]
  rfl

/-- The grid of a layout of one axis. -/
theorem Lemmas.one_grid1 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (⟨e, [e], rfl⟩ : Grid) = Layout.grid1 l := by
  simp [Layout.grid1, Layout.dims1, Lemmas.one_axes1 l he, HTuple.numel]

/-- The integers of a layout of one axis, for a kernel that stores at the position of its work item. -/
theorem Lemmas.one_ints0 {e n : Nat} (l : Layout (.leaf e) h(n)) (he : e ≠ 1) :
    (fun j => [Layout.offZ l, strideD l].getD j 0) = Layout.ints0 l := by
  unfold Layout.ints0
  rw [Lemmas.one_axes1 l he]
  rfl

variable {Rs : Type} [ROps R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R]

/-! ### `axpyD` -/

/-- The launch of `axpyR` on the grid `g` and the integers `l` of the two layouts. -/
def axpyWithD {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (hymap : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) : R^[m] :=
  (axpyN g.dims.length).runInPlaceWith (axpyN.built g.dims.length) rfl (a, Env.ofList l _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.axpyN_independent _ a _ _ _ _ m (Lemmas.axpy_posY_inj xmap ymap hymap))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.axpyN_inPlace _ a _ _ _ _ m)

/-- **`y := a x + y` through two layouts of any shape**, in place: `axpyR` (`Ops.Lemmas.axpyD_eq`) with the axes
normalised once, and not at all for a shape of one axis. -/
def axpyD {n m : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hymap : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hymap with
  | _, .leaf e, xmap, ymap, hymap =>
    if he : e = 1 then
      axpyWithD a xs xmap ys ymap hymap (axpyGrid xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)) rfl
    else
      axpyWithD a xs xmap ys ymap hymap ⟨e, [e], rfl⟩ (Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, strideD xmap, Layout.offZ ymap, strideD ymap] (Lemmas.one_ints2 xmap ymap he)
  | _, shape, xmap, ymap, hymap =>
    let ax := axpyAxes xmap ymap
    axpyWithD a xs xmap ys ymap hymap (gridD shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-! ### `mulD` -/

/-- The launch of `mulR` on the grid `g` and the integers `l` of the two layouts. -/
def mulWithD {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) (g : Grid) (hg : g = axpyGrid xmap ymap) (l : List Int)
    (hl : (fun j => l.getD j 0) = axpyInts xmap ymap) : R^[m] :=
  (mulK g.dims.length).runInPlaceWith (mulK.built g.dims.length) rfl ((0 : R), Env.ofList l _)
    (AnyBuf.ofTensor ys, (AnyBuf.ofTensor xs, ())) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scatterOp2N_independent .mul _ (0 : R) _ _ _ _ m (Lemmas.axpy_posY_inj xmap ymap hy))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scatterOp2N_inPlace .mul _ (0 : R) _ _ _ _ m)

/-- **`ys[ymap t] := ys[ymap t] * xs[xmap t]`**: `mulR` (`Ops.Lemmas.mulD_eq`) with the axes normalised once, and
not at all for a shape of one axis. -/
def mulD {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (hy : ymap.Injective) : R^[m] :=
  match q, shape, xmap, ymap, hy with
  | _, .leaf e, xmap, ymap, hy =>
    if he : e = 1 then
      mulWithD xs xmap ys ymap hy (axpyGrid xmap ymap) rfl
        ((Layout.offZ xmap :: Axes.strides (axpyAxes xmap ymap) 0) ++
          (Layout.offZ ymap :: Axes.strides (axpyAxes xmap ymap) 1)) rfl
    else
      mulWithD xs xmap ys ymap hy ⟨e, [e], rfl⟩ (Lemmas.one_grid2 xmap ymap he)
        [Layout.offZ xmap, strideD xmap, Layout.offZ ymap, strideD ymap] (Lemmas.one_ints2 xmap ymap he)
  | _, shape, xmap, ymap, hy =>
    let ax := axpyAxes xmap ymap
    mulWithD xs xmap ys ymap hy (gridD shape.numel ax (axpyGrid xmap ymap).n_eq) rfl
      ((Layout.offZ xmap :: Axes.strides ax 0) ++ (Layout.offZ ymap :: Axes.strides ax 1)) rfl

/-! ### `scalD` -/

/-- The launch of `scalN` on the grid `g` and the integers `l` of the layout. -/
def scalWithD {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) (g : Grid)
    (hg : g = Layout.grid1 xmap) (l : List Int) (hl : (fun j => l.getD j 0) = Layout.ints0 xmap) : R^[n] :=
  (scalN g.dims.length).runInPlaceWith (scalN.built g.dims.length) rfl (a, Env.ofList l _)
    (AnyBuf.ofTensor xs, ()) g .here
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_independent _ a _ _ _ n (Layout.Lemmas.posN_ints0_inj xmap hx))
    (by
      subst hg
      rw [KernelLang.Lemmas.ofList_eq, hl]
      exact Update.Lemmas.scalN_inPlace _ a _ _ _ n)

/-- **`xs[xmap t] := a * xs[xmap t]`**: the tensor of `scalR` (`Ops.Lemmas.scalD_eq`) by one launch of `scalN`,
the kernel with the one buffer `xs`; the axes are normalised once, and not at all for a shape of one axis. -/
def scalD {n : Nat} (a : R) (xs : R^[n]) (xmap : Layout shape h(n)) (hx : xmap.Injective) : R^[n] :=
  match q, shape, xmap, hx with
  | _, .leaf e, xmap, hx =>
    if he : e = 1 then
      scalWithD a xs xmap hx (Layout.grid1 xmap) rfl (Layout.offZ xmap :: Axes.strides (Layout.axes1 xmap) 0) rfl
    else
      scalWithD a xs xmap hx ⟨e, [e], rfl⟩ (Lemmas.one_grid1 xmap he) [Layout.offZ xmap, strideD xmap]
        (Lemmas.one_ints0 xmap he)
  | _, shape, xmap, hx =>
    let ax := Layout.axes1 xmap
    scalWithD a xs xmap hx (gridD shape.numel ax (Layout.grid1 xmap).n_eq) rfl
      (Layout.offZ xmap :: Axes.strides ax 0) rfl

end Ops

end NumLean.KernelLang
