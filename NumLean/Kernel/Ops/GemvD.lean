module

public import NumLean.Kernel.Lib.GemvLanesALemmas
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.ReduceD

/-!
# The matrix-vector product through layouts as one launch

`gemvNewR alpha A amap x xmap zero` (`Ops/Gemv.lean`) is three launches and a tensor of zeros: `x` is gathered
through its layout, `gemvLanesN8` computes the rows into the zeros, and the rows are scaled by `alpha` in place.
Here the same product is **one launch into a fresh output**:

* `gemvNewD alpha A amap x xmap`: one launch of `gemvLanesAN8` (`Lib/GemvLanesA.lean`), which reads `A` and `x`
  through their layouts and stores `alpha` times every row; the numbers of the launch are computed once;
* `gemvD alpha beta A amap x xmap y ymap hy`: the arguments of NumLean's `tensorGemv`: the fresh product, then
  one launch that puts it into `y` through `ymap` (`scatterOpt`): two launches.

```
   gemvNewR   x ──gather──▶ x' ; (A, x') ──gemvLanesN8──▶ rows (into zeros) ──scalAll alpha──▶ result
   gemvNewD   (A, x, alpha) ──gemvLanesAN8──▶ result
```

**They are the same tensors**, in every model: `Ops.Lemmas.gemvNewD_eq`, `gemvD_eq` (`Ops/GemvDLemmas.lean`): the
same lanes, the same tree, the same product with `alpha`, bit for bit on floats. So every theorem about
`gemvNewR` and `gemvR` (over `ℝ` they are NumLean's `tensorGemvNew`, `tensorGemv`; the rounding bounds of
`Ring/`) is one about these.

* `gemvIntsD amap xmap`: the integers of `gemvLanesAN`: those of the layout of `A`, then those of the layout of
  `x`.

Proof obligation kept here: `Lemmas.gemvListD_ints` (the list of the integers has the entries `gemvIntsD`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **The integers of `gemvLanesAN` for the layouts of the matrix and of the vector**: the `3 ra + 1` integers of
the layout of `A` on its normalised axes (`Layout.ints1`), then the `3 rx + 1` integers of the layout of `x`. -/
def gemvIntsD {an xn : Nat} (amap : Layout (.prod rows cols) h(an)) (xmap : Layout cols h(xn)) : Nat → Int :=
  fun j => if j < 3 * (Layout.dims1 amap).length + 1 then Layout.ints1 amap j
    else Layout.ints1 xmap (j - (3 * (Layout.dims1 amap).length + 1))

/-- The list of the integers of the two layouts has the entries `gemvIntsD`. (Proof obligation of the launch of
`gemvNewD`.) -/
theorem Lemmas.gemvListD_ints {an xn : Nat} (amap : Layout (.prod rows cols) h(an)) (xmap : Layout cols h(xn)) :
    (fun j => (layoutListD ((Layout.axes1 amap).map (·.1)) (Layout.offZ amap) (Axes.strides (Layout.axes1 amap) 0) ++
        layoutListD ((Layout.axes1 xmap).map (·.1)) (Layout.offZ xmap) (Axes.strides (Layout.axes1 xmap) 0)).getD j 0)
      = gemvIntsD amap xmap := by
  funext j
  have hlen : (layoutListD ((Layout.axes1 amap).map (·.1)) (Layout.offZ amap)
      (Axes.strides (Layout.axes1 amap) 0)).length = 3 * (Layout.dims1 amap).length + 1 := by
    simp [layoutListD, Axes.strides, Layout.dims1]
    omega
  unfold gemvIntsD
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    rfl
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, ← List.getD_eq_getElem?_getD]
    rfl

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `gemvNewD` on the axes `da`, `dx` and the integers `l` of the two layouts, into a fresh
output. -/
def gemvNewWithD {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (da : List Nat) (_ha : da = Layout.dims1 amap) (dx : List Nat)
    (_hx : dx = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = gemvIntsD amap xmap) :
    R^[rows.numel] :=
  (gemvLanesAN8 da.length dx.length).runNew ((cols.numel : Int), (alpha, Env.ofList l _))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [rows.numel] rows.numel
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.gemvAN_independent 8 _ _ _ _ _ _ _ rows.numel rows.numel)

/-- **The fresh product `alpha * A x`, row-major over `rows`, as one launch**: what NumLean's `tensorGemvNew`
takes. `A` and `x` are read through their layouts, the rows are scaled in the kernel, and the output is fresh.
The tensor of `gemvNewR` (`Ops.Lemmas.gemvNewD_eq`). -/
def gemvNewD {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) : R^[rows.numel] :=
  let axa := Layout.axes1 amap
  let da := axa.map (·.1)
  let axx := Layout.axes1 xmap
  let dx := axx.map (·.1)
  gemvNewWithD alpha A amap x xmap da rfl dx rfl
    (layoutListD da (Layout.offZ amap) (Axes.strides axa 0) ++ layoutListD dx (Layout.offZ xmap) (Axes.strides axx 0))
    (Lemmas.gemvListD_ints amap xmap)

/-- **`y := alpha A x + beta y` through layouts of any rank**: what NumLean's `tensorGemv` takes. The fresh
product by one launch (`gemvNewD`), then one launch that puts it into `y` through `ymap` (`scatterOpt`). The
tensor of `gemvR` (`Ops.Lemmas.gemvD_eq`). -/
def gemvD {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    R^[yn] :=
  scatterOpt beta (gemvNewD alpha A amap x xmap) y ymap hy

end NumLean.KernelLang.Ops
