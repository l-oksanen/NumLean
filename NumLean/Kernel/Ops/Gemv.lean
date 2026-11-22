module

public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.GemvLanesALemmas
public import NumLean.Kernel.Lib.GemvMatLemmas
public import NumLean.Kernel.Lib.GemvMatSetLemmas
public import NumLean.Kernel.Lib.ReduceChunkLemmas
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.Reduce

/-!
# `tensorGemvNew` and `tensorGemv` through NumLean's layouts of any rank

The fresh product `alpha * A x`, row-major over `rows`, of a matrix given by a layout over `rows x cols` and a
vector given by a layout over `cols`, the two groups of axes shapes of **any rank** (`tensorGemvNew`), and
`y := alpha A x + beta y` through a layout of `y` (`tensorGemv`, without the conjugation flag). Two strategies,
which add in different orders (both have the rounding bounds of the class, `Ring/RoundingLemmas.lean`):

| operation | strategy | who runs it |
|---|---|---|
| `gemvNewByLanes`, `gemvByLanes` | one launch of `gemvLanesAN8` (`Lib/GemvLanesA.lean`) into a fresh output: a group of `256` lanes per row, `A` and `x` read through their layouts, `alpha` in the kernel; then one launch into `y` through its layout (`scatterOpt`) | a device (`tensorRingOpsOfKernels`) |
| `gemvNewByChunks`, `gemvByChunks` | for a matrix (`rows`, `cols` one axis each) one launch of `gemvMatSet4` (`Lib/GemvMatSet.lean`) from the offsets and strides of the layouts, no gather, no division (with `beta`: the fresh product and its fused addition to `beta * y`); for other shapes the rows of `gemvChunkN4` (`gemvRowsByChunks`: `16` lanes over consecutive columns, `x` gathered), scaled and stored through the layout of `y` | the host (`Host.tensorRingOpsModel`, compiled in `Host/GemvMat.lean`) |

```
   row-major        ar = K, ac = 1     the rows are consecutive: vector loads
   column-major     ar = 1, ac = I     (the transpose) one multiplication per entry
   a sub-matrix     ar, ac any         one multiplication per entry
```

* `gemvInts amap xmap`: the integers of `gemvLanesAN`: those of the layout of `A`, then those of the layout of `x`;
* `Layout.matAR`, `Layout.matAC`: the strides of the rows and of the columns of the layout of a matrix;
  `Layout.vecS`: the stride of the layout of a vector; `matF`: the five integers of a launch for a matrix;
* `gemvRowsMat`, `gemvNewMat`, `gemvSetMat`: the launches for a matrix (the rows; `alpha` times the rows into a
  fresh output; into `y` through its layout); `gemvRowsByChunksMat`: the rows of `A x` by chunks for any shape.

The tensors of zeros the launches by chunks store into are made here. The theorems are in `Ops/GemvLemmas.lean`,
proved in `Ops/Internal/Gemv.lean`: over `ℝ` the four are NumLean's `tensorGemvNew` and `tensorGemv`, and the
launches for a matrix are the rows by chunks, bit for bit in every model.

Proof obligations kept here: `Lemmas.gemvList_ints` (the list of the integers of the two layouts has the entries
`gemvInts`), `Layout.Lemmas.vec_inj` (an injective layout of a vector sends different entries to different
positions `offset + i * vecS`: the independence of the launch of `gemvSetMat`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The stride of the rows of the layout of a matrix: the entry `(i, k)` is at
`offset + i * matAR + k * matAC`. -/
def Layout.matAR {I K m : Nat} (l : Layout (.prod (.leaf I) (.leaf K)) h(m)) : Int :=
  match l.stride with
  | .prod (.leaf s) _ => ((s.toScalar : Nat) : Int)

/-- The stride of the columns of the layout of a matrix. -/
def Layout.matAC {I K m : Nat} (l : Layout (.prod (.leaf I) (.leaf K)) h(m)) : Int :=
  match l.stride with
  | .prod _ (.leaf s) => ((s.toScalar : Nat) : Int)

/-- The stride of the layout of a vector: the entry `k` is at `offset + k * vecS`. -/
def Layout.vecS {K m : Nat} (l : Layout (.leaf K) h(m)) : Int :=
  match l.stride with
  | .leaf s => ((s.toScalar : Nat) : Int)

/-! ### Proof obligations -/

/-- **An injective layout of a vector sends different entries to different positions**: the positions
`offset + g * vecS` of the entries below the length are different (for the independence of the launch of
`Ops.gemvSetMat`). -/
theorem Layout.Lemmas.vec_inj {I m : Nat} (l : Layout (.leaf I) h(m)) (h : l.Injective) :
    ∀ g g' : Nat, g < I → g' < I →
      Layout.offZ l + (g : Int) * Layout.vecS l = Layout.offZ l + (g' : Int) * Layout.vecS l → g = g' := by
  intro g g' hg hg' he
  have key : l.evalFin ⟨.leaf g, hg⟩ = l.evalFin ⟨.leaf g', hg'⟩ := by
    obtain ⟨⟨off, str⟩, hb⟩ := l
    cases off with | leaf o =>
    cases str with | leaf s =>
    cases s with | leaf s =>
    have he' : ((o + g * s : Nat) : Int) = ((o + g' * s : Nat) : Int) := by
      push_cast
      exact he
    have he'' : o + g * s = o + g' * s := by exact_mod_cast he'
    exact FinHTuple.Lemmas.ext (congrArg HTuple.leaf he'')
  have := congrArg FinHTuple.val (h key)
  injection this

namespace Ops

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-! ## By lanes: a device -/

/-- **The integers of `gemvLanesAN` for the layouts of the matrix and of the vector**: the `3 ra + 1` integers of
the layout of `A` on its normalised axes (`Layout.ints1`), then the `3 rx + 1` integers of the layout of `x`. -/
def gemvInts {an xn : Nat} (amap : Layout (.prod rows cols) h(an)) (xmap : Layout cols h(xn)) : Nat → Int :=
  fun j => if j < 3 * (Layout.dims1 amap).length + 1 then Layout.ints1 amap j
    else Layout.ints1 xmap (j - (3 * (Layout.dims1 amap).length + 1))

/-- The list of the integers of the two layouts has the entries `gemvInts`. (Proof obligation of the launch of
`gemvNewByLanes`.) -/
theorem Lemmas.gemvList_ints {an xn : Nat} (amap : Layout (.prod rows cols) h(an)) (xmap : Layout cols h(xn)) :
    (fun j => (layoutList ((Layout.axes1 amap).map (·.1)) (Layout.offZ amap) (Axes.strides (Layout.axes1 amap) 0) ++
        layoutList ((Layout.axes1 xmap).map (·.1)) (Layout.offZ xmap) (Axes.strides (Layout.axes1 xmap) 0)).getD j 0)
      = gemvInts amap xmap := by
  funext j
  have hlen : (layoutList ((Layout.axes1 amap).map (·.1)) (Layout.offZ amap)
      (Axes.strides (Layout.axes1 amap) 0)).length = 3 * (Layout.dims1 amap).length + 1 := by
    simp [layoutList, Axes.strides, Layout.dims1]
    omega
  unfold gemvInts
  split
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    rfl
  · rename_i h
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hlen, ← List.getD_eq_getElem?_getD]
    rfl

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The launch of `gemvNewByLanes` on the axes `da`, `dx` and the integers `l` of the two layouts, into a fresh
output. -/
def gemvNewByLanesWith {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (da : List Nat) (_ha : da = Layout.dims1 amap) (dx : List Nat)
    (_hx : dx = Layout.dims1 xmap) (l : List Int) (_hl : (fun j => l.getD j 0) = gemvInts amap xmap) :
    R^[rows.numel] :=
  (gemvLanesAN8 da.length dx.length).runNew ((cols.numel : Int), (alpha, Env.ofList l _))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [rows.numel] rows.numel
    (by rw [KernelLang.Lemmas.ofList_eq]; exact Reduce.Lemmas.gemvAN_independent 8 _ _ _ _ _ _ _ rows.numel rows.numel)

/-- **The fresh product `alpha * A x`, row-major over `rows`, as one launch**: what NumLean's `tensorGemvNew`
takes. `A` and `x` are read through their layouts, the rows are scaled in the kernel, and the output is fresh.
Every lane is that of the rows of `gemvLanesN8` on the gathered `x`, bit for bit
(`Ops.Internal.gemvNewByLanes_eq`). -/
def gemvNewByLanes {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) : R^[rows.numel] :=
  let axa := Layout.axes1 amap
  let da := axa.map (·.1)
  let axx := Layout.axes1 xmap
  let dx := axx.map (·.1)
  gemvNewByLanesWith alpha A amap x xmap da rfl dx rfl
    (layoutList da (Layout.offZ amap) (Axes.strides axa 0) ++ layoutList dx (Layout.offZ xmap) (Axes.strides axx 0))
    (Lemmas.gemvList_ints amap xmap)

/-- **`y := alpha A x + beta y` through layouts of any rank**: what NumLean's `tensorGemv` takes. The fresh
product by one launch (`gemvNewByLanes`), then one launch that puts it into `y` through `ymap` (`scatterOpt`). -/
def gemvByLanes {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    R^[yn] :=
  scatterOpt beta (gemvNewByLanes alpha A amap x xmap) y ymap hy

/-! ## By chunks: the host -/

/-- The rows of `A x`, row-major over `rows`, into `zero`, in the order of the host: one launch, a group per row,
`16` lanes over consecutive columns. -/
def gemvRowsByChunks {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  (gemvChunkN4 (Layout.dims1 amap).length).run ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), ())) [rows.numel] zero
    (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ rows.numel rows.numel)

/-- The five integers of a launch of `gemvMatChunk`: `ao`, `ar`, `ac`, `xo`, `xs`. -/
def matF (ao ar ac xo xs : Int) : Nat → Int
  | 0 => ao
  | 1 => ar
  | 2 => ac
  | 3 => xo
  | 4 => xs
  | _ => 0

/-- **The rows of `A x` for a matrix through any layout**, into `zero`: one launch of `gemvMatChunk4`, a group
per row, `16` lanes over the columns; `x` is read through its layout. -/
def gemvRowsMat {I K an xn : Nat} (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn])
    (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) : R^[I] :=
  gemvMatChunk4.run
    ((K : Int), Env.ints (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap)
      (Layout.vecS xmap)) 5)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] zero
    (Reduce.Lemmas.gemvMatChunk_independent 4 _ _ _ _ I I)

/-- **The fresh product `alpha * A x` of a matrix through any layout**, into `zero`: one launch of
`gemvMatSet4`, whose groups store `alpha * row` at their index. The same tensor as the rows of
`gemvRowsByChunks` scaled by `alpha` (`Ops.Lemmas.gemvNewMat_eq`). -/
def gemvNewMat {I K an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf K)) h(an))
    (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) : R^[I] :=
  gemvMatSet4.run
    (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap)
      (Layout.vecS xmap)) 0 1 alpha)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] zero
    (Reduce.Lemmas.gemvMatSet_independent 4 _ _ 0 1 alpha _ _ I I fun g g' _ _ h => by omega)

/-- **`y := alpha * A x` of a matrix through layouts**, the entries of `y` outside the layout kept: one launch
of `gemvMatSet4` into `y`, whose groups store `alpha * row` at the position of the row in the layout of `y`. The
same tensor as the rows of `gemvRowsByChunks`, scaled and stored through the layout of `y`
(`Ops.Lemmas.gemvSetMat_eq`). -/
def gemvSetMat {I K an xn yn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf K)) h(an))
    (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf I) h(yn))
    (hy : ymap.Injective) : R^[yn] :=
  gemvMatSet4.run
    (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap)
      (Layout.vecS xmap)) (Layout.offZ ymap) (Layout.vecS ymap) alpha)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] y
    (Reduce.Lemmas.gemvMatSet_independent 4 _ _ _ _ alpha _ _ I yn (Layout.Lemmas.vec_inj ymap hy))

/-- **The rows of `A x`, row-major over `rows`, into `zero`**: for a matrix (`rows` and `cols` one axis each) one
launch of `gemvMatChunk4` on the strides of the layouts, without a gather of `x`; `Ops.gemvRowsByChunks` for other
shapes. The same tensor as `Ops.gemvRowsByChunks` (`Ops.Lemmas.gemvRowsByChunksMat_eq`). -/
def gemvRowsByChunksMat {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  match rr, rc, rows, cols, amap, xmap, zero with
  | .leaf, .leaf, .leaf _, .leaf _, amap, xmap, zero => gemvRowsMat A amap x xmap zero
  | _, _, _, _, amap, xmap, zero => gemvRowsByChunks A amap x xmap zero

/-- **The fresh product `alpha * A x`, row-major over `rows`, in the order of the host**: what NumLean's
`tensorGemvNew` takes. For a matrix one launch (`gemvNewMat`); for other shapes the rows of `gemvRowsByChunks`,
scaled by `alpha` in place (`scalAll`). -/
def gemvNewByChunks {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) : R^[rows.numel] :=
  match rr, rc, rows, cols, amap, xmap with
  | .leaf, .leaf, .leaf _, .leaf _, amap, xmap => gemvNewMat alpha A amap x xmap (Tensor.replicate 0)
  | _, _, _, _, amap, xmap => scalAll alpha (gemvRowsByChunks A amap x xmap (Tensor.replicate 0))

/-- **`y := alpha A x + beta y` through layouts of any rank, in the order of the host**: what NumLean's
`tensorGemv` takes. For a matrix: without `beta` one launch (`gemvSetMat`), with `beta` the fresh product
(`gemvNewMat`) and its fused addition to `beta * y` through the layout of `y` (`scatterOpt`): two launches. For
other shapes the rows of `gemvRowsByChunks`, scaled and stored through the layout of `y`. -/
def gemvByChunks {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective) :
    R^[yn] :=
  match rr, rc, rows, cols, amap, xmap, ymap, hy with
  | .leaf, .leaf, .leaf I, .leaf _, amap, xmap, ymap, hy =>
    match beta with
    | none => gemvSetMat alpha A amap x xmap y ymap hy
    | some β =>
      scatterOpt (shape := .leaf I) (some β) (gemvNewMat alpha A amap x xmap (Tensor.replicate 0)) y ymap hy
  | _, _, _, _, amap, xmap, ymap, hy =>
    scatterOpt beta (scalAll alpha (gemvRowsByChunks A amap x xmap (Tensor.replicate 0))) y ymap hy

end Ops

end NumLean.KernelLang
