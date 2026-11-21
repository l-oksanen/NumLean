module

public import NumLean.Kernel.Lib.GemvMatLemmas
public import NumLean.Kernel.Lib.GemvMatSetLemmas
public import NumLean.Kernel.Ops.ReduceChunk

/-!
# The matrix-vector product of a matrix through any layout: one launch, no gather

`Ops.gemvRowsC` (`Ops/ReduceChunk.lean`) gathers `x` and launches `gemvChunkN4`, which finds an entry of `A` by
the digits of its row-major position: divisions per entry unless the layout of `A` is contiguous. For a matrix
(one axis of rows, one axis of columns) the entry `(i, k)` of `A` is at `ao + i * ar + k * ac` and the entry `k`
of `x` at `xo + k * xs`, and `gemvMatChunk4` (`Lib/GemvMat.lean`) computes the rows from these five numbers: no
division, no gather, and consecutive memory read as such when `ac = 1` and `xs = 1`.

```
   row-major        ar = K, ac = 1     the rows are consecutive: vector loads
   column-major     ar = 1, ac = I     (the transpose) one multiplication per entry
   a sub-matrix     ar, ac any         one multiplication per entry
```

`Ops.gemvNewC` and `Ops.gemvC` then scale the rows by a second launch and store them through the layout of `y` by
a third. `gemvMatSet4` (`Lib/GemvMatSet.lean`) stores `alpha * row` at `y[yo + i * ys]` itself.

* `Layout.matAR amap`, `Layout.matAC amap`: the strides of the rows and of the columns of the layout of a matrix;
  `Layout.vecS xmap`: the stride of the layout of a vector; `Ops.matF`: the five integers of a launch;
* `Ops.gemvRowsMat A amap x xmap zero`: the rows of `A x` for a matrix: one launch of `gemvMatChunk4`;
* `Ops.gemvNewMat alpha A amap x xmap zero`: the fresh product `alpha * A x` of a matrix: **one launch** of
  `gemvMatSet4` (with `yo = 0`, `ys = 1`);
* `Ops.gemvSetMat alpha A amap x xmap y ymap hy`: `y := alpha * A x` through the layout of `y`, the other
  entries of `y` kept: **one launch** of `gemvMatSet4` into `y`;
* `Ops.gemvRowsM A amap x xmap zero`: the arguments of `Ops.gemvRowsC`, for shapes of any rank: `gemvRowsMat`
  when `rows` and `cols` are one axis each, `Ops.gemvRowsC` otherwise;
* `Ops.gemvNewM alpha A amap x xmap zero`: the arguments of `Ops.gemvNewC`: `gemvNewMat` for a matrix,
  `Ops.gemvNewC` otherwise;
* `Ops.gemvM alpha beta A amap x xmap y ymap hy zero`: the arguments of `Ops.gemvC`: for a matrix,
  `gemvSetMat` without `beta` (one launch) and the fused `beta * y + alpha A x` of `Ops.scatterOpt` over
  `gemvNewMat` with it (two launches); `Ops.gemvC` otherwise.

**They are the same tensors** as `Ops.gemvRowsC`, `Ops.gemvNewC`, `Ops.gemvC`, in every model
(`Ops.Lemmas.gemvRowsM_eq`, `gemvNewM_eq`, `gemvM_eq`, `Ops/GemvMatLemmas.lean`): bit for bit on floats.

Proof obligation kept here: `Layout.Lemmas.vec_inj` (an injective layout of a vector sends different entries to
different positions `offset + i * vecS`), which the launch of `gemvSetMat` takes for its independence
(`Reduce.Lemmas.gemvMatSet_independent`; the other launches take `Reduce.Lemmas.gemvMatChunk_independent`).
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

/-- The five integers of a launch of `gemvMatChunk`: `ao`, `ar`, `ac`, `xo`, `xs`. -/
def matF (ao ar ac xo xs : Int) : Nat → Int
  | 0 => ao
  | 1 => ar
  | 2 => ac
  | 3 => xo
  | 4 => xs
  | _ => 0

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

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
`gemvMatSet4`, whose groups store `alpha * row` at their index. The same tensor as `Ops.gemvNewC`
(`Ops.Lemmas.gemvNewMat_eq`). -/
def gemvNewMat {I K an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf K)) h(an))
    (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) : R^[I] :=
  gemvMatSet4.run
    (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap)
      (Layout.vecS xmap)) 0 1 alpha)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] zero
    (Reduce.Lemmas.gemvMatSet_independent 4 _ _ 0 1 alpha _ _ I I fun g g' _ _ h => by omega)

/-- **`y := alpha * A x` of a matrix through layouts**, the entries of `y` outside the layout kept: one launch
of `gemvMatSet4` into `y`, whose groups store `alpha * row` at the position of the row in the layout of `y`. The
same tensor as `Ops.gemvC` without `beta` (`Ops.Lemmas.gemvSetMat_eq`). -/
def gemvSetMat {I K an xn yn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf K)) h(an))
    (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (y : R^[yn]) (ymap : Layout (.leaf I) h(yn))
    (hy : ymap.Injective) : R^[yn] :=
  gemvMatSet4.run
    (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap)
      (Layout.vecS xmap)) (Layout.offZ ymap) (Layout.vecS ymap) alpha)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] y
    (Reduce.Lemmas.gemvMatSet_independent 4 _ _ _ _ alpha _ _ I yn (Layout.Lemmas.vec_inj ymap hy))

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **The rows of `A x`, row-major over `rows`, into `zero`**: for a matrix (`rows` and `cols` one axis each) one
launch of `gemvMatChunk4` on the strides of the layouts, without a gather of `x`; `Ops.gemvRowsC` for other
shapes. The same tensor as `Ops.gemvRowsC` (`Ops.Lemmas.gemvRowsM_eq`). -/
def gemvRowsM {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  match rr, rc, rows, cols, amap, xmap, zero with
  | .leaf, .leaf, .leaf _, .leaf _, amap, xmap, zero => gemvRowsMat A amap x xmap zero
  | _, _, _, _, amap, xmap, zero => gemvRowsC A amap x xmap zero

/-- **The fresh product `alpha * A x`, row-major over `rows`**: what NumLean's `tensorGemvNew` takes. For a
matrix one launch (`gemvNewMat`); `Ops.gemvNewC` for other shapes. The same tensor as `Ops.gemvNewC`
(`Ops.Lemmas.gemvNewM_eq`). -/
def gemvNewM {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  match rr, rc, rows, cols, amap, xmap, zero with
  | .leaf, .leaf, .leaf _, .leaf _, amap, xmap, zero => gemvNewMat alpha A amap x xmap zero
  | _, _, _, _, amap, xmap, zero => gemvNewC alpha A amap x xmap zero

/-- **`y := alpha A x + beta y` through layouts of any rank**: what NumLean's `tensorGemv` takes. For a matrix:
without `beta` one launch (`gemvSetMat`), with `beta` the fresh product (`gemvNewMat`) and its fused addition to
`beta * y` through the layout of `y` (`Ops.scatterOpt`): two launches. `Ops.gemvC` for other shapes. The same
tensor as `Ops.gemvC` (`Ops.Lemmas.gemvM_eq`). -/
def gemvM {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) : R^[yn] :=
  match rr, rc, rows, cols, amap, xmap, ymap, hy, zero with
  | .leaf, .leaf, .leaf I, .leaf _, amap, xmap, ymap, hy, zero =>
    match beta with
    | none => gemvSetMat alpha A amap x xmap y ymap hy
    | some β => scatterOpt (shape := .leaf I) (some β) (gemvNewMat alpha A amap x xmap zero) y ymap hy
  | _, _, _, _, amap, xmap, ymap, hy, zero => gemvC alpha beta A amap x xmap y ymap hy zero

end Ops

end NumLean.KernelLang
