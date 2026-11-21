module

public import NumLean.Kernel.IR.Axes
public import NumLean.Kernel.Lib.Gather
public import NumLean.Kernel.Lib.ReduceNLemmas
public import NumLean.Kernel.Lib.ReduceRun
public import NumLean.Kernel.Ops.Gemm
public import NumLean.Kernel.Ops.Scatter
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.Tensor

/-!
# The matrix-vector product and the dot product through NumLean's layouts of any rank

* `gemvNewR alpha A amap x xmap zero`: the fresh product `alpha * A x`, row-major over `rows`. One launch of
  `gemvLanesN8` over the rows (`gemvRows`: a group per row, `256` lanes over the columns, read through the layout
  of `A` on its normalised axes; `x` is gathered, it is small), then the scaling by `alpha` in place (`scalAll`,
  `Ops/Gemm.lean`).
* `gemvR alpha beta A amap x xmap y ymap hy zero`: the arguments of NumLean's `tensorGemv` (without the
  conjugation flag): the fresh product put into `y` through `ymap` (`scatterOpt`).
* `dotR G xs xmap ys ymap zero zero1`: the arguments of `tensorDot`: `dotLanesN8` over `G` groups on the normalised
  axes of the shape for both layouts (`dotPartialsR`, with `dotAxes`, `dotDims`, `dotInts`), then the sum of the
  `G` partial products by one group.

`zero`, `zero1` are tensors of zeros the launches store into. The theorems are in `Ops/GemvLemmas.lean`, proved in
`Ops/Internal/Gemv.lean`: over `ℝ`, `gemvR` is NumLean's `tensorGemv` and `dotR` is NumLean's `tensorDot`
(`Lemmas.gemvR_eq_tensorGemv`, `Lemmas.dotR_eq_tensorDot`).

No theorem is kept here: the proofs the launches take are `Reduce.Lemmas.gemvN_independent` and
`Reduce.Lemmas.dotN_independent` (`Lib/ReduceNLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The rows of `A x`, row-major over `rows`, into `zero`: one launch, a group per row. -/
def gemvRows {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  (gemvLanesN8 (Layout.dims1 amap).length).run ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), ())) [rows.numel] zero
    (Reduce.Lemmas.gemvN_independent 8 _ _ _ _ _ rows.numel rows.numel)

/-- The fresh product `alpha * A x`, row-major over `rows`. -/
def gemvNewR {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  scalAll alpha (gemvRows A amap x xmap zero)

/-- **`y := alpha A x + beta y` through layouts of any rank**: what NumLean's `tensorGemv` takes. -/
def gemvR {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt beta (gemvNewR alpha A amap x xmap zero) y ymap hy

end

/-! ### The dot product -/

section

variable {q : Rank} {shape : Shape q}

/-- The normalised axes of the shape for the two layouts of a dot product. -/
def dotAxes {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : List (Nat × List Int) :=
  Axes.normOf shape.toList [Layout.strsZ xmap, Layout.strsZ ymap]

/-- The extents of the normalised axes of a dot product. -/
def dotDims {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : List Nat :=
  (dotAxes xmap ymap).map (·.1)

/-- The integers of `dotLanesN` for two layouts: the axes, then the layout of `x` and the layout of `y`. -/
def dotInts {n m : Nat} (xmap : Layout shape h(n)) (ymap : Layout shape h(m)) : Nat → Int :=
  Axes.axesInts (dotDims xmap ymap)
    (Layout.offZ xmap :: Axes.strides (dotAxes xmap ymap) 0 ++ Layout.offZ ymap :: Axes.strides (dotAxes xmap ymap) 1)

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The partial dot products of the entries of two layouts over `G` groups of `256` lanes, into `zero`. -/
def dotPartialsR (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero : R^[G]) : R^[G] :=
  (dotLanesN8 (dotDims xmap ymap).length).run
    ((shape.numel : Int), (((G * 2 ^ 8 : Nat) : Int), Env.ints (dotInts xmap ymap) _))
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [G] zero (Reduce.Lemmas.dotN_independent 8 _ _ _ _ _ _ G G)

/-- **The dot product of the entries of two layouts of any shape**: what NumLean's `tensorDot` takes. The partial
products of `G` groups, then their sum by one group. -/
def dotR (G : Nat) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (zero : R^[G]) (zero1 : R^[1]) : R^[1] :=
  sumPartials 1 (dotPartialsR G xs xmap ys ymap zero) zero1

end

end NumLean.KernelLang.Ops
