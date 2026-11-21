module

public import NumLean.Kernel.Lib.ReduceChunkLemmas
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Reduce
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Run.Tensor

/-!
# The sum, the dot product and the matrix-vector product through layouts, in the order of the host

The operations of `Ops/Reduce.lean` and `Ops/Gemv.lean` with the kernels of `Lib/ReduceChunk.lean` (`16` lanes
over consecutive entries, one loop over the memory) in place of the kernels of `256` lanes per work-group that
walk the array with a large stride. The arguments are those of NumLean's `tensorSum`, `tensorDot`, `tensorGemv`
and `tensorGemvNew`.

* `sumC xs xmap zero1`: the sum of the entries of `xs` that the layout `xmap` selects, for any shape: **one
  launch** of `sumChunkN4` over one group, on the normalised axes of the shape (a contiguous layout of any rank
  is one axis with the stride `1`, which the kernel reads as consecutive memory);
* `dotC xs xmap ys ymap zero1`: the dot product of the entries of two layouts: one launch of `dotChunkN4` over one
  group, on the normalised axes of the shape for both layouts (`dotDims`, `dotInts` of `Ops/Gemv.lean`);
* `gemvRowsC A amap x xmap zero`: the rows of `A x`: one launch of `gemvChunkN4`, a group per row (`x` is
  gathered, as in `gemvRows`); `gemvNewC alpha A amap x xmap zero` (the fresh product `alpha * A x`) and
  `gemvC alpha beta A amap x xmap y ymap hy zero` (`y := alpha A x + beta y`) are `gemvNewR` and `gemvR` over it.

`zero1`, `zero` are tensors of zeros the launches store into. `sumR` and `dotR` take a number of groups and a
second tensor of zeros (their second launch adds the partial sums of the groups); `sumC` and `dotC` have neither.

The theorems are in `Ops/ReduceChunkLemmas.lean`, proved in `Ops/Internal/ReduceChunk.lean`: in every model the
result is the halving tree over `16` lane values (`Lemmas.getElem_sumC`, `getElem_dotC`, `getElem_gemvRowsC`), and
over `ℝ` the operations are NumLean's `tensorSum`, `tensorDot`, `tensorGemv`, `tensorGemvNew`
(`Lemmas.sumC_eq_tensorSum`, …). The rounding bounds are in `Ring/ReduceChunkLemmas.lean`.

No theorem is kept here: the proofs the launches take are `Reduce.Lemmas.sumChunkN_independent`,
`dotChunkN_independent`, `gemvChunkN_independent` (`Lib/ReduceChunkLemmas.lean`).
-/

@[expose] public section

namespace NumLean.KernelLang.Ops

open NumLean.Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

section

variable {q : Rank} {shape : Shape q}

/-- **The sum of the entries of a layout of any shape, in the order of the host**: what NumLean's `tensorSum`
takes. One launch over one group: `16` lanes over consecutive entries and their halving tree; the result is the
entry `0`. `zero1` is a tensor of zeros the launch stores into. -/
def sumC {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero1 : R^[1]) : R^[1] :=
  (sumChunkN4 (Layout.dims1 xmap).length).run ((shape.numel : Int), Env.ints (Layout.ints1 xmap) _)
    (AnyBuf.ofTensor xs, ()) [1] zero1 (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1)

/-- **The dot product of the entries of two layouts of any shape, in the order of the host**: what NumLean's
`tensorDot` takes. One launch over one group: `16` lanes over consecutive entries, every product added by one
fused multiply-add, and their halving tree; the result is the entry `0`. -/
def dotC {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m]) (ymap : Layout shape h(m))
    (zero1 : R^[1]) : R^[1] :=
  (dotChunkN4 (dotDims xmap ymap).length).run ((shape.numel : Int), Env.ints (dotInts xmap ymap) _)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] zero1 (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1)

end

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The rows of `A x`, row-major over `rows`, into `zero`, in the order of the host: one launch, a group per row,
`16` lanes over consecutive columns. -/
def gemvRowsC {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  (gemvChunkN4 (Layout.dims1 amap).length).run ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor (Layout.gather x xmap), ())) [rows.numel] zero
    (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ rows.numel rows.numel)

/-- The fresh product `alpha * A x`, row-major over `rows`, in the order of the host: what NumLean's
`tensorGemvNew` takes. -/
def gemvNewC {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  scalAll alpha (gemvRowsC A amap x xmap zero)

/-- **`y := alpha A x + beta y` through layouts of any rank, in the order of the host**: what NumLean's
`tensorGemv` takes. -/
def gemvC {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt beta (gemvNewC alpha A amap x xmap zero) y ymap hy

end NumLean.KernelLang.Ops
