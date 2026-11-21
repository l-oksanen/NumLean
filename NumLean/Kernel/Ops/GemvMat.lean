module

public import NumLean.Kernel.Lib.GemvMatLemmas
public import NumLean.Kernel.Ops.ReduceChunk

/-!
# The matrix-vector product of a matrix through any layout: one launch for the rows, no gather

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

* `Layout.matAR amap`, `Layout.matAC amap`: the strides of the rows and of the columns of the layout of a matrix;
  `Layout.vecS xmap`: the stride of the layout of a vector; `Ops.matF`: the five integers of a launch;
* `Ops.gemvRowsMat A amap x xmap zero`: the rows of `A x` for a matrix: one launch of `gemvMatChunk4`;
* `Ops.gemvRowsM A amap x xmap zero`: the arguments of `Ops.gemvRowsC`, for shapes of any rank: `gemvRowsMat`
  when `rows` and `cols` are one axis each, `Ops.gemvRowsC` otherwise;
* `Ops.gemvNewM`, `Ops.gemvM`: the fresh product `alpha * A x` and `y := alpha A x + beta y` over it, as
  `Ops.gemvNewC` and `Ops.gemvC` are over `Ops.gemvRowsC`.

**They are the same tensors** as `Ops.gemvRowsC`, `Ops.gemvNewC`, `Ops.gemvC`, in every model
(`Ops.Lemmas.gemvRowsM_eq`, `gemvNewM_eq`, `gemvM_eq`, `Ops/GemvMatLemmas.lean`): bit for bit on floats.

No theorem is kept here: the proof the launch takes is `Reduce.Lemmas.gemvMatChunk_independent`.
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

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- **The rows of `A x`, row-major over `rows`, into `zero`**: for a matrix (`rows` and `cols` one axis each) one
launch of `gemvMatChunk4` on the strides of the layouts, without a gather of `x`; `Ops.gemvRowsC` for other
shapes. The same tensor as `Ops.gemvRowsC` (`Ops.Lemmas.gemvRowsM_eq`). -/
def gemvRowsM {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  match rr, rc, rows, cols, amap, xmap, zero with
  | .leaf, .leaf, .leaf _, .leaf _, amap, xmap, zero => gemvRowsMat A amap x xmap zero
  | _, _, _, _, amap, xmap, zero => gemvRowsC A amap x xmap zero

/-- The fresh product `alpha * A x`, row-major over `rows`: what NumLean's `tensorGemvNew` takes. `Ops.gemvNewC`
over `gemvRowsM`; the same tensor (`Ops.Lemmas.gemvNewM_eq`). -/
def gemvNewM {an xn : Nat} (alpha : R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn])
    (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  scalAll alpha (gemvRowsM A amap x xmap zero)

/-- **`y := alpha A x + beta y` through layouts of any rank**: what NumLean's `tensorGemv` takes. `Ops.gemvC`
over `gemvRowsM`; the same tensor (`Ops.Lemmas.gemvM_eq`). -/
def gemvM {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn]) (ymap : Layout rows h(yn)) (hy : ymap.Injective)
    (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt beta (gemvNewM alpha A amap x xmap zero) y ymap hy

end Ops

end NumLean.KernelLang
