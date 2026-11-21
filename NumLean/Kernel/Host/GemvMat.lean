module

public import NumLean.Kernel.Host.Lib.GemvMat
public import NumLean.Kernel.Host.ReduceFast
public import NumLean.Kernel.Ops.GemvMat

/-!
# The matrix-vector product of a matrix through any layout, with compiled launches

The operations of `Ops/GemvMat.lean` with every launch replaced by the compiled launch, as `Host/ReduceFast.lean`
does for the operations of `Ops/ReduceChunk.lean`.

`Host.MatCodes R` is the compiled code of `gemvMatChunk4` and of `gemvMatSet4` at the scalar `R`, each in its two
builds (`Host/Lib/GemvMat.lean`): with the build for AVX-512, which the launch takes when the columns of the
matrix and the vector have the stride `1` (consecutive memory: vector loads), and without it, which the launch
takes for other strides (the entries of a block are loaded one by one, which the build for AVX-512 does more
slowly, with gather instructions). `Host.matCodes32`, `Host.matCodes64` are the two values.

| `Ops/` | compiled form | launches for a matrix |
|---|---|---|
| `Ops.gemvRowsMat`, `Ops.gemvNewMat`, `Ops.gemvSetMat` | `Host.Ops.gemvRowsMat M`, `gemvNewMat M`, `gemvSetMat M` | 1 |
| `Ops.gemvRowsM` | `Host.Ops.gemvRowsM M L C` | 1 |
| `Ops.gemvNewM` | `Host.Ops.gemvNewM M L C` | 1 |
| `Ops.gemvM` | `Host.Ops.gemvM M L C` | 1 without `beta`, 2 with it |

`L : Host.LibCodes R` and `C : Host.ChunkCodes R` are the codes of `Host/Ops.lean` and `Host/ReduceFast.lean`:
with `beta` the product is added to `beta * y` through the layout of `y` by a kernel of the library, and for
shapes that are not a matrix (`rows` or `cols` of another rank than one axis) the operations launch
`gemvChunkN4`, scale the rows and store them through a layout as `Host.Ops.gemvNewC` and `Host.Ops.gemvC` do.

**For a matrix `x` is not gathered**, whatever its layout: the kernel reads it through its offset and stride.
**For other shapes `x` is not gathered when its layout is row-major from position `0`** (`Layout.plain`,
`Host.Ops.rowMajorBuf` of `Host/GemmFast.lean`); another layout of `x` is gathered first, as `Host.Ops.gemvRowsC`
does.

The launches run the C with 64-bit integers, from which the C compiler makes the `16` loads of a block of
consecutive entries vector loads (`Host.Code.run64`, `Host/GemmFast.lean`, after the straight-line test of the
launch). The launch of `gemvChunkN4` for other shapes is `Host.Family.run64`.

Each is equal to `Ops.gemvRowsC`, `Ops.gemvNewC`, `Ops.gemvC`, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.gemvRowsM_eq`, `gemvNewM_eq`, `gemvM_eq` in `Host/GemvMatLemmas.lean`). There are no theorems
here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

/-- **The compiled code of the rows of a matrix through any layout** at the scalar `R`: the kernel that
`Ops.gemvRowsMat` launches. -/
structure MatCodes (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The rows of `A x` from the offsets and strides of a matrix and a vector (`Ops.gemvRowsMat`). -/
  gemvMatChunk4 : Code gemvMatChunk4 R
  /-- The same kernel without the build for wider vectors. -/
  gemvMatChunk4N : Code gemvMatChunk4N R
  /-- `alpha * A x` stored through a layout, in one launch (`Ops.gemvNewMat`, `Ops.gemvSetMat`). -/
  gemvMatSet4 : Code gemvMatSet4 R
  /-- The same kernel without the build for wider vectors. -/
  gemvMatSet4N : Code gemvMatSet4N R

/-- **The compiled code of the rows of a matrix at `Float32`.** -/
def matCodes32 : MatCodes Float32 where
  gemvMatChunk4 := gemvMatChunk4.host32
  gemvMatChunk4N := gemvMatChunk4N.host32
  gemvMatSet4 := gemvMatSet4.host32
  gemvMatSet4N := gemvMatSet4N.host32

/-- **The compiled code of the rows of a matrix at `Float64`.** -/
def matCodes64 : MatCodes Float64 where
  gemvMatChunk4 := gemvMatChunk4.host64
  gemvMatChunk4N := gemvMatChunk4N.host64
  gemvMatSet4 := gemvMatSet4.host64
  gemvMatSet4N := gemvMatSet4N.host64

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

end

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- `Ops.gemvRowsMat` with the compiled launch: **the rows of `A x` for a matrix through any layout**, into
`zero`; `x` is read through its layout. The two branches launch the same kernel: the code with the build for
AVX-512 for consecutive memory, the code without it for other strides. -/
def gemvRowsMat (M : MatCodes R) {I K an xn : Nat} (A : R^[an]) (amap : Layout (.prod (.leaf I) (.leaf K)) h(an))
    (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) : R^[I] :=
  if Layout.matAC amap == 1 && Layout.vecS xmap == 1 then
    M.gemvMatChunk4.run64
      ((K : Int), Env.ints (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap)
        (Layout.vecS xmap)) 5)
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] zero
      (Reduce.Lemmas.gemvMatChunk_independent 4 _ _ _ _ I I)
  else
    M.gemvMatChunk4N.run64
      ((K : Int), Env.ints (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap) (Layout.offZ xmap)
        (Layout.vecS xmap)) 5)
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] zero
      (Reduce.Lemmas.gemvMatChunk_independent 4 _ _ _ _ I I)

/-- `Ops.gemvNewMat` with the compiled launch: **the fresh product `alpha * A x` of a matrix through any
layout**, into `zero`: one launch. The two branches launch the same kernel, as in `gemvRowsMat`. -/
def gemvNewMat (M : MatCodes R) {I K an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (zero : R^[I]) :
    R^[I] :=
  if Layout.matAC amap == 1 && Layout.vecS xmap == 1 then
    M.gemvMatSet4.run64
      (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap)
        (Layout.offZ xmap) (Layout.vecS xmap)) 0 1 alpha)
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] zero
      (Reduce.Lemmas.gemvMatSet_independent 4 _ _ 0 1 alpha _ _ I I fun g g' _ _ h => by omega)
  else
    M.gemvMatSet4N.run64
      (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap)
        (Layout.offZ xmap) (Layout.vecS xmap)) 0 1 alpha)
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] zero
      (Reduce.Lemmas.gemvMatSet_independent 4 _ _ 0 1 alpha _ _ I I fun g g' _ _ h => by omega)

/-- `Ops.gemvSetMat` with the compiled launch: **`y := alpha * A x` of a matrix through layouts**, the entries of
`y` outside the layout kept: one launch, into `y`. -/
def gemvSetMat (M : MatCodes R) {I K an xn yn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod (.leaf I) (.leaf K)) h(an)) (x : R^[xn]) (xmap : Layout (.leaf K) h(xn)) (y : R^[yn])
    (ymap : Layout (.leaf I) h(yn)) (hy : ymap.Injective) : R^[yn] :=
  if Layout.matAC amap == 1 && Layout.vecS xmap == 1 then
    M.gemvMatSet4.run64
      (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap)
        (Layout.offZ xmap) (Layout.vecS xmap)) (Layout.offZ ymap) (Layout.vecS ymap) alpha)
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] y
      (Reduce.Lemmas.gemvMatSet_independent 4 _ _ _ _ alpha _ _ I yn (Layout.Lemmas.vec_inj ymap hy))
  else
    M.gemvMatSet4N.run64
      (Reduce.paramsS (K : Int) (matF (Layout.offZ amap) (Layout.matAR amap) (Layout.matAC amap)
        (Layout.offZ xmap) (Layout.vecS xmap)) (Layout.offZ ymap) (Layout.vecS ymap) alpha)
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor x, ())) [I] y
      (Reduce.Lemmas.gemvMatSet_independent 4 _ _ _ _ alpha _ _ I yn (Layout.Lemmas.vec_inj ymap hy))

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The launch of `gemvChunkN4` on a vector given as a buffer `gx` that is read row-major: the tensor of `x`
itself or its gathered entries (`Host.Ops.rowMajorBuf`). The integers of the launch are computed once
(`Host.axesIntsArr`). -/
def gemvRowsCB (C : ChunkCodes R) {an : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (gx : AnyBuf R .real) (zero : R^[rows.numel]) : R^[rows.numel] :=
  let ax := Layout.axes1 amap
  let a := axesIntsArr (ax.map (·.1)) (Layout.offZ amap :: Axes.strides ax 0)
  C.gemvChunkN4.run64 (ax.map (·.1)).length ((cols.numel : Int), Env.ints (fun j => a.getD j 0) _)
    (AnyBuf.ofTensor A, (gx, ())) [rows.numel] zero
    (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ rows.numel rows.numel)

/-- `Ops.gemvRowsM` with the compiled launches: **the rows of `A x`, row-major over `rows`, into `zero`**. For a
matrix one launch of `gemvMatChunk4`; for other shapes one launch of `gemvChunkN4`, after a gather of `x` unless
its layout is row-major from position `0`. -/
def gemvRowsM (M : MatCodes R) (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    R^[rows.numel] :=
  match rr, rc, rows, cols, amap, xmap, zero with
  | .leaf, .leaf, .leaf _, .leaf _, amap, xmap, zero => gemvRowsMat M A amap x xmap zero
  | _, _, _, _, amap, xmap, zero => gemvRowsCB C A amap (rowMajorBuf L x xmap) zero

/-- `Ops.gemvNewM` with the compiled launches: **the fresh product `alpha * A x`, row-major over `rows`**. For a
matrix one launch (`gemvNewMat`); for other shapes the rows of `gemvChunkN4`, scaled. -/
def gemvNewM (M : MatCodes R) (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    R^[rows.numel] :=
  match rr, rc, rows, cols, amap, xmap, zero with
  | .leaf, .leaf, .leaf _, .leaf _, amap, xmap, zero => gemvNewMat M alpha A amap x xmap zero
  | _, _, _, _, amap, xmap, zero => scalAll L alpha (gemvRowsCB C A amap (rowMajorBuf L x xmap) zero)

/-- `Ops.gemvM` with the compiled launches: **`y := alpha A x + beta y` through layouts of any rank**. For a
matrix: without `beta` one launch (`gemvSetMat`), with `beta` two (`gemvNewMat`, then the fused addition to
`beta * y` through the layout of `y`). For other shapes the rows of `gemvChunkN4`, scaled and stored through the
layout of `y`. -/
def gemvM (M : MatCodes R) (L : LibCodes R) (C : ChunkCodes R) {an xn yn : Nat} (alpha : R) (beta : Option R)
    (A : R^[an]) (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) : R^[yn] :=
  match rr, rc, rows, cols, amap, xmap, ymap, hy, zero with
  | .leaf, .leaf, .leaf I, .leaf _, amap, xmap, ymap, hy, zero =>
    match beta with
    | none => gemvSetMat M alpha A amap x xmap y ymap hy
    | some β => scatterOpt (shape := .leaf I) L (some β) (gemvNewMat M alpha A amap x xmap zero) y ymap hy
  | _, _, _, _, amap, xmap, ymap, hy, zero =>
    scatterOpt L beta (scalAll L alpha (gemvRowsCB C A amap (rowMajorBuf L x xmap) zero)) y ymap hy

end Ops

end NumLean.KernelLang.Host
