module

public import NumLean.Kernel.Host.GemmFast
public import NumLean.Kernel.Host.Lib.ReduceChunk
public import NumLean.Kernel.Host.Ops
public import NumLean.Kernel.Ops.ReduceChunk

/-!
# The reductions in the order of the host, with compiled launches

The operations of `Ops/ReduceChunk.lean` with every launch replaced by the compiled launch, as `Host/Ops.lean`
does for the operations of `Ops/`.

`Host.ChunkCodes R` is the compiled code of the three kernels of `Lib/ReduceChunk.lean` at the scalar `R`
(`Host.chunkCodes32`, `Host.chunkCodes64` are the two values).

| `Ops/` | compiled form |
|---|---|
| `Ops.sumC` | `Host.Ops.sumC C` |
| `Ops.dotC` | `Host.Ops.dotC C` |
| `Ops.gemvRowsC`, `Ops.gemvNewC`, `Ops.gemvC` | `Host.Ops.gemvRowsC L C`, `gemvNewC L C`, `gemvC L C` |

The matrix-vector product also takes the codes `L : Host.LibCodes R` of `Host/Ops.lean`: it gathers `x`, scales
the rows and stores them through a layout with the kernels of the library.

**The launches run the C with 64-bit integers** (`Host.Family.run64`, over `Host.Code.run64` of
`Host/GemmFast.lean`), also when the integers of the launch fit 32 bits. From the text with 64-bit integers the C
compiler makes the `16` loads of a block of consecutive entries vector loads; in the text with 32-bit integers
the index arithmetic wraps at 32 bits, which hides that the entries are consecutive, and the loads stay scalar
(measured: the sum of `10^5` entries of `Float32` in 25 us against 2.5 us).

Each is equal to the operation it copies, through any instance of `KernelOps R`
(`Host.Ops.Lemmas.sumC_eq`, … in `Host/ReduceFastLemmas.lean`), so every theorem about the operation holds for it.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

/-- **The compiled code of the reductions for the host** at the scalar `R`: the kernels that the operations of
`Ops/ReduceChunk.lean` launch. -/
structure ChunkCodes (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The sum through a layout of `r` axes (`Ops.sumC`). -/
  sumChunkN4 : Family sumChunkN4 R
  /-- The dot product through two layouts of `r` axes (`Ops.dotC`). -/
  dotChunkN4 : Family dotChunkN4 R
  /-- The rows of a matrix-vector product through a layout of `r` axes (`Ops.gemvRowsC`). -/
  gemvChunkN4 : Family gemvChunkN4 R

/-- **The compiled code of the reductions for the host at `Float32`.** -/
def chunkCodes32 : ChunkCodes Float32 where
  sumChunkN4 := sumChunkN4.host32
  dotChunkN4 := dotChunkN4.host32
  gemvChunkN4 := gemvChunkN4.host32

/-- **The compiled code of the reductions for the host at `Float64`.** -/
def chunkCodes64 : ChunkCodes Float64 where
  sumChunkN4 := sumChunkN4.host64
  dotChunkN4 := dotChunkN4.host64
  gemvChunkN4 := gemvChunkN4.host64

/-- **The launch of the member `r` of a family, by the C with 64-bit integers**: `Kernel.run (fam r)`
(`Family.Lemmas.run64_eq_run`). The compiled code of the member if the table has it (`Host.Code.run64`), the
semantics otherwise. -/
@[inline] def Family.run64 {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {fam : Nat → Kernel} (F : Family fam R) (r : Nat)
    (params : Env R (fam r).sig.params) (ins : Ins R (fam r).sig.bufs) (gdims : List Nat) {m : Nat}
    (init : Tensor R (Fin m)) (h : (fam r).Independent params (Ins.views (fam r).sig.bufs ins) gdims m) :
    Tensor R (Fin m) :=
  match F r with
  | some c => c.run64 params ins gdims init h
  | none => Family.slow fam r params ins gdims init

namespace Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

section

variable {q : Rank} {shape : Shape q}

/-- `Ops.sumC` with the compiled launch: **the sum of the entries of a layout of any shape, in the order of the
host**. -/
def sumC (C : ChunkCodes R) {n : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (zero1 : R^[1]) : R^[1] :=
  C.sumChunkN4.run64 (Layout.dims1 xmap).length ((shape.numel : Int), Env.ints (Layout.ints1 xmap) _)
    (AnyBuf.ofTensor xs, ()) [1] zero1 (Reduce.Lemmas.sumChunkN_independent 4 _ _ _ _ 1 1)

/-- `Ops.dotC` with the compiled launch: **the dot product of the entries of two layouts of any shape, in the
order of the host**. -/
def dotC (C : ChunkCodes R) {n m : Nat} (xs : R^[n]) (xmap : Layout shape h(n)) (ys : R^[m])
    (ymap : Layout shape h(m)) (zero1 : R^[1]) : R^[1] :=
  C.dotChunkN4.run64 (dotDims xmap ymap).length ((shape.numel : Int), Env.ints (dotInts xmap ymap) _)
    (AnyBuf.ofTensor xs, (AnyBuf.ofTensor ys, ())) [1] zero1 (Reduce.Lemmas.dotChunkN_independent 4 _ _ _ _ _ 1 1)

end

variable {rr rc : Rank} {rows : Shape rr} {cols : Shape rc}

/-- The launch of `gemvRowsC` on the gathered vector `gx`. -/
def gemvRowsCG (C : ChunkCodes R) {an : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (gx : R^[cols.numel]) (zero : R^[rows.numel]) : R^[rows.numel] :=
  C.gemvChunkN4.run64 (Layout.dims1 amap).length ((cols.numel : Int), Env.ints (Layout.ints1 amap) _)
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor gx, ())) [rows.numel] zero
    (Reduce.Lemmas.gemvChunkN_independent 4 _ _ _ _ _ rows.numel rows.numel)

/-- `Ops.gemvRowsC` with the compiled launches: the rows of `A x`, row-major over `rows`, into `zero`. -/
def gemvRowsC (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (A : R^[an]) (amap : Layout (.prod rows cols) h(an))
    (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) : R^[rows.numel] :=
  gemvRowsCG C A amap (gather L x xmap) zero

/-- `Ops.gemvNewC` with the compiled launches: the fresh product `alpha * A x`, row-major over `rows`. -/
def gemvNewC (L : LibCodes R) (C : ChunkCodes R) {an xn : Nat} (alpha : R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (zero : R^[rows.numel]) :
    R^[rows.numel] :=
  scalAll L alpha (gemvRowsC L C A amap x xmap zero)

/-- `Ops.gemvC` with the compiled launches: **`y := alpha A x + beta y` through layouts of any rank, in the order
of the host**. -/
def gemvC (L : LibCodes R) (C : ChunkCodes R) {an xn yn : Nat} (alpha : R) (beta : Option R) (A : R^[an])
    (amap : Layout (.prod rows cols) h(an)) (x : R^[xn]) (xmap : Layout cols h(xn)) (y : R^[yn])
    (ymap : Layout rows h(yn)) (hy : ymap.Injective) (zero : R^[rows.numel]) : R^[yn] :=
  scatterOpt L beta (gemvNewC L C alpha A amap x xmap zero) y ymap hy

end Ops

end NumLean.KernelLang.Host
