module

public import NumLean.Kernel.Lib.ReduceChunk

/-!
# The rows of a matrix-vector product for a matrix through any layout, in the order of the host

`gemvChunkN lg r` (`Lib/ReduceChunk.lean`) finds the entry `(row g, column e)` of a matrix from its row-major
position `g * K + e` by the digits of that position on the `r` normalised axes of the layout: divisions per entry,
unless the layout is one axis with the stride `1`. And it reads `x` row-major, so `x` is gathered first.

For a matrix (one axis of rows, one of columns) the layout of `A` is an offset and two strides, and the layout of
`x` an offset and a stride:

```
   A[i, k]  is at  ao + i * ar + k * ac          x[k]  is at  xo + k * xs
```

`gemvMatChunk lg` is the kernel of the rows on these numbers: a group per row `g`, `L = 2 ^ lg` lanes over the
columns, the lane `v` adding the products `A[ao + g * ar + e * ac] * x[xo + e * xs]` for the columns
`e = v, v + L, …` below `K`, each by one fused multiply-add, from `0`; then the step for the block that is not
whole, the halving tree and the store of the row at `part[g]`: the program `Reduce.chunkBody`, with the per-term
operation and the order of `gemvChunkN`. No division, and `x` is read where it is.

**Consecutive memory is read as such.** As in `gemvChunkN` the loop over the whole blocks is there twice: a loop
whose step reads `A[ao + g * ar + e]` and `x[xo + e]`, which runs all the whole blocks when `ac = 1` and `xs = 1`
and none otherwise (`Reduce.loopF`), followed by the general loop, which runs the blocks the first did not
(`Reduce.loopG`). Exactly one of the two runs. A block of the first loop is `L` consecutive entries of a row of
`A` and of `x`, which a C compiler loads as vectors.

* `Reduce.matLane A x K L ao ar ac xo xs row v`: the value of the lane `v` of the row `row`;
* `gemvMatChunk lg`, and `gemvMatChunk4` with `L = 16`, which `Ops.gemvRowsByChunksMat` (`Ops/Gemv.lean`) launches;
  `gemvMatChunk4N` is the same kernel under a second name, for a second compiled code.

Parameters: `K`, then `ao`, `ar`, `ac`, `xo`, `xs`. Buffers: `A`, `x`. The theorems are in
`Lib/GemvMatLemmas.lean`. There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Reduce

/-- The position `ao + g * ar + e * ac` of the entry `(row g, column e)` of a matrix: of the five integers of
`gemvMatChunk`, `ao`, `ar`, `ac` are the first three; `g` is the group. -/
def matPosA {S : Sig} {Γ : List Ty} (lift : Var (List.replicate 5 Ty.int) .int → Var S.params .int)
    (e : Expr S Γ .int) : Expr S Γ .int :=
  .ibin .add
    (.ibin .add (.param (lift (ivar 5 0 (by omega)))) (.ibin .mul (.gaxis 1 0) (.param (lift (ivar 5 1 (by omega))))))
    (.ibin .mul e (.param (lift (ivar 5 2 (by omega)))))

/-- The position `xo + e * xs` of the entry `e` of the vector: `xo`, `xs` are the last two of the five integers
of `gemvMatChunk`. -/
def matPosX {S : Sig} {Γ : List Ty} (lift : Var (List.replicate 5 Ty.int) .int → Var S.params .int)
    (e : Expr S Γ .int) : Expr S Γ .int :=
  .ibin .add (.param (lift (ivar 5 3 (by omega)))) (.ibin .mul e (.param (lift (ivar 5 4 (by omega)))))

/-- The position `ao + g * ar + e` of the entry `(row g, column e)` of a matrix whose columns have the stride
`1`. -/
def matUnitA {S : Sig} {Γ : List Ty} (lift : Var (List.replicate 5 Ty.int) .int → Var S.params .int)
    (e : Expr S Γ .int) : Expr S Γ .int :=
  .ibin .add
    (.ibin .add (.param (lift (ivar 5 0 (by omega)))) (.ibin .mul (.gaxis 1 0) (.param (lift (ivar 5 1 (by omega))))))
    e

/-- The position `xo + e` of the entry `e` of a vector with the stride `1`. -/
def matUnitX {S : Sig} {Γ : List Ty} (lift : Var (List.replicate 5 Ty.int) .int → Var S.params .int)
    (e : Expr S Γ .int) : Expr S Γ .int :=
  .ibin .add (.param (lift (ivar 5 3 (by omega)))) e

/-- The update of a row of the matrix-vector product of a matrix, the general form:
`acc := fma(A[ao + g * ar + e * ac], x[xo + e * xs], acc)` for the column `e`. `A`, `x` are the buffers of the
kernel; its parameters are any list `ps` in which `lift` finds the five integers. -/
def matGen {d : Nat} {ps : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int →
      Var (wsig (sigU ps [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (Lib.fma.call
    (Expr.load (.there .here) (matPosA lift e), Expr.load (.there (.there .here)) (matPosX lift e),
      Expr.var .here, PUnit.unit))

/-- The update of a row for strides `ac = 1` and `xs = 1`: `acc := fma(A[ao + g * ar + e], x[xo + e], acc)`. -/
def matFast {d : Nat} {ps : List Ty}
    (lift : Var (List.replicate 5 Ty.int) .int →
      Var (wsig (sigU ps [.real, .real]) [Ty.real] d).params .int)
    (e : Expr (wsig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] .int) :
    Stmt (wsig (sigU ps [.real, .real]) [Ty.real] d) [.real, .int, .int] :=
  .assign .here (Lib.fma.call
    (Expr.load (.there .here) (matUnitA lift e), Expr.load (.there (.there .here)) (matUnitX lift e),
      Expr.var .here, PUnit.unit))

/-- The condition "the columns of the matrix and the vector have the stride `1`": `ac = 1` and `xs = 1`. -/
def matUnit {S : Sig} {Γ : List Ty} (lift : Var (List.replicate 5 Ty.int) .int → Var S.params .int) :
    Expr S Γ .bool :=
  .and (unitStride 5 1 (by omega) lift) (unitStride 5 3 (by omega) lift)

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The lane `v` of the row `row` of a matrix-vector product of a matrix through a layout**: the products
`A[ao + row * ar + e * ac] * x[xo + e * xs]` for the columns `e = v, v + L, …` below `K`, each added by one fused
multiply-add, from `0`. It is `Reduce.rowLane` when the positions are those of a layout of `A` and `x` is
row-major (`Reduce.Lemmas.matLane_eq_rowLane`). -/
def matLane (A x : BufView R .real) (K L ao ar ac xo xs row v : Int) : R :=
  forLoop 0 (laneCount K L v)
    (fun i acc => ROps.fma (A.read (ao + row * ar + (v + i * L) * ac)) (x.read (xo + (v + i * L) * xs)) acc) 0

end Reduce

/-- **The rows of a matrix-vector product of a matrix through any layout, by `2 ^ lg` lanes over the columns**:
the group `g` is the row `g`, and its work item `v` adds the products `A[ao + g * ar + e * ac] * x[xo + e * xs]`
for the columns `e = v, v + L, …` below `K`, each by one fused multiply-add, from `0`; the halving tree adds the
lanes and the group stores the row at `part[g]`. Parameters: `K`, `ao`, `ar`, `ac`, `xo`, `xs`. Buffers: `A`,
`x`. -/
def gemvMatChunk (lg : Nat) : Kernel where
  sig := { params := Reduce.psC 5, bufs := [.real, .real], outs := [.real] }
  shared := [.real]
  ssize := [2 ^ lg]
  laxes := [2 ^ lg]
  body := Reduce.chunkBody lg (Reduce.psC 5) [.real, .real]
    (Reduce.loopF 1 (fun _ => Reduce.matUnit Reduce.liftCU) (.param .here) (2 ^ lg))
    (Reduce.matFast Reduce.liftC1 (Reduce.entry1 lg _ _))
    (Reduce.loopG 1 (fun _ => Reduce.matUnit Reduce.liftCU) (.param .here) (2 ^ lg))
    (Reduce.matGen Reduce.liftC1 (Reduce.entry1 lg _ _))
    (Reduce.tailCond lg _ _) (Reduce.matGen Reduce.liftC0 (Reduce.entry0 lg _ _))

/-- The rows of a matrix-vector product of a matrix through any layout by `16` lanes over the columns. -/
def gemvMatChunk4 : Kernel := gemvMatChunk 4

/-- `gemvMatChunk4` again, as a second constant: the same kernel, to be compiled a second way
(`Host/Lib/GemvMat.lean`). -/
def gemvMatChunk4N : Kernel := gemvMatChunk 4

end NumLean.KernelLang
