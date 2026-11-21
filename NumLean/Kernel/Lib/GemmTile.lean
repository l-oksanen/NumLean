module

public import NumLean.Kernel.Lib.Fma
public import NumLean.Kernel.Notation.Kernel
public import NumLean.Kernel.Run.ElemKernel

/-!
# The matrix product for a CPU: a tile of the result per work item

Per-element kernels (no shared memory, one work item per group), written for one core of a CPU, where a work item
is an iteration of a loop and its small-array locals are registers:

* `gemmTile tm tn`: the work item `(gy, gx)` of a launch over the grid of tiles computes a `tm x tn` tile of
  `C = A B` as its output element `real[tm, tn]`. Every entry is the terms `A[i, k] * B[k, j]` added in the order
  of `k`, from `0`, each by one fused multiply-add (the fold `Update.fmaSum`, which is the fold of `Gemm.entry`
  and of `gemmBatch`); the `tm tn` sums of a work item are independent chains, which a compiler computes side by
  side.
  **The tiles at the end overlap their neighbours**: the tile `(gy, gx)` starts at the row `min (gy tm) (I - tm)`
  and the column `min (gx tn) (J - tn)`.

  ```
  J = 10, tn = 4:   columns  0 1 2 3 4 5 6 7 8 9
  tile 0                     x x x x
  tile 1                             x x x x
  tile 2 (moved inward)                  x x x x      the columns 6, 7 are computed twice: the same fold
  ```

  So for `I ≥ tm` and `J ≥ tn` every load is inside its buffer for every extent (nothing is tested and nothing is
  padded). A tile is the output element of its work item, so no two work items store to one location: the launch
  is independent as every per-element launch is (`ElemKernel.Lemmas.independent_toKernel`), and the entries
  computed twice sit in two tiles.
* `untile tm tn`, `untileA tm tn`: the row-major matrix from the scalars of the tiles: the entry `(i, j)` is read
  from the tile `(i / tm, j / tn)` at its position in that tile (`untileA`: times a factor).
* `gemmEntry`, `gemmEntryA`: one entry per work item, for the matrices smaller than a tile.
* `Gemm.tiled`, `Gemm.entries`: the launches on flat row-major operands.

`gemmTile.start` is the specification side. The theorems are in `Lib/GemmTileLemmas.lean`, proved in
`Lib/Internal/GemmTile.lean`. The launches on NumLean's layouts with compiled code are in
`Kernel/Host/GemmFast.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **The tile `(gy, gx)` of the product** of the `I x K` matrix `A` and the `K x J` matrix `B` (row-major, flat):
`tm x tn` entries, from the row `min (gy tm) (I - tm)` and the column `min (gx tn) (J - tn)`. For `I ≥ tm` and
`J ≥ tn`. -/
def gemmTile (tm tn : Nat) : ElemKernel (.mat tm tn) :=
  kernel% (I J K : int) [A, B] : real[tm, tn] @[gy < _GY, gx < _GX] =>
    let row0 := min(gy * ↑(tm), I - ↑(tm))
    let col0 := min(gx * ↑(tn), J - ↑(tn))
    let mut acc : real[tm, tn] := mat% _m in [0:tm], _n in [0:tn] => 0
    for k in [0:K] do
      acc := mat% m in [0:tm], n in [0:tn] => fma(A[(row0 + m) * K + k], B[k * J + (col0 + n)], acc[m, n])
    return acc

/-- The entry `(i, j)` of the `I x J` matrix whose `tm x tn` tiles are the elements of `T` (the scalars of the
tiles over a grid with `GX` columns of tiles, the tiles placed as in `gemmTile`). -/
def untile (tm tn : Nat) : ElemKernel .real :=
  kernel% (GX : int) [T] @[i < I, j < J] =>
    let gy := i / ↑(tm)
    let gx := j / ↑(tn)
    let row0 := min(gy * ↑(tm), I - ↑(tm))
    let col0 := min(gx * ↑(tn), J - ↑(tn))
    return T[((gy * GX + gx) * ↑(tm) + (i - row0)) * ↑(tn) + (j - col0)]

/-- `untile` with a factor: the entry `(i, j)` is `alpha` times the entry of the tiles. -/
def untileA (tm tn : Nat) : ElemKernel .real :=
  kernel% (GX : int) (alpha : real) [T] @[i < I, j < J] =>
    let gy := i / ↑(tm)
    let gx := j / ↑(tn)
    let row0 := min(gy * ↑(tm), I - ↑(tm))
    let col0 := min(gx * ↑(tn), J - ↑(tn))
    return alpha * T[((gy * GX + gx) * ↑(tm) + (i - row0)) * ↑(tn) + (j - col0)]

/-- The entry `(i, j)` of the product: the terms added in the order of `k`, each by one fused multiply-add. -/
def gemmEntry : ElemKernel .real :=
  kernel% (K : int) [A, B] @[i < _I, j < J] =>
    let mut acc : real := 0
    for k in [0:K] do
      acc := fma(A[i * K + k], B[k * J + j], acc)
    return acc

/-- `gemmEntry` with a factor: `alpha` times the entry `(i, j)` of the product. -/
def gemmEntryA : ElemKernel .real :=
  kernel% (K : int) (alpha : real) [A, B] @[i < _I, j < J] =>
    let mut acc : real := 0
    for k in [0:K] do
      acc := fma(A[i * K + k], B[k * J + j], acc)
    return alpha * acc

/-- The first row (or column) of the tile number `a` of tiles of `t` along an axis of extent `ext`: `a t`, or
`ext - t` for the last tile, which overlaps the one before it. The specification side of `gemmTile`. -/
def gemmTile.start (ext t a : Nat) : Int :=
  if (ext : Int) - (t : Int) < (a : Int) * (t : Int) then (ext : Int) - (t : Int) else (a : Int) * (t : Int)

/-! ### The tiles that the host compiles

Closed instances of `gemmTile` and `untileA`, for `@[kernel_extern]` (`Host/Lib/GemmTile.lean`). A tile is as many
sums as a CPU keeps in registers: `8 x 48` scalars of `Float32` are 24 vectors of 512 bits, of the 32 registers;
`6 x 16` are 12 vectors of 256 bits, of the 16. -/

/-- Tiles of `8 x 48`: `Float32` in 512-bit vectors (three vectors a row). -/
def gemmTile8x48 : ElemKernel (.mat 8 48) := gemmTile 8 48
/-- Tiles of `4 x 16`: `Float32` in 512-bit vectors, for the matrices without room for `8 x 48`. -/
def gemmTile4x16 : ElemKernel (.mat 4 16) := gemmTile 4 16
/-- Tiles of `6 x 16`: `Float32` in 256-bit vectors. -/
def gemmTile6x16 : ElemKernel (.mat 6 16) := gemmTile 6 16
/-- Tiles of `8 x 24`: `Float64` in 512-bit vectors (three vectors a row). -/
def gemmTile8x24 : ElemKernel (.mat 8 24) := gemmTile 8 24
/-- Tiles of `4 x 8`: `Float64` in 512-bit vectors, for the matrices without room for `8 x 24`. -/
def gemmTile4x8 : ElemKernel (.mat 4 8) := gemmTile 4 8
/-- Tiles of `6 x 8`: `Float64` in 256-bit vectors. -/
def gemmTile6x8 : ElemKernel (.mat 6 8) := gemmTile 6 8

/-- `untileA` for tiles of `8 x 48`. -/
def untileA8x48 : ElemKernel .real := untileA 8 48
/-- `untileA` for tiles of `4 x 16`. -/
def untileA4x16 : ElemKernel .real := untileA 4 16
/-- `untileA` for tiles of `6 x 16`. -/
def untileA6x16 : ElemKernel .real := untileA 6 16
/-- `untileA` for tiles of `8 x 24`. -/
def untileA8x24 : ElemKernel .real := untileA 8 24
/-- `untileA` for tiles of `4 x 8`. -/
def untileA4x8 : ElemKernel .real := untileA 4 8
/-- `untileA` for tiles of `6 x 8`. -/
def untileA6x8 : ElemKernel .real := untileA 6 8

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- The scalars of the tiles of the product of two row-major matrices given flat: one launch of `gemmTile` over
the grid of `⌈I / tm⌉ x ⌈J / tn⌉` tiles; the tile `(gy, gx)` is the `tm tn` scalars from the position
`(gy ⌈J / tn⌉ + gx) tm tn`, row-major. -/
def Gemm.tiles (tm tn I J K : Nat) {an bn : Nat} (A : Tensor R (Fin an)) (B : Tensor R (Fin bn)) :
    Tensor R (Fin (axesSize [(I + tm - 1) / tm, (J + tn - 1) / tn] * (tm * tn))) :=
  (gemmTile tm tn).runFlat ((I : Int), ((J : Int), ((K : Int), ()))) (AnyBuf.ofTensor A, (AnyBuf.ofTensor B, ()))
    [(I + tm - 1) / tm, (J + tn - 1) / tn]

/-- **`alpha` times the product of two row-major matrices given flat, by tiles of `tm x tn`**: `A` is `I x K`, `B`
is `K x J`. Two launches: the tiles (`gemmTile`), then the matrix read from them (`untileA`). For `tm ≤ I` and
`tn ≤ J`; its entries are `Gemm.Lemmas.getElem_tiled`. -/
def Gemm.tiled (tm tn I J K : Nat) (alpha : R) {an bn : Nat} (A : Tensor R (Fin an)) (B : Tensor R (Fin bn)) :
    Tensor R (Fin I × Fin J) :=
  (untileA tm tn).run ((((J + tn - 1) / tn : Nat) : Int), (alpha, ()))
    (AnyBuf.ofTensor (Gemm.tiles tm tn I J K A B), ()) (Fin I × Fin J)

/-- **`alpha` times the product of two row-major matrices given flat, one entry per work item**: for the matrices
smaller than a tile. Its entries are `Gemm.Lemmas.getElem_entries`. -/
def Gemm.entries (I J K : Nat) (alpha : R) {an bn : Nat} (A : Tensor R (Fin an)) (B : Tensor R (Fin bn)) :
    Tensor R (Fin I × Fin J) :=
  gemmEntryA.run ((K : Int), (alpha, ())) (AnyBuf.ofTensor A, (AnyBuf.ofTensor B, ())) (Fin I × Fin J)

end

end NumLean.KernelLang
