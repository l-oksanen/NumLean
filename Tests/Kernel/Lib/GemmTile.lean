module

public import NumLean.Kernel.Lib.GemmTileLemmas
public meta import NumLean.Kernel.Lib.GemmTileLemmas
public import NumLean.Kernel.Lib.GemmTileRun
public meta import NumLean.Kernel.Lib.GemmTileRun
public import NumLean.Kernel.Machine.Bound
public meta import NumLean.Kernel.Machine.Bound
public import NumLean.Kernel.Machine.InBounds
public meta import NumLean.Kernel.Machine.InBounds
public import NumLean.Scalar.Float32
public meta import NumLean.Scalar.Float32
public import NumLean.Scalar.Float64
public meta import NumLean.Scalar.Float64

/-!
# The matrix product by tiles: the integers and the bounds of real launches, and its entries

By evaluation (`#guard`), on the kernels of `NumLean/Kernel/Lib/GemmTile.lean` and on the launches that
`Gemm.tiledC`, `Gemm.tiles`, `Gemm.tiled` and `Gemm.entries` perform, written as these definitions write them:

* **`Kernel.bound`** exists for every compiled kernel, and **`Kernel.launchWidth`** of real launches is 32 bits
  (64 bits for a `K` beyond 32 bits);
* **`Kernel.boundsWhen k true`** exists for `gemmTileC`, `gemmTile`, `untileA` and `gemmEntryA`;
* **`Kernel.launchInBounds`** (lazy guards) **accepts the real launches of `gemmTileC`** (the kernel the host
  runs: its loads and its stores into the product) **and of `gemmTile`**, for extents that are multiples of the
  tile and that are not (overlapping end tiles), one tile exactly, `1 x n` tiles, `K = 0`, and of `gemmEntryA`;
  it is not vacuous: a matrix without room for a tile, an operand with too few entries and an output that is too
  small are refused;
* **it refuses the launches of `untileA` and `untile`** (so their compiled code keeps its bounds tests). The load
  refused is the one load of the kernel, `T[((gy * GX + gx) * tm + (i - row0)) * tn + (j - col0)]` with
  `gy = i / tm` and `row0 = min (gy * tm) (I - tm)`: the analysis bounds the quotient `i / tm` by `i` and the
  difference `i - row0` by `i`, so it cannot see that the position is inside the tile;
* **the entries**: `Gemm.tiledC`, `Gemm.tiled` (overlapping tiles included) and `Gemm.entries`, run by the
  interpreter on small integers at `Float64`, are the sums of the products, entry by entry.

That the entries are the fused fold in every model are the theorems `Gemm.Lemmas.getElem_tiledC` and
`Gemm.Lemmas.getElem_tiled` (`NumLean/Kernel/Lib/GemmTileLemmas.lean`); the compiled code is tested in `Tests/Kernel/Host/GemmTile.lean`.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.LibGemmTile

open NumLean NumLean.Tensor NumLean.KernelLang

/-- A tensor of `n` zeros. -/
def zeros (n : Nat) : Float32^[n] := Tensor.ofFn fun _ => 0

/-- The test of the launch of `Gemm.tiles tm tn I J K A B` with operands of `an` and `bn` entries into an output
of `on` tiles. -/
def tilesOK (tm tn I J K an bn on : Nat) : Bool :=
  (gemmTile tm tn).toKernel.launchInBounds ((I : Int), ((J : Int), ((K : Int), ())))
    (AnyBuf.ofTensor (zeros an), (AnyBuf.ofTensor (zeros bn), ())) [(I + tm - 1) / tm, (J + tn - 1) / tn] [on] true

/-- The test of the real launch of `Gemm.tiles`: operands of `I K` and `K J` entries, one output element per
tile. -/
def tilesReal (tm tn I J K : Nat) : Bool :=
  tilesOK tm tn I J K (I * K) (K * J) (((I + tm - 1) / tm) * ((J + tn - 1) / tn))

/-- The test of the launch of `Gemm.tiledC tm tn I J K alpha A B` with operands of `an` and `bn` entries into an
output of `on` scalars. -/
def tiledCOK (tm tn I J K an bn on : Nat) : Bool :=
  (gemmTileC tm tn).launchInBounds ((I : Int), ((J : Int), ((K : Int), ((1 : Float32), ()))))
    (AnyBuf.ofTensor (zeros an), (AnyBuf.ofTensor (zeros bn), ())) [(J + tn - 1) / tn, (I + tm - 1) / tm] [on] true

/-- The test of the real launch of `Gemm.tiledC`: operands of `I K` and `K J` entries, a product of `I J`. -/
def tiledCReal (tm tn I J K : Nat) : Bool := tiledCOK tm tn I J K (I * K) (K * J) (I * J)

/-- The integers of the real launch of `Gemm.tiledC`. -/
def tiledCWidth (tm tn I J K an bn : Nat) : Option IntW :=
  (gemmTileC tm tn).launchWidth ((I : Int), ((J : Int), ((K : Int), ((1 : Float32), ()))))
    (AnyBuf.ofTensor (zeros an), (AnyBuf.ofTensor (zeros bn), ())) [(J + tn - 1) / tn, (I + tm - 1) / tm] [I * J]

/-- The test of the launch of `untileA tm tn` that `Gemm.tiled` performs. -/
def untileOK (tm tn I J : Nat) : Bool :=
  (untileA tm tn).toKernel.launchInBounds ((((J + tn - 1) / tn : Nat) : Int), ((1 : Float32), ()))
    (AnyBuf.ofTensor (zeros (((I + tm - 1) / tm) * ((J + tn - 1) / tn) * (tm * tn))), ()) [I, J] [I * J] true

/-- The test of the launch of `gemmEntryA` that `Gemm.entries` performs. -/
def entriesOK (I J K : Nat) : Bool :=
  gemmEntryA.toKernel.launchInBounds ((K : Int), ((1 : Float32), ()))
    (AnyBuf.ofTensor (zeros (I * K)), (AnyBuf.ofTensor (zeros (K * J)), ())) [I, J] [I * J] true

/-- The integers of the real launch of `Gemm.tiles`. -/
def tilesWidth (tm tn I J K an bn : Nat) : Option IntW :=
  (gemmTile tm tn).toKernel.launchWidth ((I : Int), ((J : Int), ((K : Int), ())))
    (AnyBuf.ofTensor (zeros an), (AnyBuf.ofTensor (zeros bn), ())) [(I + tm - 1) / tm, (J + tn - 1) / tn]
    [((I + tm - 1) / tm) * ((J + tn - 1) / tn)]

/-! ### The integers -/

#guard gemmTileC8x48.bound.isSome
#guard gemmTileC4x16.bound.isSome
#guard gemmTileC6x16.bound.isSome
#guard gemmTileC8x24.bound.isSome
#guard gemmTileC4x8.bound.isSome
#guard gemmTileC6x8.bound.isSome
#guard (gemmTile 8 48).toKernel.bound.isSome
#guard (gemmTile 6 8).toKernel.bound.isSome
#guard (untileA 8 48).toKernel.bound.isSome
#guard (untile 4 16).toKernel.bound.isSome
#guard gemmEntry.toKernel.bound.isSome
#guard gemmEntryA.toKernel.bound.isSome

#guard tiledCWidth 8 48 100 100 100 10000 10000 = some .i32
#guard tiledCWidth 6 16 7 23 5 35 115 = some .i32
#guard tiledCWidth 4 8 1000 1000 1000 1000000 1000000 = some .i32
#guard tiledCWidth 8 48 100 100 (2 ^ 33) 0 0 = some .i64
#guard tilesWidth 8 48 100 100 100 10000 10000 = some .i32
#guard tilesWidth 6 16 7 23 5 35 115 = some .i32
#guard tilesWidth 4 8 1000 1000 1000 1000000 1000000 = some .i32
-- a number of terms beyond 32 bits (the operands are then too short: the width does not ask)
#guard tilesWidth 8 48 100 100 (2 ^ 33) 0 0 = some .i64

/-! ### In bounds -/

#guard (gemmTileC 8 48).boundsWhen true |>.isSome
#guard (gemmTileC 6 16).boundsWhen true |>.isSome
#guard (gemmTile 8 48).toKernel.boundsWhen true |>.isSome
#guard (gemmTile 6 16).toKernel.boundsWhen true |>.isSome
#guard (untileA 8 48).toKernel.boundsWhen true |>.isSome
#guard gemmEntryA.toKernel.boundsWhen true |>.isSome

-- `gemmTileC`: one tile exactly, multiples, no multiples (overlapping end tiles), one row or column more,
-- `K = 0`, `K = 1`
#guard tiledCReal 8 48 8 48 5
#guard tiledCReal 8 48 16 144 7
#guard tiledCReal 8 48 9 49 7
#guard tiledCReal 8 48 19 101 13
#guard tiledCReal 8 48 1000 1000 1000
#guard tiledCReal 8 48 23 95 0
#guard tiledCReal 8 48 8 2000 1
#guard tiledCReal 4 16 4 16 3
#guard tiledCReal 4 16 7 17 3
#guard tiledCReal 4 16 64 64 64
#guard tiledCReal 6 16 6 16 5
#guard tiledCReal 6 16 67 23 11
#guard tiledCReal 8 24 13 31 40
#guard tiledCReal 4 8 5 9 2
#guard tiledCReal 6 8 288 288 288
#guard tiledCReal 1 16 1 53 9
#guard tiledCReal 4 1 53 1 9
-- not vacuous: a matrix without room for a tile, operands with too few entries, a product that is too small
#guard !tiledCReal 8 48 7 48 5
#guard !tiledCReal 8 48 8 47 5
#guard !tiledCOK 8 48 16 96 5 (16 * 5 - 1) (5 * 96) (16 * 96)
#guard !tiledCOK 8 48 16 96 5 (16 * 5) (5 * 96 - 1) (16 * 96)
#guard !tiledCOK 8 48 16 96 5 (16 * 5) (5 * 96) (16 * 96 - 1)
#guard tiledCOK 8 48 16 96 5 (16 * 5) (5 * 96) (16 * 96)

-- `gemmTile`: the same launches
#guard tilesReal 8 48 8 48 5
#guard tilesReal 8 48 16 144 7
#guard tilesReal 8 48 9 49 7
#guard tilesReal 8 48 19 101 13
#guard tilesReal 8 48 1000 1000 1000
#guard tilesReal 8 48 23 95 0
#guard tilesReal 8 48 8 2000 1
#guard tilesReal 4 16 4 16 3
#guard tilesReal 4 16 7 17 3
#guard tilesReal 4 16 64 64 64
#guard tilesReal 6 16 6 16 5
#guard tilesReal 6 16 67 23 11
#guard tilesReal 8 24 13 31 40
#guard tilesReal 4 8 5 9 2
#guard tilesReal 6 8 288 288 288
-- tiles of one row and of one column
#guard tilesReal 1 16 1 53 9
#guard tilesReal 4 1 53 1 9

-- not vacuous: a matrix without room for a tile, operands with too few entries, an output with too few tiles
#guard !tilesReal 8 48 7 48 5
#guard !tilesReal 8 48 8 47 5
#guard !tilesOK 8 48 16 96 5 (16 * 5 - 1) (5 * 96) 4
#guard !tilesOK 8 48 16 96 5 (16 * 5) (5 * 96 - 1) 4
#guard !tilesOK 8 48 16 96 5 (16 * 5) (5 * 96) 3
#guard tilesOK 8 48 16 96 5 (16 * 5) (5 * 96) 4

#guard entriesOK 3 5 4
#guard entriesOK 1 1 1
#guard entriesOK 5 3 0
#guard entriesOK 100 100 100

-- `untileA`: the launch is refused (the position in the tile of a quotient is not bounded by the analysis), so
-- its compiled code runs with its bounds tests
#guard !untileOK 8 48 8 48
#guard !untileOK 8 48 19 101
#guard !untileOK 4 16 64 64

/-! ### The entries -/

/-- The sum of the products, in plain Lean. -/
def entryRef (J K : Nat) (A B : Nat → Float64) (i j : Nat) : Float64 :=
  (List.range K).foldl (fun acc k => acc + A (i * K + k) * B (k * J + j)) 0

/-- Every entry of `Gemm.tiledC`, of `Gemm.tiled` and of `Gemm.entries` is `alpha` times the sum of the products,
on small integers. -/
def entriesAgree (tm tn I J K : Nat) : Bool :=
  let a (i : Nat) : Float64 := Float.ofNat ((i * 7 + 3) % 13) - 6
  let b (i : Nat) : Float64 := Float.ofNat ((i * 5 + 1) % 11) - 5
  let A : Float64^[I * K] := Tensor.ofFn fun i => a i.val
  let B : Float64^[K * J] := Tensor.ofFn fun i => b i.val
  let P := Gemm.tiled tm tn I J K (2 : Float64) (AnyBuf.ofTensor A) (AnyBuf.ofTensor B)
  let Q := Gemm.entries I J K (2 : Float64) (AnyBuf.ofTensor A) (AnyBuf.ofTensor B)
  let C := Gemm.tiledC tm tn I J K (2 : Float64) (AnyBuf.ofTensor A) (AnyBuf.ofTensor B)
  (List.finRange I).all fun i => (List.finRange J).all fun j =>
    P[(i, j)] == 2 * entryRef J K a b i.val j.val && Q[(i, j)] == 2 * entryRef J K a b i.val j.val
      && C[(⟨i.val * J + j.val, Nat.mul_add_lt_mul_of_lt_of_lt_right i.isLt j.isLt⟩ : Fin (I * J))]
        == 2 * entryRef J K a b i.val j.val

#guard entriesAgree 2 3 2 3 4
#guard entriesAgree 2 3 5 7 4
#guard entriesAgree 2 3 4 9 1
#guard entriesAgree 3 2 7 5 6
#guard entriesAgree 1 4 3 9 2
#guard entriesAgree 4 1 9 3 2
#guard entriesAgree 2 2 2 2 0

end NumLean.Tests.KernelLang.LibGemmTile
