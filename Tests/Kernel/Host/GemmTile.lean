/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host
public import NumLean.Kernel.Ops.GemmBlocks
public import NumLean.Interface.TensorAlgebra
public import Tests.Kernel.Host.Util

/-!
# The matrix product by tiles on the host, against the interpreter

`runGemmTile`, at `Float32` and at `Float64`, through the `KernelOps` of the host, with the tiles `Host.gemmTune32`,
`Host.gemmTune64`, for a machine with vectors of 512 bits and for one without (`Ops.GemmMachine` is an argument; the JIT compiles
every tile for the CPU that runs):

* **the launches** of `gemmTileC tm tn` (the tiles stored into the product) and of `gemmTileCP tm tn` (the same tiles on the
  panels of `B` that `gemmPackB tn` makes) for the six sizes of tile run without bounds tests (`Host.verdict`): extents that are
  multiples of the tile and that are not (overlapping end tiles), one tile exactly, `K = 0`; `gemmTileC` also on batches, and with
  the operands through other strides (a transposed `A` with an offset, a `B` with a longer row);
* **`Ops.gemmNewByTiles` against `Ops.gemmNew`** through the interpreter, every scalar bit for bit: square and
  rectangular matrices, `1 x n`, `n x 1`, sizes below a tile, sizes that are not multiples of the tile, empty
  ones, groups of axes of ranks 1 and 2, batches (of one, of matrices without and with room for a tile, of rank 2,
  non-square, `K = 0`); the operands through row-major layouts (not gathered) and
  through column-major layouts (transposed storage, strided: gathered), in the four combinations; with `B`
  packed into panels and without (`Ops.GemmTune.packFrom` `0` and `Host.Tuning.never`), packed with the rows of
  tiles in one block and in blocks of `1` and `3` (`Ops.GemmTune.rowBlock`), and in the regime of several threads;
* **`Ops.gemmByTiles` against `Ops.gemm`** (the product into a destination layout, row-major and column-major,
  with and without `beta`), every scalar bit for bit;
* **`Ops.gemmNewByTiles` against NumLean's generic `tensorGemmNew`** on data on which the arithmetic is exact
  (small integers), the same bits;
* `Host.gemmNew`, the product with the machine that runs, at a size worth several threads.

`lake test` runs it (`runGemmTile`).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host

open NumLean.KernelLang NumLean NumLean.Tensor

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
  [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [TensorRingOps Rs R]

/-- The launch of the product by the tiles `Tl` of a batch of `NB` matrices `I x K` and `K x J`, which run without bounds tests (`unchecked`): the
operands row-major one after the other from position `0`, and through other strides: `A` transposed in a buffer
with an offset (`A_b[i, k]` at `3 + b (I K + 2) + k I + i`), `B` with a row stride of `J + 3` and an offset. -/
def tileLaunches (T : Tally) (X : PrecOps R) (H : KernelOps R) (Tl : GemmTile) (NB I J K : Nat) : IO Unit := do
  let A : R^[NB * (I * K)] := vec _ (g X 71)
  let B : R^[NB * (K * J)] := vec _ (g X 72)
  unchecked X s!"gemmTileC, tiles {Tl.tm} x {Tl.tn} of {NB} x ({I} x {K}) ({K} x {J})" (gemmTileC Tl.tm Tl.tn)
    ((I : Int), ((J : Int), ((K : Int), (X.ofFloat 0.731, ((0 : Int), (((I * K : Nat) : Int), ((K : Int), ((1 : Int),
      ((0 : Int), (((K * J : Nat) : Int), ((0 : Int), ((J : Int), ((1 : Int), ())))))))))))))
    (AnyBuf.ofTensor A, (AnyBuf.ofTensor B, ())) [NB, (J + Tl.tn - 1) / Tl.tn, (I + Tl.tm - 1) / Tl.tm] (NB * (I * J))
  let As : R^[3 + NB * (I * K + 2)] := vec _ (g X 74)
  let Bs : R^[5 + NB * (K * (J + 3) + 1)] := vec _ (g X 75)
  unchecked X s!"gemmTileC through strides, tiles {Tl.tm} x {Tl.tn} of {NB} x ({I} x {K}) ({K} x {J})" (gemmTileC Tl.tm Tl.tn)
    ((I : Int), ((J : Int), ((K : Int), (X.ofFloat 0.731, ((3 : Int), (((I * K + 2 : Nat) : Int), ((1 : Int),
      ((I : Int), ((5 : Int), (((K * (J + 3) + 1 : Nat) : Int), ((0 : Int), (((J + 3 : Nat) : Int),
      ((1 : Int), ())))))))))))))
    (AnyBuf.ofTensor As, (AnyBuf.ofTensor Bs, ())) [NB, (J + Tl.tn - 1) / Tl.tn, (I + Tl.tm - 1) / Tl.tm] (NB * (I * J))
  -- the same tiles on the panels of `B` (the panels by the compiled `gemmPackB`, checked through the products)
  let P := letI := H; Ops.packB Tl 1 J K 0 0 (J : Int) 1 (AnyBuf.ofTensor B)
  T.launches.modify (· + 5)
  -- the rows of tiles in blocks: one block, one row of tiles per block, and blocks of 3 (a last block that runs
  -- tiles beyond the last row)
  for mb in [0, 1, 3] do
    let (YB, MB) := Gemm.rowBlocks ((I + Tl.tm - 1) / Tl.tm) mb
    unchecked X s!"gemmTileCP, tiles {Tl.tm} x {Tl.tn} of ({I} x {K}) ({K} x {J}), blocks of {MB}" (gemmTileCP Tl.tm Tl.tn)
      ((I : Int), ((J : Int), ((K : Int), (X.ofFloat 0.731, ()))))
      (AnyBuf.ofTensor A, (AnyBuf.ofTensor P, ())) [YB, (J + Tl.tn - 1) / Tl.tn, MB] (I * J)

/-- `Ops.gemmNewByTiles` over four groups of axes, through row-major and column-major layouts of the operands,
against `Ops.gemmNew` through the interpreter and against NumLean's `tensorGemmNew` on exact data. -/
def tileProduct (T : Tally) (X : PrecOps R) (H : KernelOps R) (L : Ops.GemmTune) {rb ri rj rk : Rank} (bs : Shape rb)
    (is : Shape ri) (js : Shape rj) (ks : Shape rk) (name : String) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let A : R^[an] := vec an (g X 65)
  let B : R^[bn] := vec bn (g X 66)
  let Ae : R^[an] := vec an fun i => X.ofFloat (Float.ofNat ((i * 7 + 3) % 13) - 6)
  let Be : R^[bn] := vec bn fun i => X.ofFloat (Float.ofNat ((i * 5 + 1) % 11) - 5)
  let alpha : R := X.ofFloat (-1.3)
  let two : R := X.ofFloat 2
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (lname : String) : IO Unit := do
    for wide in [true, false] do
      for (packFrom, rowBlock) in [(0, Host.Tuning.never), (0, 1), (0, 3), (Host.Tuning.never, Host.Tuning.never)] do
        let L' : Ops.GemmTune := { L with packFrom := packFrom, rowBlock := rowBlock }
        let M : Ops.GemmMachine := { wide := wide, several := false, l3 := 0 }
        let tag := s!"wide = {wide}, packed = {packFrom == 0}, row block {rowBlock}"
        same X s!"gemmNewByTiles {name} {lname}, {tag}" (letI := H; Ops.gemmNewByTiles L' M alpha A amap B bmap)
          (Ops.gemmNew alpha A amap B bmap)
        same X s!"gemmNewByTiles {name} {lname}, {tag}, against tensorGemmNew on exact data"
          (letI := H; Ops.gemmNewByTiles L' M two Ae amap Be bmap) (TensorRingOps.tensorGemmNew false false two Ae amap Be bmap)
        T.launches.modify (· + 2)
      -- the regime of several threads, packed, the rows of tiles in blocks of `2`
      let L' : Ops.GemmTune := { L with parFloor := 1, packParPct := some 0, rowBlockPar := 2 }
      same X s!"gemmNewByTiles {name} {lname}, wide = {wide}, several threads"
        (letI := H; Ops.gemmNewByTiles L' { wide := wide, several := true, l3 := 0 } alpha A amap B bmap)
        (Ops.gemmNew alpha A amap B bmap)
      T.launches.modify (· + 1)
  let row {q : Rank} (s : Shape q) : Layout s h(s.numel) := Layout.rowMajor s
  let col {q : Rank} (s : Shape q) : Layout s h(s.numel) := Layout.colMajor s
  one (row _) (row _) "row/row"
  one (col _) (row _) "col/row"
  one (row _) (col _) "row/col"
  one (col _) (col _) "col/col"

/-- `Ops.gemmNewByTiles` through the layouts `amap`, `bmap` (operands of the sizes of their storage) against
`Ops.gemmNew` through the interpreter, packed and not, a transposed `A` read in place and copied. -/
def stridedOne (T : Tally) (X : PrecOps R) (H : KernelOps R) (L : Ops.GemmTune) {rb ri rj rk : Rank} {bs : Shape rb}
    {is : Shape ri} {js : Shape rj} {ks : Shape rk} {an bn : Nat} (amap : Layout (bs.prod (is.prod ks)) h(an))
    (bmap : Layout (bs.prod (ks.prod js)) h(bn)) (name : String) : IO Unit := do
  let A : R^[an] := vec an (g X 63)
  let B : R^[bn] := vec bn (g X 64)
  let alpha : R := X.ofFloat (-1.3)
  for (packFrom, rowBlock, copyAFrom) in [(0, Host.Tuning.never, Host.Tuning.never), (0, 3, Host.Tuning.never),
      (Host.Tuning.never, Host.Tuning.never, Host.Tuning.never), (Host.Tuning.never, Host.Tuning.never, 0)] do
    let L' : Ops.GemmTune := { L with packFrom := packFrom, rowBlock := rowBlock, copyAFrom := copyAFrom }
    let M : Ops.GemmMachine := { wide := true, several := false, l3 := 0 }
    same X s!"gemmNewByTiles {name}, packed = {packFrom == 0}, row block {rowBlock}, A copied from {copyAFrom}"
      (letI := H; Ops.gemmNewByTiles L' M alpha A amap B bmap) (Ops.gemmNew alpha A amap B bmap)
    T.launches.modify (· + 1)

/-- `Ops.gemmNewByTiles` through layouts whose groups of axes are each one axis (`Layout.matStrides`): every
matrix transposed (`A`, `B` or both: `B` then has no consecutive columns and is packed), and one operand shared by
the batch (batch stride `0`). -/
def tileProductStrided (T : Tally) (X : PrecOps R) (H : KernelOps R) (L : Ops.GemmTune) {rb ri rj rk : Rank} (bs : Shape rb)
    (is : Shape ri) (js : Shape rj) (ks : Shape rk) (name : String) : IO Unit := do
  let trA : Layout (bs.prod (is.prod ks)) h((bs.prod (ks.prod is)).numel) :=
    (FinHTupleMap.rowMajorMap (bs.prod (ks.prod is))).comp ((FinHTupleMap.id bs).pair (Layout.swap is ks))
  let trB : Layout (bs.prod (ks.prod js)) h((bs.prod (js.prod ks)).numel) :=
    (FinHTupleMap.rowMajorMap (bs.prod (js.prod ks))).comp ((FinHTupleMap.id bs).pair (Layout.swap ks js))
  let rowA : Layout (bs.prod (is.prod ks)) h((bs.prod (is.prod ks)).numel) := Layout.rowMajor _
  let rowB : Layout (bs.prod (ks.prod js)) h((bs.prod (ks.prod js)).numel) := Layout.rowMajor _
  let sharedA : Layout (bs.prod (is.prod ks)) h((is.prod ks).numel) :=
    (FinHTupleMap.rowMajorMap (is.prod ks)).comp (FinHTupleMap.sndMap bs (is.prod ks))
  let sharedB : Layout (bs.prod (ks.prod js)) h((ks.prod js).numel) :=
    (FinHTupleMap.rowMajorMap (ks.prod js)).comp (FinHTupleMap.sndMap bs (ks.prod js))
  stridedOne T X H L trA rowB s!"{name} Aᵀ/row"
  stridedOne T X H L rowA trB s!"{name} row/Bᵀ"
  stridedOne T X H L trA trB s!"{name} Aᵀ/Bᵀ"
  stridedOne T X H L sharedA rowB s!"{name} shared A/row"
  stridedOne T X H L trA sharedB s!"{name} Aᵀ/shared B"

/-- `Ops.gemmNewByTiles` on sub-matrices read in place: `A` (`I x K`) and `B` (`K x J`) start at an offset inside
larger row-major matrices and their rows are longer than the sub-matrix (`Ops.matSource` through
`Layout.matStrides`, offset and row stride not those of a row-major matrix). -/
def tileProductSub (T : Tally) (X : PrecOps R) (H : KernelOps R) (L : Ops.GemmTune) (I J K : Nat) (name : String) : IO Unit := do
  let subA : Layout (h(I).prod h(K)) h((h(I + 3, K + 5)).numel) :=
    (FinHTupleMap.rowMajorMap h(I + 3, K + 5)).comp
      ((FinHTupleMap.strided1D (len := I) 2 1 ⟨by omega, by omega⟩).pair
        (FinHTupleMap.strided1D (len := K) 3 1 ⟨by omega, by omega⟩))
  let subB : Layout (h(K).prod h(J)) h((h(K + 1, J + 7)).numel) :=
    (FinHTupleMap.rowMajorMap h(K + 1, J + 7)).comp
      ((FinHTupleMap.strided1D (len := K) 1 1 ⟨by omega, by omega⟩).pair
        (FinHTupleMap.strided1D (len := J) 4 1 ⟨by omega, by omega⟩))
  stridedOne T X H L subA.unitBatch subB.unitBatch s!"{name} sub-matrices at an offset"

/-- `Ops.gemmByTiles` (the product into a destination layout, `beta` given or not) against `Ops.gemm` through
the interpreter, into a row-major and into a column-major destination. -/
def tileProductR (T : Tally) (X : PrecOps R) (H : KernelOps R) (L : Ops.GemmTune) {rb ri rj rk : Rank} (bs : Shape rb)
    (is : Shape ri) (js : Shape rj) (ks : Shape rk) (name : String) : IO Unit := do
  let an := (bs.prod (is.prod ks)).numel
  let bn := (bs.prod (ks.prod js)).numel
  let cn := (bs.prod (is.prod js)).numel
  let A : R^[an] := vec an (g X 67)
  let B : R^[bn] := vec bn (g X 68)
  let C : R^[cn] := vec cn (g X 69)
  let alpha : R := X.ofFloat 0.731
  let one (amap : Layout (bs.prod (is.prod ks)) h(an)) (bmap : Layout (bs.prod (ks.prod js)) h(bn))
      (cmap : Layout (bs.prod (is.prod js)) h(cn)) (hc : cmap.Injective) (lname : String) : IO Unit := do
    for beta in [none, some (X.ofFloat (-0.3))] do
      for (packFrom, rowBlock) in [(0, Host.Tuning.never), (0, 3), (Host.Tuning.never, Host.Tuning.never)] do
        let L' : Ops.GemmTune := { L with packFrom := packFrom, rowBlock := rowBlock }
        let M : Ops.GemmMachine := { wide := false, several := false, l3 := 0 }
        same X s!"gemmByTiles {name} {lname}, beta given: {beta.isSome}, packed = {packFrom == 0}, row block {rowBlock}"
          (letI := H; Ops.gemmByTiles L' M alpha beta A amap B bmap C cmap hc) (Ops.gemm alpha beta A amap B bmap C cmap hc)
        T.launches.modify (· + 1)
  let row {q : Rank} (s : Shape q) : Layout s h(s.numel) := Layout.rowMajor s
  let col {q : Rank} (s : Shape q) : Layout s h(s.numel) := Layout.colMajor s
  one (row _) (row _) (row _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "row/row into row"
  one (col _) (row _) (row _) (FinHTupleMap.Lemmas.injective_rowMajorMap _) "col/row into row"
  one (row _) (col _) (col _) (FinHTupleMap.Lemmas.bijective_colMajorMap _).1 "row/col into col"

/-- The tests at one precision. -/
def gemmTileAt (T : Tally) (X : PrecOps R) (H : KernelOps R) (L : Ops.GemmTune) : IO Unit := do
  for Tl in [L.big, L.small, L.narrow] do
    -- one tile exactly, multiples of the tile, extents that are no multiples (the end tiles overlap), `K = 0`
    tileLaunches T X H Tl 1 Tl.tm Tl.tn 5
    tileLaunches T X H Tl 1 (2 * Tl.tm) (3 * Tl.tn) 7
    tileLaunches T X H Tl 1 (Tl.tm + 1) (Tl.tn + 1) 4
    tileLaunches T X H Tl 1 (2 * Tl.tm + 3) (2 * Tl.tn + 5) 9
    tileLaunches T X H Tl 1 (3 * Tl.tm - 1) (Tl.tn + Tl.tn / 2) 1
    tileLaunches T X H Tl 1 (Tl.tm + 2) (2 * Tl.tn - 1) 0
    -- a batch: one tile per matrix, several, overlapping end tiles, `K = 0`
    tileLaunches T X H Tl 3 Tl.tm Tl.tn 5
    tileLaunches T X H Tl 2 (2 * Tl.tm + 3) (2 * Tl.tn + 5) 9
    tileLaunches T X H Tl 5 (Tl.tm + 1) (Tl.tn + 1) 3
    tileLaunches T X H Tl 4 (Tl.tm + 2) (2 * Tl.tn - 1) 0
  -- below a tile: one entry per work item
  tileProduct T X H L h(1) h(3) h(5) h(4) "(3 x 4) (4 x 5)"
  tileProduct T X H L h(1) h(4) h(4) h(4) "(4 x 4) (4 x 4)"
  tileProduct T X H L h(1) h(1) h(1) h(1) "(1 x 1) (1 x 1)"
  -- `1 x n` and `n x 1`
  tileProduct T X H L h(1) h(1) h(53) h(9) "(1 x 9) (9 x 53)"
  tileProduct T X H L h(1) h(53) h(1) h(9) "(53 x 9) (9 x 1)"
  tileProduct T X H L h(1) h(1) h(9) h(70) "(1 x 70) (70 x 9)"
  -- one tile of each size exactly, and one more row and column
  tileProduct T X H L h(1) h(8) h(48) h(5) "(8 x 5) (5 x 48)"
  tileProduct T X H L h(1) h(9) h(49) h(7) "(9 x 7) (7 x 49)"
  tileProduct T X H L h(1) h(8) h(24) h(5) "(8 x 5) (5 x 24)"
  tileProduct T X H L h(1) h(6) h(16) h(5) "(6 x 5) (5 x 16)"
  tileProduct T X H L h(1) h(7) h(17) h(3) "(7 x 3) (3 x 17)"
  tileProduct T X H L h(1) h(4) h(8) h(3) "(4 x 3) (3 x 8)"
  tileProduct T X H L h(1) h(5) h(9) h(2) "(5 x 2) (2 x 9)"
  -- several tiles, no multiples; rectangular both ways
  tileProduct T X H L h(1) h(16) h(16) h(16) "(16 x 16) (16 x 16)"
  tileProduct T X H L h(1) h(19) h(101) h(13) "(19 x 13) (13 x 101)"
  tileProduct T X H L h(1) h(67) h(23) h(11) "(67 x 11) (11 x 23)"
  tileProduct T X H L h(1) h(13) h(31) h(40) "(13 x 40) (40 x 31)"
  -- no term, no row, no column
  tileProduct T X H L h(1) h(9) h(50) h(0) "(9 x 0) (0 x 50)"
  tileProduct T X H L h(1) h(0) h(5) h(3) "(0 x 3) (3 x 5)"
  tileProduct T X H L h(1) h(5) h(0) h(3) "(5 x 3) (3 x 0)"
  -- groups of axes of rank 2
  tileProduct T X H L h(1, 1) h(5, 5) h(7, 9) h(3) "(1, 1) x ((5, 5) x 3) (3 x (7, 9))"
  tileProduct T X H L h(1) h(2, 3) h(4, 5) h(2, 2) "((2, 3) x (2, 2)) ((2, 2) x (4, 5))"
  -- a batch: matrices without room for a tile (entry by entry), with room for one (the tiles of the whole batch);
  -- a batch of one; non-square; overlapping end tiles; `K = 0`; batches of rank 2
  tileProduct T X H L h(2) h(3) h(5) h(4) "2 x (3 x 4) (4 x 5)"
  tileProduct T X H L h(3) h(17) h(9) h(11) "3 x (17 x 11) (11 x 9)"
  tileProduct T X H L h(2, 2) h(2, 3) h(5) h(2, 2) "(2, 2) x ((2, 3) x (2, 2)) ((2, 2) x 5)"
  tileProduct T X H L h(1) h(8) h(48) h(5) "1 x (8 x 5) (5 x 48)"
  tileProduct T X H L h(4) h(8) h(48) h(5) "4 x (8 x 5) (5 x 48)"
  tileProduct T X H L h(3) h(13) h(50) h(7) "3 x (13 x 7) (7 x 50)"
  tileProduct T X H L h(2) h(19) h(101) h(13) "2 x (19 x 13) (13 x 101)"
  tileProduct T X H L h(5) h(6) h(16) h(1) "5 x (6 x 1) (1 x 16)"
  tileProduct T X H L h(3) h(9) h(17) h(0) "3 x (9 x 0) (0 x 17)"
  tileProduct T X H L h(2, 3) h(9) h(25) h(4) "(2, 3) x (9 x 4) (4 x 25)"
  tileProduct T X H L h(2) h(2, 5) h(3, 7) h(6) "2 x ((2, 5) x 6) (6 x (3, 7))"
  -- operands read through their strides (transposed, shared), with a batch and without, packed and not, a group of
  -- rank 2, sizes without room for a tile
  tileProductStrided T X H L h(1) h(19) h(101) h(13) "(19 x 13) (13 x 101)"
  tileProductStrided T X H L h(1) h(8) h(48) h(5) "(8 x 5) (5 x 48)"
  tileProductStrided T X H L h(3) h(13) h(50) h(7) "3 x (13 x 7) (7 x 50)"
  tileProductStrided T X H L h(2) h(17) h(9) h(0) "2 x (17 x 0) (0 x 9)"
  tileProductStrided T X H L h(2, 2) h(9) h(25) h(4) "(2, 2) x (9 x 4) (4 x 25)"
  tileProductStrided T X H L h(2) h(2, 5) h(3, 7) h(6) "2 x ((2, 5) x 6) (6 x (3, 7))"
  tileProductStrided T X H L h(4) h(3) h(5) h(4) "4 x (3 x 4) (4 x 5)"
  -- sub-matrices at an offset, read in place
  tileProductSub T X H L 19 101 13 "(19 x 13) (13 x 101)"
  tileProductSub T X H L 8 48 5 "(8 x 5) (5 x 48)"
  tileProductSub T X H L 3 5 4 "(3 x 4) (4 x 5)"
  -- into a destination layout, `beta` given or not
  tileProductR T X H L h(1) h(3) h(5) h(4) "(3 x 4) (4 x 5)"
  tileProductR T X H L h(1) h(19) h(101) h(13) "(19 x 13) (13 x 101)"
  tileProductR T X H L h(1) h(13) h(31) h(6) "(13 x 6) (6 x 31)"
  tileProductR T X H L h(2) h(9) h(17) h(6) "2 x (9 x 6) (6 x 17)"
  tileProductR T X H L h(3) h(10) h(49) h(5) "3 x (10 x 5) (5 x 49)"

end

/-- The product of the host (`Host.gemmNew`: the tiles of the machine that runs) at a size worth several threads against
`Ops.gemmNew` through the interpreter. -/
def gemmBig : IO Unit := do
  let l : Layout (h(1).prod (h(90).prod h(90))) h((h(1).prod (h(90).prod h(90))).numel) := Layout.rowMajor _
  let A : Float64^[(h(1).prod (h(90).prod h(90))).numel] := vec _ (g p64 61)
  let B : Float64^[(h(1).prod (h(90).prod h(90))).numel] := vec _ (g p64 62)
  same p64 "gemmNew 90" (Host.gemmNew Host.gemmTune64 1.5 A l B l)
    (letI : KernelOps Float64 := instKernelOpsDefault; Ops.gemmNew 1.5 A l B l)

/-- **The tests of the matrix product by tiles on the host.** -/
def runGemmTile : IO Unit := do
  let T ← Tally.new
  gemmTileAt T p32 (inferInstance : KernelOps Float32) Host.gemmTune32
  gemmTileAt T p64 (inferInstance : KernelOps Float64) Host.gemmTune64
  gemmBig
  IO.println s!"host backend: the matrix product by tiles: {← T.launches.get} launches and products agree with the interpreter bit for bit, the tiles without bounds tests; Ops.gemmNewByTiles = Ops.gemmNew packed and not, for row-major, column-major, transposed and shared operands, sizes that are no multiples of the tile, 1 x n, n x 1, empty, batches, both precisions, tiles for 512-bit and for 256-bit vectors; = NumLean's tensorGemmNew on exact data"

end NumLean.Tests.KernelLang.Host
