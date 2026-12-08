/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Complex.Lib.Strip
public import NumLean.Kernel.Complex.Ops
public import NumLean.Kernel.Host.Compiled.Kernels
public import NumLean.Kernel.Host.Tuning
public import NumLean.Kernel.Host.Lib.GemvMat
public import NumLean.Kernel.Lib.Gemm.Entry
public import NumLean.Kernel.Lib.Gemm.Packed
public import NumLean.Kernel.Lib.Reduce.ColRun
public import NumLean.Kernel.Ops.Update
public import NumLean.Kernel.Ops.GemmBlocks
public import NumLean.Kernel.Ops.Gemv
public import NumLean.Kernel.Ops.Ger

/-!
# The tables of compiled code of the host

A compiled operation of the host takes the compiled code of the kernels it launches as an argument: a structure
of `Host.Code`s and `Host.Family`s at the scalar `R`, so that one text serves `Float32` and `Float64`. The
structures, by the operations that take them (`Host.TeamSched` is the schedule of the launches of a table on the
pool of threads):

| structure | kernels | operations |
|---|---|---|
| `Host.LibCodes R` | the updates, scatters, gathers and the batched product of the library | `Host/Ops.lean` |
| `Host.ChunkCodes R` | the reductions in the order of the host | `Host/Ops/Reduce.lean`, `Host/Ops/Gemv.lean` |
| `Host.MatCodes R` | the matrix-vector product of a matrix | `Host/Ops/Gemv.lean` |
| `Host.GerCodes R` | the rank-one update of a matrix | `Host/Ops/Ger.lean` |
| `Host.Tile R`, `Host.GemmCodes R` | the tiles of the matrix product (`Tile.fits`, `GemmCodes.pick`) | `Host/Ops/Gemm.lean` |
| `Host.RealCodes R` | all of the above for a real scalar, and `axpySelfN` | `Host/Ring.lean` |
| `Host.CxStrip R`, `Host.CxVStrip R`, `Host.CxCodes R` | the complex kernels (`pickStrip`, `pickVStrip`) | `Host/Complex/Ops.lean` |

Their values at `Float32` and `Float64` (`Host.codes32`, `Host.gemmCodes64`, `Host.cxCodes32`, …) are in
`Host/Lib.lean`. The launches on the operands of one axis are the class `Host.Direct R` (`Host/Ops/Direct.lean`), with
its instances in `Host/Lib/Direct.lean`: a class, so that an operation over it is compiled per scalar (the IR
tests `Tests/Kernel/Host/DirectIR.lean`, `CallerIR.lean` pin that). There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang.Host

open NumLean.Tensor NumLean.KernelLang.Ops

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-! ### The schedule of a launch on the pool of threads -/

/-- **The team word of a launch of work `work`**: `team` from the floor `floor` on (`0`: never), else `1` (the
calling thread). A function of the shape of the call and of the tuning table only. -/
@[inline] def teamOf (floor team work : Nat) : Nat := if floor != 0 && floor ≤ work then team else 1

/-- **The team word of a launch of work `work` whose team grows with the work** (the kernels of stage 2, memory-
bound): every thread gets at least `per` of the work (`0`: never several threads), so `work / per` threads, at most
the team word `team` (a count, or a symbolic word for `cap` and more threads) and the `cap` threads of the process
(`Host.Par.cap`). The memory-bound kernels gain from more threads only while each has enough data to amortize the
launch (on an AMD Ryzen 9 9950X3D the best team of an update of `double`s had 32 to 64 thousand entries per thread
at every size, `docs/performance/host.md`, stage 2). A function of the shape of the call, the tuning
table and the thread count only; any value gives the same result. -/
@[inline] def teamPer (per team cap work : Nat) : Nat :=
  if per == 0 || cap ≤ 1 then 1
  else
    let k := work / per
    if k < 2 then 1
    else if team < 0x10000 then min k team
    else if k < cap then k
    else team

/-- **The schedule of the launches of a table whose team grows with the work** (`Host.teamPer`): any values give
the same result, they decide the speed only. The tables take them from the tuning table of the build
(`Host.Tuning.Sched`) and from the process (`Host.Par.cap`). -/
structure TeamSched where
  /-- The work per thread from which a launch uses several threads (`0`: never). -/
  per : Nat := 0
  /-- The largest team word of a launch (`Host.Tuning.ParMax.word`). -/
  max : Nat := 1
  /-- The most threads of a launch in this process (`Host.Par.cap`). -/
  cap : Nat := 1

/-- **The team word of a launch of work `work`** by the schedule `s` (`Host.teamPer`). -/
@[inline] def TeamSched.team (s : TeamSched) (work : Nat) : Nat := teamPer s.per s.max s.cap work

/-! ### The kernels of the library -/

/-- **The compiled code of the kernels of the library** at the scalar `R`: every kernel that an operation of
`Ops/` launches. -/
structure LibCodes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- `y := a x + y` through two layouts of `r` axes, `updN .axpy` (`Ops.axpy`). -/
  updAxpy : Family (fun r => (updN .axpy r).toKernel) R
  /-- The entry-wise product through two layouts of `r` axes, `updN .mul` (`Ops.mul`). -/
  updMul : Family (fun r => (updN .mul r).toKernel) R
  /-- A row-major operand into a layout of `r` axes, `updN .set r true` (`Ops.scatterSet`). -/
  updSetRow : Family (fun r => (updN .set r true).toKernel) R
  /-- The fused `c * y + x`, a row-major operand into a layout of `r` axes, `updN .xpby r true`
  (`Ops.scatterXpby`). -/
  updXpbyRow : Family (fun r => (updN .xpby r true).toKernel) R
  /-- `y := a y` through a layout of `r` axes, with the one buffer `y` (`Ops.scal`). -/
  scalN : Family (fun r => (scalN r).toKernel) R
  /-- The rank-one update through a layout of `r` axes (`Ops.gerGathered`). -/
  gerN : Family (fun r => (gerN r).toKernel) R
  /-- `y := a * y` (`Ops.scalAll`). -/
  scalS : Code scalS.toKernel R
  /-- The entries a layout of `r` axes selects (`Layout.gather`). -/
  gatherN : Family (fun r => (gatherN r).toKernel) R
  /-- The batched matrix product, entry by entry (`Host.gemmNewByTiles` with a batch). -/
  gemmBatch : Code gemmBatch.toKernel R
  /-- **The schedule of the element-wise launches** of these kernels (`LibCodes.team`, `Host.teamPer`): the entries
  per thread from which a launch uses several threads (`0`: never; the memory-bound end point of the schedule
  `axpy fast`), the largest team word, and the most threads of this process (`Host.Par.cap`). Any values give the
  same result. -/
  sched : TeamSched := {}

/-- **The compiled code of the reductions for the host** at the scalar `R`: the kernels that the operations of
`Ops/Reduce.lean` launch. -/
structure ChunkCodes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The sum through a layout of `r` axes (`Ops.sumByChunks`). -/
  sumChunkN4 : Family sumChunkN4 R
  /-- The dot product through two layouts of `r` axes (`Ops.dotByChunks`). -/
  dotChunkN4 : Family dotChunkN4 R
  /-- The rows of a matrix-vector product through a layout of `r` axes (`Ops.gemvRowsByChunks`). -/
  gemvChunkN4 : Family gemvChunkN4 R

/-! ### Matrices -/

/-- **The compiled code of the rows of a matrix through any layout** at the scalar `R`: the kernel that
`Ops.gemvRowsMat` launches. -/
structure MatCodes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The rows of `A x` from the offsets and strides of a matrix and a vector (`Ops.gemvRowsMat`). -/
  gemvMatChunk4 : Code gemvMatChunk4 R
  /-- The same kernel without the build for wider vectors. -/
  gemvMatChunk4Narrow : Code gemvMatChunk4Narrow R
  /-- `alpha * A x` stored through a layout, in one launch (`Ops.gemvNewMat`, `Ops.gemvSetMat`). -/
  gemvMatSet4 : Code gemvMatSet4 R
  /-- The same kernel without the build for wider vectors. -/
  gemvMatSet4Narrow : Code gemvMatSet4Narrow R
  /-- `alpha * A x` of a matrix stored by columns, `32` rows per group (`Gemv.colNew`). -/
  col : Code (gemvCol 32) R
  /-- **The schedule of the launches** (`MatCodes.team`): the multiply-adds per thread from which a launch uses
  several threads (`0`: never; the memory-bound end point of the schedule `gemv fast`, `Host.Tuning.Sched`), the
  team word it may use at most, and the most threads of this process (`Host.Par.cap`). Any values give the same
  product. -/
  sched : TeamSched := {}

/-- **The compiled code of the kernels of the rank-one update of a matrix** at the scalar `R`. -/
structure GerCodes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The update by rows (`Ops.gerRowsMat`). -/
  rows : Code gerRows.toKernel R
  /-- The update by columns (`Ops.gerColsMat`). -/
  cols : Code gerCols.toKernel R
  /-- The entries `I J` of a matrix from which a strided vector that the update reads along the consecutive entries
  of `A` is gathered first (`Host.Ops.gerGatherY`, `Host.Ops.gerGatherX`): one pass over the vector and one launch
  (about 0.5 us), which wins at `64 x 64` and loses 3.5 times at `16 x 16` (f64, measured on one machine; f32 is
  not measured, `docs/performance/host.md`). Any value gives the same update. -/
  gatherFrom : Nat := 4096

/-- **One size of tile with its compiled kernels** at the scalar `R`: `gemmTileC tm tn`, and the same tiles on
packed panels of `B` (`gemmTileCP tm tn`) with the kernel of the panels (`gemmPackB tn`). -/
structure Tile (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The rows of a tile. -/
  tm : Nat
  /-- The columns of a tile. -/
  tn : Nat
  /-- A tile has a row. -/
  tm_pos : 0 < tm
  /-- A tile has a column. -/
  tn_pos : 0 < tn
  /-- The compiled tiles. -/
  code : Code (gemmTileC tm tn) R
  /-- The compiled tiles on packed panels of `B`. -/
  pcode : Code (gemmTileCP tm tn) R
  /-- The compiled kernel of the panels. -/
  pack : Code (gemmPackB tn) R

/-- A matrix of `I x J` has room for a tile. -/
def Tile.fits (T : Tile R) (I J : Nat) : Bool := decide (T.tm ≤ I) && decide (T.tn ≤ J)

/-- **The compiled code of the fast matrix product** at the scalar `R`. -/
structure GemmCodes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The CPU that runs has 512-bit vectors. Any value gives the same product. -/
  wide : Bool
  /-- The tiles for 512-bit vectors: three vectors a row, 24 of the 32 registers. -/
  big : Tile R
  /-- The tiles for 512-bit vectors and a matrix without room for `big`. -/
  small : Tile R
  /-- The tiles for 256-bit vectors: 12 of the 16 registers. -/
  narrow : Tile R
  /-- One entry per work item: a matrix without room for a tile. -/
  entry : Code gemmEntryA.toKernel R
  /-- The kernels of the library: the gathers and the batched product. -/
  lib : LibCodes R
  /-- The work (`I J K`) from which the tiles of a product on one thread (the serial regime, `GemmCodes.parallel`)
  read `B` from packed panels (`Host.Ops.tiledCP`). Any value gives the same product; a tuning entry (`gemmPack`,
  `Host.Tuning`). -/
  packFrom : Nat
  /-- The rows of tiles per block of the packed product on one thread (`Gemm.rowBlocks`, `Host.Ops.tiledCP`): a
  block is multiplied by every panel of `B` before the next one, so that its rows of `A` stay in the cache. Any
  value gives the same product; a tuning entry (`gemmRowBlock`, `Host.Tuning`). -/
  rowBlock : Nat
  /-- The bytes of a scalar (`4` for `Float32`, `8` for `Float64`): the footprint of `B` is `K J bytes`. -/
  bytes : Nat := 8
  /-- The footprint `I K bytes` of one matrix `A` from which an `A` whose columns are not consecutive (a transposed
  `A`) is read from a row-major copy (`Host.Ops.matSource`, one launch of `gatherN`) rather than through its strides:
  the tiles walk `A` down `K` with the stride of a column, which a CPU follows badly once a column stride is a page
  (`docs/performance/host.md`). Any value gives the same product. -/
  copyAFrom : Nat := 2 ^ 20
  /-- **The packing of a product on several threads** (the parallel regime): `B` is packed when its footprint is at
  least this percent of the L3 cache of a domain (`GemmCodes.packPar`; `Host.Tuning.never`: never). Machine-relative:
  the cache is that of the machine that runs (`l3`). Any value gives the same product; a tuning entry
  (`gemmPackPar`). -/
  packParPct : Nat := Tuning.never
  /-- The rows of tiles per block of a packed product on several threads. A tuning entry (`gemmRowBlockPar`). -/
  rowBlockPar : Nat := Tuning.never
  /-- The most threads of a launch in this process (`Host.Par.cap`): `1` keeps every product in the serial regime.
  Any value gives the same product. -/
  cap : Nat := 1
  /-- The L3 cache of a domain of this machine in bytes (`Host.Par.l3Bytes`; `0`: unknown, read as
  `GemmCodes.l3Unknown`). Any value gives the same product. -/
  l3 : Nat := 0
  /-- The work (`I J K`) from which the launch of the tiles may use several threads (`0`: never), and the team word
  it then passes (`Host.Tuning.ParMax.word`): the compute-bound end point of the schedule `gemm fast`
  (`Host.Tuning.Sched`). Any values give the same product. -/
  parFloor : Nat := 0
  /-- The team word of the tiles from `parFloor` on. -/
  parTeam : Nat := 1
  /-- The entries of `B` (`K J`) from which the launch of the panels (`gemmPackB`) may use several threads (`0`:
  never), and its team word: the memory-bound end point of the schedule `gemmPack fast`. Any values give the same
  product. -/
  packParFloor : Nat := 0
  /-- The team word of the panels from `packParFloor` on. -/
  packParTeam : Nat := 1

/-- **The team word of an element-wise launch of `work` entries** (`teamPer` with the schedule of `L`). -/
@[inline] def LibCodes.team (L : LibCodes R) (work : Nat) : Nat := L.sched.team work

/-- **The team word of a launch of the rows of a matrix** of `work` multiply-adds (`teamPer` with the schedule of
`M`). -/
@[inline] def MatCodes.team (M : MatCodes R) (work : Nat) : Nat := M.sched.team work

/-- The L3 cache of a domain that `GemmCodes.packPar` assumes when the machine does not say (`GemmCodes.l3` is
`0`): 8 MiB, small for a desktop of 2025, so that such a machine packs early (packing costs a few percent where it
is not needed, and gains up to two times where `B` does not fit the cache). -/
def GemmCodes.l3Unknown : Nat := 8 * 1024 * 1024

/-- **Whether a product of the work `I J K` runs in the parallel regime**: its tiles may use several threads (the
work is at least the floor of the schedule, `teamOf`) and this process may run more than one thread (`cap`).
Otherwise the serial regime: the entries `gemmPack`, `gemmRowBlock`. A decision of speed only. -/
@[inline] def GemmCodes.parallel (L : GemmCodes R) (work : Nat) : Bool :=
  decide (1 < teamOf L.parFloor L.parTeam work) && decide (1 < L.cap)

/-- **Whether a product on several threads packs `B`** (`K x J`): its footprint `K J bytes` is at least `packParPct`
percent of the L3 cache of a domain (`l3`, or `l3Unknown`). A decision of speed only. -/
@[inline] def GemmCodes.packPar (L : GemmCodes R) (K J : Nat) : Bool :=
  decide (L.packParPct < Tuning.never) &&
    decide (L.packParPct * (if L.l3 = 0 then GemmCodes.l3Unknown else L.l3) ≤ 100 * (K * J * L.bytes))

/-- **The team of the tiles of a batch of `NB` products of the work `I J K` each**: the team of the schedule in the
parallel regime (`GemmCodes.parallel`, on the work `NB I J K` of the whole batch), one thread otherwise. A decision
of speed only. -/
@[inline] def GemmCodes.tileTeam (L : GemmCodes R) (NB I J K : Nat) : Nat :=
  if L.parallel (NB * (I * J * K)) then teamOf L.parFloor L.parTeam (NB * (I * J * K)) else 1

/-- **Whether the tiles of a batch of `NB` products of `I J K` read `B` from packed panels** (`Host.Ops.tiledCP`,
`Host.Ops.tiledPanels`): by `packPar` (the footprint of one matrix `B`) in the parallel regime, from the work
`packFrom` of one product on in the serial one. A decision of speed only. -/
@[inline] def GemmCodes.packs (L : GemmCodes R) (NB I J K : Nat) : Bool :=
  if L.parallel (NB * (I * J * K)) then L.packPar K J else decide (L.packFrom ≤ I * J * K)

/-- The rows of tiles per block of a packed product: `rowBlockPar` in the parallel regime, `rowBlock` in the serial
one. -/
@[inline] def GemmCodes.rowBlockOf (L : GemmCodes R) (NB I J K : Nat) : Nat :=
  if L.parallel (NB * (I * J * K)) then L.rowBlockPar else L.rowBlock

/-- **The tiles of a matrix of `I x J`**: for 512-bit vectors when the CPU has them (`big`, else `small`), for
256-bit vectors otherwise (`narrow`); none when the matrix has no room for a tile. -/
def GemmCodes.pick (L : GemmCodes R) (I J : Nat) : Option (Tile R) :=
  if L.wide && L.big.fits I J then some L.big
  else if L.wide && L.small.fits I J then some L.small
  else if L.narrow.fits I J then some L.narrow
  else none

/-- **The compiled code of a real scalar** `R`: every table that the tensor algebra of the host takes
(`Host.tensorRingOps`, `Host/Ring.lean`). -/
structure RealCodes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The matrix product by tiles, with the kernels of the library (`gemm.lib`). -/
  gemm : GemmCodes R
  /-- The reductions in the order of the host. -/
  chunk : ChunkCodes R
  /-- `data[dst] := a * data[src] + data[dst]` through two layouts of `r` axes (`Host.Ops.axpySelf`). -/
  axpySelfN : Family (fun r => (axpySelfN r).toKernel) R
  /-- The rank-one update of a matrix, by rows and by columns (`Host.Ops.gerByRows`). -/
  ger : GerCodes R
  /-- The matrix-vector product of a matrix through any layout (`Host.Ops.gemvByChunks`, `Host.Ops.gemvNewByChunks`). -/
  mat : MatCodes R

/-! ### The complex scalars -/

/-- **One width of strip with its compiled kernels** at the real scalar `R`: `cgemmStrip conjA conjB tn` for the
four values of the flags, and `cuntile tn`. -/
structure CxStrip (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The entries of a strip. -/
  tn : Nat
  /-- A strip has an entry. -/
  tn_pos : 0 < tn
  /-- The compiled strips. -/
  strip : (conjA conjB : Bool) → Code (cgemmStrip conjA conjB tn).toKernel R
  /-- The compiled reading of the product from the strips. -/
  untile : Code (cuntile tn).toKernel R
  /-- The real multiply-adds (four per complex one) from which the strips may use several threads (`0`: never;
  the compute-bound end point of the schedule `gemm fast` of the real scalar), and the team word then (`teamOf`).
  Any values give the same product. -/
  parFloor : Nat := 0
  /-- The team word of the strips from `parFloor` on. -/
  parTeam : Nat := 1

/-- **The strips of a product with `J` columns**: the first of the list whose strip is not wider than the
product; none when no strip fits. -/
def pickStrip {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] (l : List (CxStrip R)) (J : Nat) : Option (CxStrip R) :=
  l.find? fun S => decide (S.tn ≤ J)

/-- **One height of strip of the matrix-vector product with its compiled kernels** at the real scalar `R`:
`cgemvStrip conjA tm` for the two values of the flag, and `cuntileV tm`. -/
structure CxVStrip (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The rows of a strip. -/
  tm : Nat
  /-- A strip has a row. -/
  tm_pos : 0 < tm
  /-- The compiled strips. -/
  strip : (conjA : Bool) → Code (cgemvStrip conjA tm).toKernel R
  /-- The compiled reading of the product from the strips. -/
  untile : Code (cuntileV tm).toKernel R
  /-- The real multiply-adds per thread from which the strips use several threads (`teamPer`; the memory-bound end
  point of the schedule `gemv fast` of the real scalar), the largest team word, and the threads of the process.
  Any values give the same product. -/
  sched : TeamSched := {}

/-- **The strips of a matrix-vector product with `I` rows**: the first of the list whose strip is not higher than
the product; none when no strip fits. -/
def pickVStrip {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
    [ArrayType Rs R] (l : List (CxVStrip R)) (I : Nat) : Option (CxVStrip R) :=
  l.find? fun S => decide (S.tm ≤ I)

/-- **The compiled code of the complex kernels of the library** at the real scalar `R`: every kernel that an
operation of `Complex/Ops.lean` and `Complex/Ops/Products.lean` launches. -/
structure CxCodes (R : Type) {Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The update `op` of complex entries through two layouts of `r` axes (`Ops.cupdFlat`). -/
  cupdN : (op : Cx.Op) → Family (fun r => (cupdN op r).toKernel) R
  /-- The complex entries a layout of `r` axes selects (`Cx.gather`). -/
  cgatherN : Family (fun r => (cgatherN r).toKernel) R
  /-- The complex outer product (`Cx.outer`). -/
  couterK : Code couterK.toKernel R
  /-- The complex matrix-vector product, row by row (`Ops.cgemvNewPairs`). -/
  cgemvK : (conjA : Bool) → Code (cgemvK conjA).toKernel R
  /-- The batched complex matrix product, entry by entry (`Ops.cgemmNewPairs`). -/
  cgemmK : (conjA conjB : Bool) → Code (cgemmK conjA conjB).toKernel R
  /-- The sesquilinear dot product by one work item (`Ops.cdot`). -/
  cdotK : Code cdotK.toKernel R
  /-- The sum by one work item (`Ops.csum`). -/
  csumK : Code csumK.toKernel R
  /-- The strips of the matrix product, the widest first (`Host.Ops.cgemmNewPairs`); a product with fewer columns
  than every strip runs `cgemmK`. -/
  strips : List (CxStrip R)
  /-- The strips of the matrix-vector product, the highest first (`Host.Ops.cgemvNewPairs`); a product with fewer
  rows than every strip runs `cgemvK`. -/
  vstrips : List (CxVStrip R)
  /-- **The schedule of the element-wise launches** (`cupdN`, `CxCodes.team`, `Host.teamPer`): the complex entries
  per thread from which a launch uses several threads (`0`: never; the memory-bound end point of the schedule
  `axpy fast` of the real scalar, halved: a complex entry is two scalars), the largest team word, and the most
  threads of this process. Any values give the same result. -/
  sched : TeamSched := {}

/-- **The team word of an element-wise complex launch of `work` entries** (`teamPer` with the schedule of `L`). -/
@[inline] def CxCodes.team {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (L : CxCodes R) (work : Nat) : Nat :=
  L.sched.team work

end NumLean.KernelLang.Host
