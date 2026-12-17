/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common
public import Benchmarks.Kernel.Host.TableLayouts

/-!
# The tuner of the host

`Host.Tuning.tuner`: measures, on this machine, **NumLean's generic loops** (`instTensorRingOpsOfArrayType`) and
**the compiled kernels** (`Host.tensorRingOps32`, `Host.tensorRingOps64`) for every method of `TensorRingOps`, and
the exact dispatches of the scatter-add and of `copySlice` against NumLean's loops (`moveOps`, class `fast`), at
both precisions, through layouts of the classes of `Host.Tuning.Cls`, at sizes that grow by factors of `1.5` and
`4/3`, and writes the breakpoints of a tuning file (`Host/Tuning.lean`). The entry `gemmPack` compares two
variants of the kernels instead: the matrix product with `B` read in place and with `B` packed into panels first
(`measurePack`; its "generic" column is the unpacked product). The entry `gemmRowBlock` is the size of the
blocks of rows of tiles of the packed product, the fastest of `rowBlockSizes` at `rowBlockN` (`rowBlockRows`; its raw
lines: the size, the time of one block, the time of the size).

**The breakpoint of a method and a class** is the measured work (or none: always the generic loop) of least loss:
the sum over the measured sizes of the log of the slowdown of the chosen implementation against the faster one
(`breaks`). The generic loops and the compiled kernels are measured at each size one after the other
(`measureWith`). `NUMLEAN_TUNE_RAW=<file>` writes every measurement to that file (`rawLines`), for the tuning data
of `Benchmarks/Tuning/`. The layouts (from `Benchmarks/Kernel/Host/TableLayouts.lean`):

| class | vectors | matrices | matrix products |
|---|---|---|---|
| `fast` | `Layout.rowMajor h(n)` | `Layout.rowMajor h(n, n)` | row-major, no batch |
| `strided` | `stride2 n` | `subMatrix n`, the vectors by `stride2 n` | `subMatrix n`, no batch |
| `many` | `Layout.rowMajor (colShape n)` | – | – |
| `other` | `Layout.colMajor h(n/4, 2, 2)` (three axes) | – | – |

**The complex scalars** (`Complex32`, `Complex64`): the same methods of `TensorRingOps` through the contiguous
layouts (the class `fast`; the complex dispatch reads only the floor of every method, `Host.Choice.ofFloors`),
NumLean's generic loops against `Host.Cx.tensorRingOps32`, `Host.Cx.tensorRingOps64`; the lines `c32 …`, `c64 …`.
`gemmCols`, `gemvRows` and the real action (`realScal`, `realAxpy`) are not measured.

The entries that are not measured (`many` and `other` of the matrix methods, a batch of products, `strided` of
`ger`) are not in the file and keep their default value. With `NUMLEAN_TUNE_MAX_CALL_MS=<ms>` (the time budget of
`Benchmarks/Tuning/collect.sh`) the sizes of the vectors, of the matrices, of `gemmPack` and the measurement of
`gemmRowBlock` stop at the first one that the last measured size predicts longer than `<ms>` per call (lines
`# skipped …` in the raw measurements; the breakpoints are chosen over the measured sizes, the entries not measured
keep their default). The time of a call is the best of three loops of at least a millisecond. The whole run takes
about a minute.

**Two phases, two regimes** (`tune`). The tuner runs **unpinned**:

* **the serial phase** (`tuneSerial`): everything above, the tables of one thread and the entries `gemmPack` and
  `gemmRowBlock` of the serial regime of the matrix product, in a child process of the tuner (`serialChild`) with
  `NUMLEAN_THREADS=1` (no thread is created; every product is in the serial regime, `Ops.GemmTune.parallel`) that
  pins itself to one core (`NUMLEAN_TUNE_CORE`, default `3`; `Host.Par.pinCaller`);
* **the parallel phase** (`tunePar`, unpinned, on every CPU the tuner may use). A launch takes its team from its work and
  from the threads of the process (`Host.Jit.launchTeam`), so a team is measured by a child process with that number of threads
  (`teamChild`, `NUMLEAN_THREADS`): the teams `1`, `2`, `4`, half of the performance cores and all of them (`teamGrid`), at both
  precisions (`tuneParScalar`, `par32`, `par64`):
  * **the floor of the parallel regime** of the matrix product (`gemm fast`, the compute-bound end point of `Host.Tuning.Sched`): the
    product with `B` read in place at the sizes `parSizes`; the floor and the team of least loss against the fastest team
    at every size (`bestPoint`); the team written relative to the machine (`teamWord`: all the performance cores `cores`,
    those of an L3 domain `l3`, else a count). Below the work at which a launch takes a second thread the teams are the
    calling thread, so their times tie and the floor is not below it;
  * **`gemmRowBlockPar`**: the packed product at a footprint of `B` of twice the L3 cache of a domain, one block
    against the blocks of `rowBlockParSizes` (the fastest if more than 3% faster than one block), on all threads;
  * **`gemmPackPar`**: the product with `B` in place against the packed one at the footprints `packParPcts` of the L3 cache of a
    domain (`nOfFootprint`), the breakpoint of least loss (`breaks`) in percent; when the packed product never wins,
    twice the largest footprint measured (a guess beyond the data, so that a very large product still packs).
  The raw lines are `prec par <kind> <n> <team> <ns>` (`gemmRowBlockPar`: the size of block instead of the team;
  `gemmPackPar`: the percent, `n`, the time in place and the packed time).

**The load of the machine.** The tuner waits up to a minute for a load average of at most `NUMLEAN_TUNE_MAX_LOAD`
(default `2`) and stops with an error when the machine stays busier (`waitQuiet`). During the parallel phase it
counts the CPUs that other processes keep busy (`cpuSample`, `othersBusy`: `/proc/stat` less the time of the tuner
itself); a series of one precision during which they kept more than `NUMLEAN_TUNE_MAX_OTHERS` (default `1`) busy is
measured again after 5 s, and if it is still disturbed **the schedules are not measured**: the file says so in a
comment and keeps the default ones (a schedule never changes a bit, a wrong one costs speed). The serial phase
records the same count in the raw file. `NUMLEAN_TUNE_PAR_ONLY=1`: the parallel phase only (the file has no serial
lines; for the measurement of the schedules alone).

**The machine.** The file starts with the line `machine …` (`machineDescriptor`: the model of the CPU, its vector
features and the topology of the machine, `Host.Par.describeMachine`, whatever the affinity of the tuner). The tuner also reports when the table of the
build that runs it was tuned on another machine (`foreignReport`): such a table is accepted (a table never changes
a result, only speed), but its thresholds were measured elsewhere.
-/

@[expose] public section

namespace NumLean.Tools.Tune.Host

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host
open NumLean.Benchmarks.Host NumLean.Benchmarks.Host.Table

/-- **The time of one call of `f`** in nanoseconds: the number of calls is doubled until a loop takes a
millisecond, then the best of three loops (`Benchmarks.Host.timeCall`). The state goes through every call. -/
@[specialize] def time {α : Type} (init : α) (f : α → α) (sink : α → Float) : IO Float := do
  let (best, x, _) ← timeCall 3 init f (calib := 1e6) (budget := 0)
  -- keeps the result alive
  if sink x == 1.2345e300 then IO.eprintln "."
  return best

/-- One measurement: the method, the class, the work, the time. -/
abbrev Row := Tuning.Op × Tuning.Cls × Nat × Float

/-- The cap on one call in ns (`NUMLEAN_TUNE_MAX_CALL_MS`; `0`: none), the time budget of
`Benchmarks/Tuning/collect.sh`: a series of sizes stops growing at the first size that the last measured one
predicts longer than it (`cappedNext`). -/
initialize maxCallNs : IO.Ref Float ← IO.mkRef 0

/-- What the cap cut since the last `takeSkipped`. -/
initialize skippedRef : IO.Ref (List String) ← IO.mkRef []

/-- Whether the cap cuts the size `n` of a series whose last measured size `n'` had a slowest call of `t` ns
(`last`), a call growing as `(n / n') ^ e`; a cut is noted as `what`. -/
def cappedNext (last : Option (Nat × Float)) (n e : Nat) (what : String) : IO Bool := do
  let cap ← maxCallNs.get
  match last with
  | some (n', t) =>
    let p := t * Float.pow (n.toFloat / n'.toFloat) e.toFloat
    if cap > 0 && p > cap then
      skippedRef.modify (· ++ [s!"{what}: call-cap (predicted {(p / 1e6).toUInt64} ms > {(cap / 1e6).toUInt64} ms)"])
      return true
    return false
  | none => return false

/-- The slowest call of some rows. -/
def slowest (rs : List Row) : Float := rs.foldl (fun m (_, _, _, t) => max m t) 0

section

-- the methods of `TensorRingOps` need only a ring with a conjugation: the same code measures the complex scalars
variable {R Rs : Type} [RingOps R] [Star R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [inst : TensorRingOps Rs R]

/-- **The methods on vectors at `n` entries of the class `cls`**, through the layout `L` of every operand, and from
`src` to `dst` for `tensorAxpySelf`. -/
@[inline] def vecOps (ofFloat : Float → R) (toFloat : R → Float) (cls : Tuning.Cls) (n : Nat)
    {r : Rank} (shape : Shape r) {N M : Nat} (L : Layout shape h(N)) (hL : L.Injective)
    (src dst : Layout shape h(M)) (hdst : dst.Injective) (hdis : Disjoint src.range dst.range) : IO (List Row) := do
  let a : R := ofFloat 0.001
  let one : R := ofFloat (1.0 + (← IO.rand 0 0).toFloat)
  let x : R^[N] := mk ofFloat N 1
  let y : R^[N] := mk ofFloat N 2
  let ones : R^[N] := Tensor.ofFn fun _ => one
  let tSum ← time (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorSum x L)) id
  let tDot ← time (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorDot x L y L)) id
  let tAxpy ← time (mk ofFloat N 2) (fun y => TensorRingOps.tensorAxpy a x L y L hL) (first toFloat)
  let tSelf ← time (mk ofFloat M 5) (fun d => TensorRingOps.tensorAxpySelf a d src dst hdst hdis) (first toFloat)
  let tScal ← time (mk ofFloat N 2) (fun y => TensorRingOps.tensorScal one y L hL) (first toFloat)
  let tMul ← time (mk ofFloat N 2) (fun y => TensorRingOps.tensorMul ones L y L hL) (first toFloat)
  return [(.sum, cls, n, tSum), (.dot, cls, n, tDot), (.axpy, cls, n, tAxpy), (.axpySelf, cls, n, tSelf),
    (.scal, cls, n, tScal), (.mul, cls, n, tMul)]

/-- The methods on vectors at `n` entries (a multiple of `4`) for every class. -/
@[specialize] def vecAll (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO (List Row) := do
  let n := n0 + (← IO.rand 0 0)
  let fast ← vecOps ofFloat toFloat .fast n0 h(n) (Layout.rowMajor h(n))
    (FinHTupleMap.Lemmas.injective_rowMajorMap h(n))
    (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega)) (Layout.contiguous1D n (by omega))
    (FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)) (halves_disjoint n)
  let strided ← vecOps ofFloat toFloat .strided n0 h(n) (stride2 n) (stride2_injective n) (stride2Lo n)
    (stride2Hi n) (stride2Hi_injective n) (stride2_disjoint n)
  let shape := colShape n
  let Lr : Layout shape h(shape.numel) := Layout.rowMajor shape
  let many ← vecOps ofFloat toFloat .many n0 shape Lr (FinHTupleMap.Lemmas.injective_rowMajorMap shape)
    (halfLo Lr) (halfHi Lr) (halfHi_injective (FinHTupleMap.Lemmas.injective_rowMajorMap shape)) (half_disjoint Lr)
  -- the class `other`: a column-major layout of three axes (a matrix stored by columns, two axes, is consecutive
  -- memory for the sums and dot products, `Layout.isColDense`, so it is not of this class)
  let shape3 : Shape (.prod .leaf (.prod .leaf .leaf)) := if n < 4 then h(n, 1, 1) else h(n / 4, 2, 2)
  let Lc : Layout shape3 h(shape3.numel) := Layout.colMajor shape3
  let other ← vecOps ofFloat toFloat .other n0 shape3 Lc (colMajor_injective shape3) (halfLo Lc) (halfHi Lc)
    (halfHi_injective (colMajor_injective shape3)) (half_disjoint Lc)
  return fast ++ strided ++ many ++ other

/-- **The matrix methods on `n x n` matrices of the class `cls`**: every matrix through `amap`, every vector
through `vmap`; the products without a batch. `ger` only for the class `fast` (every matrix is of that class for
it). -/
@[inline] def matOps (ofFloat : Float → R) (toFloat : R → Float) (cls : Tuning.Cls) (n0 n : Nat) (products : Bool)
    {AN XN : Nat} (amap : Layout (h(n).prod h(n)) h(AN)) (hamap : amap.Injective)
    (vmap : Layout h(n) h(XN)) (hvmap : vmap.Injective) : IO (List Row) := do
  let a : R := ofFloat 0.001
  let half : R := ofFloat 0.5
  let A : R^[AN] := mk ofFloat AN 3
  let B : R^[AN] := mk ofFloat AN 4
  let x : R^[XN] := mk ofFloat XN 1
  let y : R^[XN] := mk ofFloat XN 2
  let w := n0 * n0
  let mut rows : List Row := []
  let tGemv ← time (mk ofFloat XN 2)
    (fun y => TensorRingOps.tensorGemv false a (some half) A amap x vmap y vmap hvmap) (first toFloat)
  let tNew ← time (0 : Float)
    (fun acc => acc + first toFloat (TensorRingOps.tensorGemvNew false a A amap x vmap)) id
  rows := rows ++ [(.gemv, cls, w, tGemv), (.gemvNew, cls, w, tNew)]
  if cls == .fast then
    let tGer ← time (mk ofFloat AN 3) (fun A => TensorRingOps.tensorGer a x vmap y vmap A amap hamap) (first toFloat)
    rows := rows ++ [(.ger, cls, w, tGer)]
  if products then
    let pmap := amap.unitBatch
    have hpmap : pmap.Injective := FinHTupleMap.Lemmas.injective_unitBatch hamap
    let tGemm ← time (mk ofFloat AN 6)
      (fun C => TensorRingOps.tensorGemm false false a (some half) A pmap B pmap C pmap hpmap) (first toFloat)
    let tGemmNew ← time (0 : Float)
      (fun acc => acc + first toFloat (TensorRingOps.tensorGemmNew false false a A pmap B pmap)) id
    rows := rows ++ [(.gemm, cls, w * n0, tGemm), (.gemmNew, cls, w * n0, tGemmNew)]
  return rows

/-- The matrix methods on `n x n` matrices, of the classes `fast` and `strided`. -/
@[specialize] def matAll (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) (products : Bool) :
    IO (List Row) := do
  let n := n0 + (← IO.rand 0 0)
  let fast ← matOps ofFloat toFloat .fast n0 n products (Layout.rowMajor (h(n).prod h(n)))
    (FinHTupleMap.Lemmas.injective_rowMajorMap _) (Layout.rowMajor h(n)) (FinHTupleMap.Lemmas.injective_rowMajorMap h(n))
  let strided ← matOps ofFloat toFloat .strided n0 n products (subMatrix n) (subMatrix_injective n) (stride2 n)
    (stride2_injective n)
  return fast ++ strided

end

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- **The data movement at `n0` entries** (a multiple of `4`), the class `fast` of the keys `scatterAdd` and
`copySlice`: the scatter-add of the sums of the rows of a row-major `n0/4 x 4` matrix (`dst[i] += src[i, j]`), and
`copySlice` of a column-major `n0/4 x 4` matrix into a row-major one (a transpose); both are calls that the
launches serve. `compiled`: the dispatches of the host from the threshold `0` (`Host.scatterAddAuto`,
`Host.copySliceAuto`); otherwise NumLean's loops. -/
@[specialize] def moveOps (ofFloat : Float → R) (toFloat : R → Float) (compiled : Bool) (n0 : Nat) : IO (List Row) := do
  let a := n0 / 4 + (← IO.rand 0 0)
  let src : R^[(h(a, 4)).numel] := mk ofFloat _ 3
  let rm : Layout h(a, 4) h((h(a, 4)).numel) := FinHTupleMap.rowMajorMap h(a, 4)
  let cm : Layout h(a, 4) h((h(a, 4)).numel) := FinHTupleMap.colMajorMap h(a, 4)
  have hrm : rm.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  let rows := FinHTupleMap.fstMap h(a) h(4)
  let tScatter ←
    if compiled then time (mk ofFloat a 5) (fun d => Host.scatterAddAuto 0 src rm d rows) (first toFloat)
    else time (mk ofFloat a 5) (fun d => ArrayType.tensorScatterAdd src rm d rows) (first toFloat)
  let tCopy ←
    if compiled then time (mk ofFloat _ 6) (fun d => Host.copySliceAuto 0 src cm d rm hrm) (first toFloat)
    else time (mk ofFloat _ 6) (fun d => ArrayType.copySlice src cm d rm hrm) (first toFloat)
  return [(.scatterAdd, .fast, n0, tScatter), (.copySlice, .fast, n0, tCopy)]

end

/-- The sizes of the vectors (multiples of `4`). -/
def vecSizes : List Nat :=
  [4, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512, 768, 1024, 1536, 2048, 3072, 4096, 6144, 8192,
    12288, 16384, 24576, 32768, 65536, 131072]

/-- The sizes `n` of the matrices `n x n`; the products up to `128`. -/
def matSizes : List Nat := [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128, 192, 256, 384, 512]

/-- The loss of a breakpoint on measurements `(work, generic, compiled)`: the sum over the measured works of
`log (chosen / best)`, where `chosen` is the compiled kernel from the work `b` on (`some b`) and the generic loop
below it (everywhere for `none`). `0` when the breakpoint chooses the faster one at every work. -/
def breakLoss (ms : Array (Nat × Float × Float)) (b : Option Nat) : Float :=
  ms.foldl (init := 0) fun acc (w, g, c) =>
    let t := match b with
      | some b => if w ≥ b then c else g
      | none => g
    acc + Float.log (t / min g c)

/-- **The breakpoint of one method and class** from its measurements, `(work, generic, compiled)`: of the measured
works and "never", the one of **least loss** (`breakLoss`: the summed log of the slowdown against the faster
implementation at every measured work). On a tie the larger breakpoint (the generic loop longer) wins.

Not "the smallest work from which the compiled kernel wins at every larger work" (the rule before 2026-11-22):
where both are bound by memory they are within the noise of each other, and one large size at which the compiled
kernel lost by a percent moved that breakpoint far up or removed it (on an i7-9750H `f32 axpySelf strided` came
out `24576` although the compiled kernel is 1.7 times faster from `1000` on; `Benchmarks/Tuning/README.md`). -/
def breaks (ms : List (Nat × Float × Float)) : Tuning.Breaks :=
  let ms := ms.toArray.qsort (fun a b => a.1 < b.1)
  -- candidates from "never" down to the smallest work; a candidate replaces the best only when clearly better
  let cands : List (Option Nat) := ms.toList.reverse.map fun (w, _, _) => some w
  let best := cands.foldl (init := ((none : Option Nat), breakLoss ms none)) fun (bb, bl) b =>
    let l := breakLoss ms b
    if l < bl - 1e-3 then (b, l) else (bb, bl)
  match best.1 with
  | some w => #[(w, 1)]
  | none => #[]

/-- The sizes `n` of the products `n x n x n` at which the packing of `B` is measured (`packRows`). -/
def packSizes : List Nat := [24, 32, 48, 64, 96, 128, 160, 192, 256, 320, 384, 512]

/-- **The packing of `B` in the matrix product** at `n x n x n` (row-major operands, no batch): `Host.gemmNew`
with `B` read in place (`packFrom := never`, the variant `0` of the entry `gemmPack`) and with `B` packed into
panels (`packFrom := 0`, the variant `1`), one right after the other. The same bits either way
(`Host.Lemmas.gemmNew_eq`). -/
@[specialize] def packRows {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] (L : Ops.GemmTune) (ofFloat : Float → R)
    (toFloat : R → Float) (n0 : Nat) : IO (Row × Row) := do
  let n := n0 + (← IO.rand 0 0)
  let A : R^[(h(n).prod h(n)).numel] := mk ofFloat _ 3
  let B : R^[(h(n).prod h(n)).numel] := mk ofFloat _ 4
  let a : R := ofFloat 0.001
  let pmap := (Layout.rowMajor (h(n).prod h(n))).unitBatch
  let plain : Ops.GemmTune := { L with packFrom := Host.Tuning.never }
  let packed : Ops.GemmTune := { L with packFrom := 0 }
  let tPlain ← time (0 : Float) (fun acc => acc + first toFloat (Host.gemmNew plain a A pmap B pmap)) id
  let tPacked ← time (0 : Float) (fun acc => acc + first toFloat (Host.gemmNew packed a A pmap B pmap)) id
  let w := n0 * n0 * n0
  return ((.gemmPack, .fast, w, tPlain), (.gemmPack, .fast, w, tPacked))

/-- The packing of `B` at every size of `packSizes`, at `Float32` (`f32`) or `Float64`: the rows of the variant
`0` (unpacked) and `1` (packed). -/
def measurePack (f32 : Bool) : IO (List Row × List Row) := do
  let mut g : List Row := []
  let mut c : List Row := []
  let mut last : Option (Nat × Float) := none
  for n in packSizes do
    if ← cappedNext last n 3 s!"gemmPack {n}^3" then break
    let (p, q) ← if f32 then packRows Host.gemmTune32 Float.toFloat32 Float32.toFloat n else packRows Host.gemmTune64 id id n
    g := g ++ [p]
    c := c ++ [q]
    last := some (n, slowest [p, q])
  return (g, c)

/-- The rows of tiles per block (`gemmRowBlock`) that the tuner tries, besides one block (`never`). -/
def rowBlockSizes : List Nat := [8, 16, 32, 64]

/-- The size `n` of the product `n x n x n` at which the blocks of rows are measured: large enough that the rows
of `A` do not stay in the cache from one panel of `B` to the next (one block: all of `A` read once per panel). -/
def rowBlockN : Nat := 1536

/-- **The blocks of rows of the packed matrix product** (`gemmRowBlock`): `Host.gemmNew` at
`rowBlockN x rowBlockN x rowBlockN` (row-major operands, `B` packed) with one block of every row of tiles and with
the blocks of `rowBlockSizes`, one right after the other. The same bits for every size of block
(`Host.Lemmas.gemmNew_eq`). The rows: work the size of block (`never` for one block), the time of one block,
the time of the size. -/
@[specialize] def rowBlockRows {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] (L : Ops.GemmTune) (ofFloat : Float → R)
    (toFloat : R → Float) : IO (List (Nat × Float)) := do
  let n := rowBlockN
  let A : R^[(h(n).prod h(n)).numel] := mk ofFloat _ 3
  let B : R^[(h(n).prod h(n)).numel] := mk ofFloat _ 4
  let a : R := ofFloat 0.001
  let pmap := (Layout.rowMajor (h(n).prod h(n))).unitBatch
  let mut out : List (Nat × Float) := []
  for mb in Host.Tuning.never :: rowBlockSizes do
    let L' : Ops.GemmTune := { L with packFrom := 0, rowBlock := mb }
    let t ← time (0 : Float) (fun acc => acc + first toFloat (Host.gemmNew L' a A pmap B pmap)) id
    out := out ++ [(mb, t)]
  return out

/-- **The line of `gemmRowBlock`** from the times of `rowBlockRows`: the fastest size of block, if it is more than
3% faster than one block (else no line: the default, one block), and the raw lines. -/
def rowBlockLine (prec : String) (ts : List (Nat × Float)) : String × String :=
  let t0 := (ts.head?.map (·.2)).getD 0
  let best := ts.foldl (init := (Host.Tuning.never, t0)) fun (b, tb) (mb, t) => if t < tb then (mb, t) else (b, tb)
  let line := if best.1 != Host.Tuning.never && best.2 < 0.97 * t0 then
      s!"{prec} gemmRowBlock fast {best.1}:1\n" else ""
  let raw := String.join (ts.map fun (mb, t) => s!"{prec} gemmRowBlock fast {mb} {t0} {t}\n")
  (line, raw)

/-- One implementation's three families of measurements: vectors, matrices, data movement. -/
structure Impl where
  vec : Nat → IO (List Row)
  mat : Nat → Bool → IO (List Row)
  move : Nat → IO (List Row)

/-- **The measurements of the generic loops and of the compiled kernels, interleaved**: at every size first the
one and then the other, so that both see the same state of the machine (the clock of a laptop drifts with its
temperature over the minutes of a run; measuring one implementation after the other biased the comparison). -/
def measureWith (gen comp : Impl) : IO (List Row × List Row) := do
  let mut g : List Row := []
  let mut c : List Row := []
  let mut last : Option (Nat × Float) := none
  for n in vecSizes do
    if ← cappedNext last n 1 s!"vectors {n}" then break
    let (gv, gm, cv, cm) := (← gen.vec n, ← gen.move n, ← comp.vec n, ← comp.move n)
    g := g ++ gv ++ gm
    c := c ++ cv ++ cm
    last := some (n, slowest (gv ++ gm ++ cv ++ cm))
  last := none
  for n in matSizes do
    if ← cappedNext last n (if n ≤ 128 then 3 else 2) s!"matrices {n}" then break
    let (gr, cr) := (← gen.mat n (decide (n ≤ 128)), ← comp.mat n (decide (n ≤ 128)))
    g := g ++ gr
    c := c ++ cr
    last := some (n, slowest (gr ++ cr))
  return (g, c)

/-- The measurements of one precision (`f32` or not): the generic loops and the compiled kernels. -/
def measureAll (f32 : Bool) : IO (List Row × List Row) :=
  if f32 then
    measureWith
      { vec := vecAll (R := Float32) (inst := instTensorRingOpsOfArrayType) Float.toFloat32 Float32.toFloat
        mat := matAll (R := Float32) (inst := instTensorRingOpsOfArrayType) Float.toFloat32 Float32.toFloat
        move := moveOps (Rs := Buffer Float32) Float.toFloat32 Float32.toFloat false }
      { vec := vecAll (inst := Host.tensorRingOps32) Float.toFloat32 Float32.toFloat
        mat := matAll (inst := Host.tensorRingOps32) Float.toFloat32 Float32.toFloat
        move := moveOps (Rs := Buffer Float32) Float.toFloat32 Float32.toFloat true }
  else
    measureWith
      { vec := vecAll (R := Float64) (inst := instTensorRingOpsOfArrayType) id id
        mat := matAll (R := Float64) (inst := instTensorRingOpsOfArrayType) id id
        move := moveOps (Rs := Buffer Float64) id id false }
      { vec := vecAll (inst := Host.tensorRingOps64) id id
        mat := matAll (inst := Host.tensorRingOps64) id id
        move := moveOps (Rs := Buffer Float64) id id true }

/-- A complex number from a float: the float, and half of it as the imaginary part. -/
def c32 (x : Float) : Complex32 := ⟨x.toFloat32, (0.5 * x).toFloat32⟩

/-- A complex number from a float (see `c32`). -/
def c64 (x : Float) : Complex64 := ⟨x, 0.5 * x⟩

/-- The measurements of a complex scalar (`c32` or not) by NumLean's generic loops and by the compiled kernels
(`Host.Cx.tensorRingOps32`, `Host.Cx.tensorRingOps64`), interleaved: the methods of `TensorRingOps` only. -/
def measureComplex (is32 : Bool) : IO (List Row × List Row) :=
  let none3 : Nat → IO (List Row) := fun _ => pure []
  if is32 then
    measureWith
      { vec := vecAll (R := Complex32) (inst := instTensorRingOpsOfArrayType) c32 (·.re.toFloat)
        mat := matAll (R := Complex32) (inst := instTensorRingOpsOfArrayType) c32 (·.re.toFloat), move := none3 }
      { vec := vecAll (inst := Host.Cx.tensorRingOps32) c32 (·.re.toFloat)
        mat := matAll (inst := Host.Cx.tensorRingOps32) c32 (·.re.toFloat), move := none3 }
  else
    measureWith
      { vec := vecAll (R := Complex64) (inst := instTensorRingOpsOfArrayType) c64 (·.re)
        mat := matAll (R := Complex64) (inst := instTensorRingOpsOfArrayType) c64 (·.re), move := none3 }
      { vec := vecAll (inst := Host.Cx.tensorRingOps64) c64 (·.re)
        mat := matAll (inst := Host.Cx.tensorRingOps64) c64 (·.re), move := none3 }

/-- The raw measurements of one scalar as lines `prec op class work generic_ns compiled_ns`, for the file that
`NUMLEAN_TUNE_RAW` names (`Benchmarks/Tuning/`: the breakpoint rule can be judged again on them offline). -/
def rawLines (prec : String) (gen comp : List Row) : String := Id.run do
  let mut out := ""
  for (op, cls, w, tg) in gen do
    if let some (_, _, _, tc) := comp.find? fun (o, c, w', _) => o == op && c == cls && w' == w then
      out := out ++ s!"{prec} {op.name} {cls.name} {w} {tg} {tc}\n"
  return out

/-- The lines of one scalar `prec` of a tuning file from its measurements by the generic loops and by the compiled
kernels: every measured method and class of `classes`. -/
def lines (prec : String) (classes : List Tuning.Cls) (gen comp : List Row) : String := Id.run do
  let mut out := ""
  for op in Tuning.Op.all do
    for cls in classes do
      let g := gen.filter fun (o, c, _, _) => o == op && c == cls
      if g.isEmpty then continue
      let ms := g.filterMap fun (_, _, w, tg) =>
        (comp.find? fun (o, c, w', _) => o == op && c == cls && w' == w).map fun (_, _, _, tc) => (w, tg, tc)
      let b := breaks ms
      out := out ++ s!"{prec} {op.name} {cls.name}" ++ (if b.isEmpty then "" else " " ++ b.toText) ++ "\n"
  return out

/-- The vector features of the CPU that the kernels care about (the flags of `/proc/cpuinfo`), comma-separated. -/
def vectorFeatures : IO String := do
  let wanted := ["sse4_2", "avx", "avx2", "fma", "avx512f", "avx512vl", "avx512bw", "avx512dq", "neon", "asimd", "sve"]
  try
    let text ← IO.FS.readFile "/proc/cpuinfo"
    let fl := (text.splitOn "\n").find? (fun l => l.startsWith "flags" || l.startsWith "Features")
    let have_ := match fl with
      | some l => ((l.splitOn ":").getD 1 "").splitOn " "
      | none => []
    return ",".intercalate (wanted.filter have_.contains)
  catch _ => return ""

/-- **The machine descriptor of this machine**, the content of the line `machine …` of a tuning file: `model=` the
model of the CPU (spaces as `_`), `features=` its vector features, and its topology (`Host.Par.describeMachine`:
every online CPU, cores, SMT, L3 domains and caches, NUMA nodes; not the affinity of this process, so a tuner
pinned to one core records the machine). -/
def machineDescriptor : IO String := do
  let model := (← Host.Tuning.device).map fun c => if c == ' ' then '_' else c
  return s!"model={model} features={← vectorFeatures} {← (Host.Par.describeMachine : BaseIO String)}"

/-- The words of a descriptor that describe the hardware (the model, the features, the CPUs and cores, SMT, the L3
domains and caches): what two descriptors of one machine share (`machineDescriptor` ignores the affinity and the
quota of the process). -/
def hardwareWords (d : String) : List String :=
  (d.splitOn " ").filter fun w =>
    ["model=", "features=", "cpus=", "cores=", "smt=", "l2=", "l3=", "l3_domains=", "hybrid="].any (w.startsWith ·)

/-- **Whether the table of this build was tuned on another machine**: a message for the tuner's output; `none` when
the table records this machine. The default tables were tuned on no machine (their thresholds were measured on the
machines that `Host/Tuning.lean` names). -/
def foreignReport : IO (Option String) := do
  let here ← machineDescriptor
  let built := Host.Tuning.current.machine
  if built.isEmpty then
    return some s!"the tables of this build are the default tables (no machine recorded); this machine: {here}"
  if hardwareWords built == hardwareWords here then return none
  return some s!"the tables of this build were tuned on another machine ({built}); this machine: {here}. \
    They are used as they are (a table changes the speed only, never a result)"

/-! ### The serial phase -/

/-- **The serial phase**: the tables of the generic loops against the compiled kernels, `gemmPack` and
`gemmRowBlock`, measured on one thread: the lines of the four scalars (no header) and the raw measurements. Run in
a child process with `NUMLEAN_THREADS=1`, pinned to one core (`tune`). -/
def tuneSerial : IO (String × String) := do
  if let some v ← IO.getEnv "NUMLEAN_TUNE_MAX_CALL_MS" then
    maxCallNs.set ((v.toNat?.getD 0).toFloat * 1e6)
  let threads ← (Host.Par.threads : BaseIO UInt32)
  if threads > 1 then
    IO.eprintln s!"numleanTune: the serial phase may use {threads} threads here (it is meant to run with \
      NUMLEAN_THREADS=1)"
  let mut out := ""
  let mut raw := ""
  for (prec, f32) in [("f32", true), ("f64", false)] do
    IO.eprintln s!"numleanTune: host {prec}: the generic loops and the compiled kernels"
    let (gen, comp) ← measureAll f32
    IO.eprintln s!"numleanTune: host {prec}: the matrix product with B packed and not"
    let (pgen, pcomp) ← measurePack f32
    out := out ++ lines prec Tuning.Cls.all (gen ++ pgen) (comp ++ pcomp)
    raw := raw ++ rawLines prec (gen ++ pgen) (comp ++ pcomp)
    IO.eprintln s!"numleanTune: host {prec}: the blocks of rows of the packed matrix product"
    -- predicted from the largest packed product measured
    let lastPack := (pcomp.getLast?).map fun (_, _, w, t) => (Float.cbrt w.toFloat |>.round.toUInt64.toNat, t)
    let ts ← if ← cappedNext lastPack rowBlockN 3 s!"gemmRowBlock {rowBlockN}^3" then pure []
      else if f32 then rowBlockRows Host.gemmTune32 Float.toFloat32 Float32.toFloat else rowBlockRows Host.gemmTune64 id id
    let (l, r) := rowBlockLine prec ts
    out := out ++ l
    raw := raw ++ r
    raw := raw ++ String.join ((← skippedRef.modifyGet fun s => (s, [])).map (s!"# skipped {prec} " ++ · ++ "\n"))
  -- the complex scalars choose by size only: the class `fast` (contiguous operands); `gemmCols` and `gemvRows`
  -- are not measured and keep their defaults
  for (prec, is32) in [("c32", true), ("c64", false)] do
    IO.eprintln s!"numleanTune: host {prec}: the generic loops and the compiled kernels"
    let (gen, comp) ← measureComplex is32
    out := out ++ lines prec [.fast] gen comp
    raw := raw ++ rawLines prec gen comp
    raw := raw ++ String.join ((← skippedRef.modifyGet fun s => (s, [])).map (s!"# skipped {prec} " ++ · ++ "\n"))
  return (out, raw)

/-! ### The load of the machine -/

/-- A decimal number such as `0.38` or `2` (`none` otherwise). -/
def parseDec (s : String) : Option Float :=
  match s.trimAscii.toString.splitOn "." with
  | [a] => a.toNat?.map (·.toFloat)
  | [a, b] => do
    let x ← a.toNat?
    let y ← b.toNat?
    pure (x.toFloat + y.toFloat / Float.pow 10 b.length.toFloat)
  | _ => none

/-- The load average of the last minute (`/proc/loadavg`), `0` when it cannot be read. -/
def loadAvg1 : IO Float := do
  try
    let t ← IO.FS.readFile "/proc/loadavg"
    return ((Tuning.words t).head? >>= parseDec).getD 0
  catch _ => return 0

/-- **A sample of the CPU time of the machine and of this process** (in the ticks of the kernel): the busy time of
every CPU (`/proc/stat`: user, nice, system, irq, softirq, steal), the total time of every CPU, and the user and
system time of this process, every thread included, and of its children that it waited for (`/proc/self/stat`: utime,
stime, cutime, cstime). The teams of the parallel phase are measured by child processes (`measureTeam`), which are not
other processes. -/
structure CpuSample where
  busy : Nat
  total : Nat
  self : Nat

/-- The current `CpuSample`; zeros when `/proc` cannot be read. -/
def cpuSample : IO CpuSample := do
  try
    let st ← IO.FS.readFile "/proc/stat"
    let first := ((st.splitOn "\n").head?.getD "")
    let ws := (Tuning.words first).drop 1 |>.map fun w => w.toNat?.getD 0
    let total := ws.foldl (· + ·) 0
    let idle := ws.getD 3 0 + ws.getD 4 0
    let me ← IO.FS.readFile "/proc/self/stat"
    -- the fields after the name of the program (in parentheses, which may contain spaces): state is field 3
    let after := (me.splitOn ")").getLast?.getD ""
    let fs := Tuning.words after
    let field (i : Nat) := (fs.getD i "0").toNat?.getD 0
    let self := field 11 + field 12 + field 13 + field 14
    return { busy := total - idle, total, self }
  catch _ => return { busy := 0, total := 0, self := 0 }

/-- **The CPUs that other processes kept busy between two samples**, in units of one CPU: the busy time of the
machine less the time of this process, over the elapsed time of one CPU (`total / cpus`). -/
def othersBusy (a b : CpuSample) (cpus : Nat) : Float :=
  let dt := (b.total - a.total).toFloat
  if dt ≤ 0 then 0 else
    let others := (b.busy - a.busy).toFloat - (b.self - a.self).toFloat
    max 0 (others / dt * cpus.toFloat)

/-- The load average above which the tuner does not measure (`NUMLEAN_TUNE_MAX_LOAD`, default `2`), and the CPUs
that other processes may keep busy during a measurement of several threads (`NUMLEAN_TUNE_MAX_OTHERS`, default
`1`). -/
def loadLimits : IO (Float × Float) := do
  let rd (v : String) (d : Float) : IO Float := do
    return ((← IO.getEnv v) >>= parseDec).getD d
  return (← rd "NUMLEAN_TUNE_MAX_LOAD" 2, ← rd "NUMLEAN_TUNE_MAX_OTHERS" 1)

/-- **Waits for a quiet machine**: until the load average of the last minute is at most `limit`, for at most
`waitS` seconds (checked every 5 s); whether it is. -/
def waitQuiet (limit : Float) (waitS : Nat := 60) : IO Bool := do
  for _ in [0:waitS / 5 + 1] do
    let l ← loadAvg1
    if l ≤ limit then return true
    IO.eprintln s!"numleanTune: the load average is {l} (more than {limit}): waiting"
    IO.sleep 5000
  return (← loadAvg1) ≤ limit

/-! ### The parallel phase: the schedules and the regime of the matrix product -/

/-- The machine as the pool of this process sees it (`Host.Par.describe`): logical CPUs, cores, performance cores,
cores of the largest L3 domain, the L3 cache of the smallest domain (bytes). -/
structure Topo where
  cpus : Nat
  cores : Nat
  perf : Nat
  l3cores : Nat
  l3min : Nat

/-- The value of the word `key=…` of a descriptor. -/
def descNat (d key : String) : Nat :=
  ((Tuning.words d).findSome? fun w =>
    if w.startsWith (key ++ "=") then (w.drop (key.length + 1)).toString.toNat? else none).getD 0

/-- The topology of this process. -/
def topo : IO Topo := do
  let d ← (Host.Par.describe : BaseIO String)
  return { cpus := max 1 (descNat d "cpus"), cores := max 1 (descNat d "cores"), perf := max 1 (descNat d "perf_cores")
           l3cores := max 1 (descNat d "l3_cores"), l3min := descNat d "l3_min" }

/-- **The teams the tuner measures**: `1`, `2`, `4`, half of the performance cores and all of them (a coarse grid;
duplicates and teams above the performance cores dropped). -/
def teamGrid (t : Topo) : List Nat :=
  ([1, 2, 4, max 2 (t.perf / 2), t.perf].filter (· ≤ t.perf)).foldl (fun acc x => if acc.contains x then acc else acc ++ [x]) []

/-- **A measured team as a team word that generalises**: all the performance cores is `cores`, the cores of an L3
domain (when there are several domains) is `l3`, any other team the count. -/
def teamWord (t : Topo) (k : Nat) : Tuning.ParMax :=
  if k == t.perf then .cores
  else if k == t.l3cores && t.l3cores < t.perf then .l3
  else .count k

/-- **The end point of least loss** from the times `(work, team, ns)` of one kind of launch: of the teams `> 1` and
the floors (the measured works, or never), the one whose choice (that team from the floor on, the calling thread
below it) loses least against the fastest team at every measured work (`breakLoss`: the summed log of the
slowdown); on a tie the larger floor, then the smaller team. -/
def bestPoint (ms : List (Nat × Nat × Float)) : Option (Nat × Nat) := Id.run do
  let works := (ms.map (·.1)).foldl (fun acc w => if acc.contains w then acc else acc ++ [w]) [] |>.mergeSort
  let teams := (ms.map (·.2.1)).foldl (fun acc k => if acc.contains k || k ≤ 1 then acc else acc ++ [k]) [] |>.mergeSort
  let timeOf (w k : Nat) : Option Float := (ms.find? fun (w', k', _) => w' == w && k' == k).map (·.2.2)
  let bestAt (w : Nat) : Float := ms.foldl (fun b (w', _, t) => if w' == w then min b t else b) 1e30
  let loss (k : Nat) (floor : Option Nat) : Float := works.foldl (init := 0) fun acc w =>
    let chosen := match floor with
      | some f => if w ≥ f then timeOf w k else timeOf w 1
      | none => timeOf w 1
    match chosen with
    | some t => acc + Float.log (t / bestAt w)
    | none => acc
  let mut best : Option (Nat × Nat) := none
  let mut bl := loss 1 none
  for k in teams do
    for f in works.reverse do
      let l := loss k (some f)
      if l < bl - 1e-3 then
        best := some (f, k)
        bl := l
  return best

/-- The size `n` (a multiple of `48`, the widest tile) of a square product whose `B` (`n x n` scalars of `bytes`
bytes) has the footprint `pct` percent of `l3` bytes. -/
def nOfFootprint (pct l3 bytes : Nat) : Nat :=
  let n := Float.sqrt (pct.toFloat / 100 * l3.toFloat / bytes.toFloat)
  max 48 ((n / 48).round.toUInt64.toNat * 48)

/-- The sizes `n` of the square products of the compute-bound end point (`gemm fast`). -/
def parSizes : List Nat := [32, 48, 64, 80, 100, 128, 160, 200, 256, 384, 512, 768, 1024]

/-- The footprints of `B` (percent of the L3 cache of a domain) at which the packing of the parallel regime is
measured (`gemmPackPar`). -/
def packParPcts : List Nat := [25, 50, 100, 200, 400]

/-- The rows of tiles per block that the parallel regime tries (`gemmRowBlockPar`), besides one block. -/
def rowBlockParSizes : List Nat := [16, 32, 64, 128]

/-- **One product of the parallel phase at `Float32`**, `n x n x n`, on the threads of this process: with `B` packed into panels
(`packed`; the rows of tiles in blocks of `mb`) or read in place; `s` the state of the loop (the scale depends on it, so
that every call is a call). Not inlined, monomorphic: what is timed is the product. -/
@[noinline] def par32 (packed : Bool) (n mb : Nat) (A B : Float32^[(h(n).prod h(n)).numel]) (s : Float) : Float :=
  let alpha : Float32 := if s > 1e300 then 2.0 else 1.25
  let pmap := (Layout.rowMajor (h(n).prod h(n))).unitBatch
  let t : Ops.GemmTune := { Host.gemmTune32 with
    packFrom := if packed then 0 else Host.Tuning.never, packParPct := if packed then some 0 else none
    rowBlock := mb, rowBlockPar := mb }
  (first Float32.toFloat (Host.gemmNew t alpha A pmap B pmap))

/-- One product of the parallel phase at `Float64` (see `par32`). -/
@[noinline] def par64 (packed : Bool) (n mb : Nat) (A B : Float64^[(h(n).prod h(n)).numel]) (s : Float) : Float :=
  let alpha : Float := if s > 1e300 then 2.0 else 1.25
  let pmap := (Layout.rowMajor (h(n).prod h(n))).unitBatch
  let t : Ops.GemmTune := { Host.gemmTune64 with
    packFrom := if packed then 0 else Host.Tuning.never, packParPct := if packed then some 0 else none
    rowBlock := mb, rowBlockPar := mb }
  (first id (Host.gemmNew t alpha A pmap B pmap))

/-- The time of one product of `par32` (`f32`) or `par64`. -/
def timePar (f32 packed : Bool) (n mb : Nat) : IO Float :=
  if f32 then time (0 : Float) (par32 packed n mb (mk Float.toFloat32 _ 3) (mk Float.toFloat32 _ 4)) id
  else time (0 : Float) (par64 packed n mb (mk id _ 3) (mk id _ 4)) id

/-- The environment variable that makes `numleanTune` a child of the parallel phase (`teamChild`): the precision and the file it
writes, `f32:<file>`. -/
def teamPhaseVar : String := "NUMLEAN_TUNE_TEAM_OUT"

/-- **The child that measures one team**, the threads of its process (`NUMLEAN_THREADS`, set by the parent): the product with `B`
read in place at the sizes `parSizes`, one line `n ns` per size. -/
def teamChild (spec : String) : IO Unit := do
  if let some v ← IO.getEnv "NUMLEAN_TUNE_MAX_CALL_MS" then
    maxCallNs.set ((v.toNat?.getD 0).toFloat * 1e6)
  let prec := (spec.splitOn ":").head!
  let file := (spec.drop (prec.length + 1)).toString
  let mut out := ""
  let mut last : Option (Nat × Float) := none
  for n in parSizes do
    if ← cappedNext last n 3 s!"{prec} par gemm {n}^3" then break
    let ns ← timePar (prec == "f32") false n 0
    out := out ++ s!"{n} {ns.toUInt64}\n"
    last := some (n, ns)
  IO.FS.writeFile file out

/-- The measurements `(n, ns)` of the team `k` at `prec`, by a child process (`teamChild`). -/
def measureTeam (prec : String) (k : Nat) : IO (List (Nat × Float)) := do
  let tmp ← IO.FS.createTempFile
  let file := tmp.2.toString
  tmp.1.flush
  let child ← IO.Process.spawn
    { cmd := (← IO.appPath).toString, args := #[]
      env := #[(teamPhaseVar, some s!"{prec}:{file}"), ("NUMLEAN_THREADS", some (toString k))]
      stdout := .null, stderr := .inherit, stdin := .null }
  let code ← child.wait
  unless code == 0 do throw <| IO.userError s!"numleanTune: the measurement of the team {k} failed ({code})"
  let text ← IO.FS.readFile file
  IO.FS.removeFile file
  return (text.splitOn "\n").filterMap fun l =>
    match Tuning.words l with
    | [n, t] => return (← n.toNat?, (← t.toNat?).toFloat)
    | _ => none

/-- **The measurements of the parallel phase at one scalar**: the lines `par`, `gemmPackPar`, `gemmRowBlockPar` of
`prec` and their raw lines (`prec par <kind> <n> <team or mb> <ns>`), with the CPUs that other processes kept busy
meanwhile (the largest of the series). -/
def tuneParScalar (prec : String) (f32 : Bool) (t : Topo) : IO (String × String × Float) := do
  let bytes := if f32 then 4 else 8
  let grid := teamGrid t
  let mut raw := ""
  let mut others : Float := 0
  -- the floor of the parallel regime: the product with `B` in place, every team, square sizes
  let s0 ← cpuSample
  let mut cms : List (Nat × Nat × Float) := []
  let mut lastC : Option (Nat × Float) := none
  for k in grid do
    let ms ← measureTeam prec k
    cms := cms ++ ms.map fun (n, ns) => (n * n * n, k, ns)
    raw := raw ++ String.join (ms.map fun (n, ns) => s!"{prec} par gemm {n} {k} {ns}\n")
    lastC := ms.getLast?
  let compute := bestPoint cms
  others := max others (othersBusy s0 (← cpuSample) t.cpus)
  -- the rows of tiles per block on several threads, at a footprint of `B` of twice the L3 cache of a domain
  let l3 := if t.l3min == 0 then Ops.GemmMachine.l3Unknown else t.l3min
  let s1 ← cpuSample
  let nrb := nOfFootprint 200 l3 bytes
  let mut rowBlockPar := (Tuning.Tables.default.get? prec |>.map (·.floor .gemmRowBlockPar)).getD Tuning.never
  let mut rbLine := ""
  unless ← cappedNext lastC nrb 3 s!"{prec} par gemmRowBlockPar {nrb}^3" do
    let mut ts : List (Nat × Float) := []
    for mb in Tuning.never :: rowBlockParSizes do
      let ns ← timePar f32 true nrb mb
      ts := ts ++ [(mb, ns)]
      raw := raw ++ s!"{prec} par gemmRowBlockPar {nrb} {mb} {ns}\n"
    let t0 := (ts.head?.map (·.2)).getD 0
    let (bmb, bt) := ts.foldl (init := (Tuning.never, t0)) fun (b, tb) (mb, x) => if x < tb then (mb, x) else (b, tb)
    -- the fastest size of block if it is more than 3% faster than one block, else one block
    rowBlockPar := if bmb != Tuning.never && bt < 0.97 * t0 then bmb else Tuning.never
    rbLine := s!"{prec} gemmRowBlockPar fast" ++ (if rowBlockPar == Tuning.never then "" else s!" {rowBlockPar}:1") ++ "\n"
  -- the packing on several threads: `B` in place against packed, by the footprint of `B`
  let mut kms : List (Nat × Float × Float) := []
  let mut lastK : Option (Nat × Float) := lastC
  for pct in packParPcts do
    let n := nOfFootprint pct l3 bytes
    if ← cappedNext lastK n 3 s!"{prec} par gemmPackPar {pct}% ({n}^3)" then break
    let tc ← timePar f32 false n 0
    let tp ← timePar f32 true n rowBlockPar
    kms := kms ++ [(pct, tc, tp)]
    raw := raw ++ s!"{prec} par gemmPackPar {pct} {n} {tc} {tp}\n"
    lastK := some (n, max tc tp)
  others := max others (othersBusy s1 (← cpuSample) t.cpus)
  let packLine := match kms with
    | [] => ""
    | _ =>
      match breaks kms with
      | #[(w, _)] => s!"{prec} gemmPackPar fast {w}:1\n"
      -- the packed tiles never won: from twice the largest footprint measured (a guess beyond the data)
      | _ => s!"{prec} gemmPackPar fast {2 * (kms.foldl (fun m (p, _, _) => max m p) 0)}:1\n"
  let pt (p : Option (Nat × Nat)) : String := match p with
    | some (f, k) => s!"{f}:{(teamWord t k).toText}"
    | none => "0:1"
  let out := s!"{prec} gemm fast par compute={pt compute} memory=0:1\n" ++ rbLine ++ packLine
  return (out, raw, others)

/-- **The parallel phase**: the floor of the parallel regime (the schedule `gemm fast`), the rows of tiles per block (`gemmRowBlockPar`) and the packing (`gemmPackPar`) of the
parallel regime, at `Float32` and `Float64`, unpinned, on the teams of `teamGrid`. Refuses to measure (`none`, with
the reason) when the load average is above the limit after a minute of waiting, or when other processes kept more
CPUs busy during a series than `NUMLEAN_TUNE_MAX_OTHERS` (a series is measured again once after 5 s). -/
def tunePar : IO (Except String (String × String)) := do
  let (maxLoad, maxOthers) ← loadLimits
  let t ← topo
  if t.perf ≤ 1 then return .error "this process may use one core only (the schedules need several)"
  unless ← waitQuiet maxLoad do
    return .error s!"the load average stayed above {maxLoad} (NUMLEAN_TUNE_MAX_LOAD)"
  let mut out := ""
  let mut raw := s!"# par: the teams {teamGrid t}; {← (Host.Par.describe : BaseIO String)}\n"
  for (prec, f32) in [("f32", true), ("f64", false)] do
    IO.eprintln s!"numleanTune: host {prec}: the schedules of the matrix product (teams {teamGrid t})"
    let mut done := false
    for attempt in [0:2] do
      let (o, r, others) ← tuneParScalar prec f32 t
      raw := raw ++ r ++ s!"# par {prec}: other processes kept {others} CPUs busy\n"
      raw := raw ++ String.join ((← skippedRef.modifyGet fun s => (s, [])).map (s!"# skipped {prec} " ++ · ++ "\n"))
      if others ≤ maxOthers then
        out := out ++ o
        done := true
        break
      IO.eprintln s!"numleanTune: host {prec}: other processes kept {others} CPUs busy (more than {maxOthers}, \
        NUMLEAN_TUNE_MAX_OTHERS){if attempt == 0 then "; measuring again in 5 s" else ""}"
      if attempt == 0 then IO.sleep 5000
    unless done do
      return .error s!"other processes kept the machine busy while the schedules of {prec} were measured"
  return .ok (out, raw)

/-- The core that the serial phase is pinned to: `NUMLEAN_TUNE_CORE`, else `3` (`0` on a machine of fewer than four
CPUs). -/
def serialCore : IO Nat := do
  match (← IO.getEnv "NUMLEAN_TUNE_CORE") >>= String.toNat? with
  | some c => return c
  | none => return if (← topo).cpus > 3 then 3 else 0

/-- The environment variable that makes `numleanTune` the child of the serial phase (`tune`): the file it writes. -/
def serialPhaseVar : String := "NUMLEAN_TUNE_SERIAL_OUT"

/-- **The child of the serial phase**: pinned to `NUMLEAN_TUNE_CORE` (`Host.Par.pinCaller`), with
`NUMLEAN_THREADS=1` (set by the parent), it measures `tuneSerial` and writes the lines and, after a line
`#raw`, the raw measurements into the file of `serialPhaseVar`. -/
def serialChild (file : String) : IO Unit := do
  let core ← serialCore
  unless ← (Host.Par.pinCaller core.toUInt32 : BaseIO Bool) do
    IO.eprintln s!"numleanTune: could not pin the serial phase to the CPU {core} (NUMLEAN_TUNE_CORE); it runs \
      unpinned, on one thread"
  let s0 ← cpuSample
  let (out, raw) ← tuneSerial
  let others := othersBusy s0 (← cpuSample) (← topo).cpus
  let note := s!"# serial phase: pinned to CPU {core}; other processes kept {others} CPUs busy meanwhile\n"
  IO.FS.writeFile file (out ++ "#raw\n" ++ note ++ raw)

/-- **The text of the tuning file of this machine**: the header, the line `machine …`, the lines of the serial
phase (a child process pinned to one core with `NUMLEAN_THREADS=1`: the generic loops against the compiled
kernels, the packing and the blocks of the serial regime) and of the parallel phase (this process, unpinned: the
schedules and the regime of the matrix product, `tunePar`). When the machine is loaded the parallel phase is not
measured (a comment says why, the file keeps the default schedules); when it is loaded before the start, the tuner
stops. -/
def tune (_device : String) : IO String := do
  if let some v ← IO.getEnv "NUMLEAN_TUNE_MAX_CALL_MS" then
    maxCallNs.set ((v.toNat?.getD 0).toFloat * 1e6)
  if let some msg ← foreignReport then IO.eprintln s!"numleanTune: {msg}"
  let (maxLoad, _) ← loadLimits
  unless ← waitQuiet maxLoad do
    throw <| IO.userError s!"numleanTune: the load average stayed above {maxLoad} for a minute: the machine is busy, \
      the measurements would be meaningless. Stop the other work, or raise NUMLEAN_TUNE_MAX_LOAD."
  let mut out := Tuning.header ++ "\n" ++ s!"machine {← machineDescriptor}\n"
  let parOnly := (← IO.getEnv "NUMLEAN_TUNE_PAR_ONLY") == some "1"
  -- the serial phase, in a child process pinned to one core
  let tmp ← IO.FS.createTempFile
  let tmpFile := tmp.2.toString
  tmp.1.flush
  if parOnly then IO.FS.writeFile tmpFile "#raw\n"
  else
    IO.eprintln s!"numleanTune: the serial phase (one thread, pinned to CPU {← serialCore})"
    let child ← IO.Process.spawn
      { cmd := (← IO.appPath).toString, args := #[]
        env := #[(serialPhaseVar, some tmpFile), ("NUMLEAN_THREADS", some "1")]
        stdout := .null, stderr := .inherit, stdin := .null }
    let code ← child.wait
    unless code == 0 do throw <| IO.userError s!"numleanTune: the serial phase failed ({code})"
  let text ← IO.FS.readFile tmpFile
  IO.FS.removeFile tmpFile
  let (serial, sraw) := match text.splitOn "#raw\n" with
    | [a, b] => (a, b)
    | _ => (text, "")
  out := out ++ serial
  let mut raw := sraw
  -- the parallel phase, in this process, unpinned
  match ← tunePar with
  | .ok (o, r) =>
    out := out ++ o
    raw := raw ++ r
  | .error e =>
    IO.eprintln s!"numleanTune: the schedules were not measured: {e}; the file keeps the default ones"
    out := out ++ s!"# numleanTune: the schedules were not measured: {e}\n"
    raw := raw ++ s!"# par: not measured: {e}\n"
  if let some f ← IO.getEnv "NUMLEAN_TUNE_RAW" then
    if f ≠ "" then
      IO.FS.writeFile f ("# prec op class work generic_ns compiled_ns\n" ++ raw)
      IO.eprintln s!"numleanTune: wrote the raw measurements to {f}"
  return out

/-- **The tuner of the host**: one device, this CPU (`Host.Tuning.device`). -/
def tuner : Tuning.Tuner where
  T := Host.Tuning.Tables
  spec := Host.Tuning.spec
  devices := do return [← Host.Tuning.device]
  tune := tune

end NumLean.Tools.Tune.Host
