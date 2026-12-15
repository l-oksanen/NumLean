/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.Ring
public import NumLean.Kernel.Host.Auto
public import NumLean.Kernel.Ring.TensorRingOps
public import Benchmarks.Kernel.Host.Common
public import Benchmarks.Kernel.Host.TableLayouts

/-!
# The performance table of the host tensor algebra: the measurements

Not a test: `lake exe hostTableBench [REPS] [key=value ...]` builds and runs it, and
`Benchmarks/Kernel/Host/table.sh` runs it with OpenBLAS (`TableOpenBLAS.c`) and writes the tables of
`docs/performance/host.md`. One thread.

**What is measured.** The time of one call of every method of `TensorRingOps`, for `Float32` on `Buffer Float32`
and `Float64` on `Buffer Float64`, by three implementations:

* `generic`: `instTensorRingOpsOfArrayType`, named (NumLean's Lean loops);
* `compiled`: `Host.tensorRingOps32`, `Host.tensorRingOps64` (every call launches a compiled kernel);
* `auto`: **the instance that instance resolution finds**, which is `Host.tensorRingOpsAuto32`,
  `Host.tensorRingOpsAuto64` (the generic loop below a threshold per method, the compiled kernel from it on):
  what user code at `Float32` and `Float64` runs.

**Sizes.** Vectors (`sum`, `dot`, `axpy`, `axpySelf`, `scal`, `mul`): `n = 1, 4, 16, 64, 256, 1000, 10^4, 10^5,
10^6, 10^7` entries. Matrices `n x n` (`gemv`, `gemvNew`, `ger`, `gemm`, `gemmNew`): `n = 4, 16, 64, 288, 1000,
2000`. A batch of `8` matrices `n x n` (`gemm`, `gemmNew`): `n = 4, 16, 32, 64, 128, 256, 512`. `sizes=…` gives
the sizes in the place of these lists.

**Time budget.** A row is skipped (the line has `-` for its time, and a line `# skipped op layout prec n impl:
reason` follows) when the previous size of its series (operation, precision, layout, implementation) predicts, by
its time per unit of work (entries; `n ^ 2`; the multiply-adds `n ^ 3`), a call longer than `maxcall=MS`
(default 20 s; `call-cap`), or when the process has run longer than `deadline=S` seconds (`budget`).
`Benchmarks/Tuning/collect.sh` sets both from its budget.

**Layouts** (the definitions are in `TableLayouts.lean`):

| | vectors | matrices |
|---|---|---|
| `contig` | `Layout.rowMajor h(n)`: the `n` entries of a tensor of `n` | `Layout.rowMajor h(n, n)`; the vectors as on the left |
| `strided` | `stride2 n`: every second entry of a tensor of `2 * n`, for every operand | `subMatrix n`: the first `n` columns of an `n x 2n` row-major matrix (row stride `2 * n`), for every matrix operand; the vectors by `stride2 n` |
| `colmajor` | `Layout.colMajor (colShape n)`: the 2-axis shape `h(n / 4, 4)` (`h(n, 1)` for `n < 4`) read column-major, for every operand | `Layout.colMajor h(n, n)` for every matrix operand; the vectors contiguous |
| `batch` | | `batchRows 8 n`: `8` row-major matrices one after the other, for every operand of `gemm` and `gemmNew` (no other operation); a row is one call for the whole batch |
| `batchcol` | | `batchCols 8 n`: `8` matrices one after the other, each stored column-major (a batch of transposes), for every operand of `gemm` and `gemmNew` |
| `batchj1`, `batchj4` | | `8` row-major products `(n x n) (n x J)`, `J = 1` and `J = 4`: matrices narrower than a tile |
| `batchi4` | | `8` row-major products `(4 x n) (n x n)`: matrices with fewer rows than a tile |

`axpySelf` adds a slice of a tensor to a disjoint slice of the same tensor: the first half to the second half of
a tensor of `2 * n` (`contig`), every second entry of the first half to every second entry of the second half of
a tensor of `4 * n` (`strided`), the column-major layout in the first half to the same in the second half
(`colmajor`). `gemm` and `gemmNew` have no batch in these three layouts (the rank-0 batch,
`FinHTupleMap.unitBatch`), and a batch of `8` in the `batch…` layouts. The time of a narrow batch is reported at
`n`; its work is `8 n^2 J` (`batchj…`) or `8 * 4 n^2` (`batchi4`) multiply-adds, not `8 n^3`.

**How.** A measurement is the time of a loop of calls divided by their number. The number is found by doubling
until a loop takes 2 ms, then set so that a loop takes about 25 ms. A row is the best of `REPS` measurements
(default 5); a call of more than 1 s is measured twice (the calibration run and one more), of more than 5 s once.
The updates run in place on a tensor that only the loop holds, and the state goes from one measurement to the
next (no copy inside a measurement). The sizes are not known to the compiler (`IO.rand 0 0` is added to them).

**Output.** On stdout one line per measurement, `op layout prec n impl ns` (`prec` is `f32` or `f64`, `ns` the
nanoseconds per call or `-`); on stderr a checksum per measurement. The results of the three implementations
differ in bits (the kernels fuse and reorder), so nothing is compared here.

**Arguments.** `REPS` (a number), then filters `op=…`, `prec=…`, `layout=…`, `impl=…` (comma-separated lists of
the names above; absent: all), `maxn=N`, `minn=N` (bounds on `n`), `sizes=N,N,…` (the sizes `n`,
in the place of the list of the layout), `maxcall=MS`, `deadline=S` (the time budget), `bits=1`: in the place of the
time, a hash of the bits of the result after three calls from the same data, to compare two builds of the library.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.Table

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Benchmarks.Host

/-- What to run: the repetitions and the filters of the command line, and the time per multiply-add of the last
matrix product of every series (`prec layout impl`), from which the next size is skipped. -/
structure Config where
  /-- The number of measurements of a row. -/
  reps : Nat := 5
  /-- The operations to run; empty: all. -/
  ops : List String := []
  /-- The precisions to run (`f32`, `f64`); empty: all. -/
  precs : List String := []
  /-- The layouts to run (`contig`, `strided`, `colmajor`, `batch`, `batchcol`, `batchj1`, `batchj4`, `batchi4`); empty: all. -/
  layouts : List String := []
  /-- The sizes `n` (`sizes=…`); empty: the list of the layout (`vecSizes`, `matSizes`, `batchSizes`). -/
  sizes : List Nat := []
  /-- The implementations to run (`generic`, `compiled`, `auto`); empty: all. -/
  impls : List String := []
  /-- The smallest `n` to run. -/
  minN : Nat := 0
  /-- The largest `n` to run. -/
  maxN : Nat := 1000000000
  /-- The cap on the predicted time of one call, in ns (`maxcall=<ms>`; default 20 s). -/
  maxCall : Float := 20e9
  /-- The time the process may measure, in ns from `start` (`deadline=<s>`; `0`: none). -/
  deadline : Nat := 0
  /-- The start of the process (`IO.monoNanosNow`). -/
  start : Nat := 0
  /-- Print the bits of the results in the place of the times (`bits=1`). -/
  bits : Bool := false
  /-- Nanoseconds per unit of work of the last measured size of every series (`op prec layout impl`). -/
  est : IO.Ref (List (String × Float))

/-- A filter: an empty list selects everything. -/
def sel (xs : List String) (x : String) : Bool := xs.isEmpty || xs.contains x

/-- One series of measurements: the configuration with the names of the layout, the precision and the
implementation. -/
structure Ctx where
  /-- The configuration. -/
  cfg : Config
  /-- The layout: `contig`, `strided`, `colmajor`, `batch`, `batchcol`, `batchj1`, `batchj4` or `batchi4`. -/
  lay : String
  /-- The precision: `f32` or `f64`. -/
  prec : String
  /-- The implementation: `generic`, `compiled` or `auto`. -/
  impl : String

/-- Is the operation `op` selected? -/
def Ctx.op (c : Ctx) (op : String) : Bool := sel c.cfg.ops op

/-- Prints the line of a measurement and flushes. -/
def emit (c : Ctx) (op : String) (n : Nat) (ns : String) : IO Unit := do
  IO.println s!"{op} {c.lay} {c.prec} {n} {c.impl} {ns}"
  (← IO.getStdout).flush

/-- The work of a call of `op` at `n`: the entries of a vector, `n ^ 2` for `gemv`, `gemvNew`, `ger`, `n ^ 3` (the
multiply-adds) for `gemm`, `gemmNew`. -/
def workOf (op : String) (n : Nat) : Float :=
  if op == "gemm" || op == "gemmNew" then n.toFloat * n.toFloat * n.toFloat
  else if op == "gemv" || op == "gemvNew" || op == "ger" then n.toFloat * n.toFloat
  else n.toFloat

/-- **Whether the time budget cuts a row**, and why: the process is past its deadline (`budget`), or the last
measured size of the series predicts, by its time per unit of work, a call longer than the cap (`call-cap`). -/
def cut (c : Ctx) (op : String) (n : Nat) : IO (Option String) := do
  if c.cfg.deadline > 0 && (← IO.monoNanosNow) - c.cfg.start > c.cfg.deadline then return some "budget"
  match (← c.cfg.est.get).lookup s!"{op} {c.prec} {c.lay} {c.impl}" with
  | some e =>
    let p := e * workOf op n
    if p > c.cfg.maxCall then
      return some s!"call-cap (predicted {(p / 1e6).toUInt64} ms > {(c.cfg.maxCall / 1e6).toUInt64} ms)"
    return none
  | none => return none

/-- **The result of a row**: its first entry, for a checksum, and a hash of the bits of all entries. -/
structure Sink (α : Type) where
  /-- The first entry. -/
  first : α → Float
  /-- The hash of the bits (a value of `f32` is read as the `f64` of the same value). -/
  hash : α → UInt64

/-- One step of the hash (FNV-1a on 64-bit words). -/
@[inline] def mix (h : UInt64) (x : Float) : UInt64 := (h ^^^ x.toBits) * 0x100000001b3

/-- The sink of an accumulated number. -/
def numSink : Sink Float := ⟨id, fun x => mix 0xcbf29ce484222325 x⟩

/-- The sink of a tensor. -/
@[specialize] def tensorSink {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] (toFloat : R → Float) {m : Nat} :
    Sink (R^[m]) :=
  ⟨first toFloat, fun y => Fin.foldl m (fun h i => mix h (toFloat y[i])) 0xcbf29ce484222325⟩

/-- **One row**: the time of a call of `f`, in nanoseconds, the best of `c.cfg.reps` measurements (see the module
documentation); prints its line. The state starts at `init` and goes through every call. A row that the time
budget cuts (`cut`) prints `-` and a line `# skipped op layout prec n impl: reason`, and returns `0`. -/
@[specialize] def measure {α : Type} (c : Ctx) (op : String) (n : Nat) (init : α) (f : α → α)
    (sink : Sink α) : IO Float := do
  if c.cfg.bits then
    emit c op n (toString (sink.hash (iterate f 3 init)))
    return 0
  if let some why ← cut c op n then
    emit c op n "-"
    IO.println s!"# skipped {op} {c.lay} {c.prec} {n} {c.impl}: {why}"
    return 0
  let (best, x, iters) ← timeCall c.cfg.reps init f
  emit c op n (toString best)
  IO.eprintln s!"# {op} {c.lay} {c.prec} {n} {c.impl}: {iters} calls per measurement, checksum {sink.first x}"
  c.cfg.est.modify fun es => (s!"{op} {c.prec} {c.lay} {c.impl}", best / workOf op n) :: es
  pure best

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [inst : TensorRingOps Rs R]

/-- **The operations on vectors at one size**, through the layout `L` of the shape `shape` in a tensor of `N`
entries, for every operand; `tensorAxpySelf` from `src` to `dst` in a tensor of `M` entries. -/
@[inline] def vecOps (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n : Nat)
    {r : Rank} (shape : Shape r) {N M : Nat} (L : Layout shape h(N)) (hL : L.Injective)
    (src dst : Layout shape h(M)) (hdst : dst.Injective) (hdis : Disjoint src.range dst.range) : IO Unit := do
  let a : R := ofFloat 0.001
  -- a factor that the compiler does not know: the values stay bounded over any number of calls
  let one : R := ofFloat (1.0 + (← IO.rand 0 0).toFloat)
  if c.op "sum" then
    let x : R^[N] := mk ofFloat N 1
    discard <| measure c "sum" n (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorSum x L)) numSink
  if c.op "dot" then
    let x : R^[N] := mk ofFloat N 1
    let y : R^[N] := mk ofFloat N 2
    discard <| measure c "dot" n (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorDot x L y L)) numSink
  if c.op "axpy" then
    let x : R^[N] := mk ofFloat N 1
    discard <| measure c "axpy" n (mk ofFloat N 2) (fun y => TensorRingOps.tensorAxpy a x L y L hL) (tensorSink toFloat)
  if c.op "axpySelf" then
    discard <| measure c "axpySelf" n (mk ofFloat M 5)
      (fun d => TensorRingOps.tensorAxpySelf a d src dst hdst hdis) (tensorSink toFloat)
  if c.op "scal" then
    discard <| measure c "scal" n (mk ofFloat N 2) (fun y => TensorRingOps.tensorScal one y L hL) (tensorSink toFloat)
  if c.op "mul" then
    let ones : R^[N] := Tensor.ofFn fun _ => one
    discard <| measure c "mul" n (mk ofFloat N 2) (fun y => TensorRingOps.tensorMul ones L y L hL) (tensorSink toFloat)

/-- The operations on vectors at `n` entries through the contiguous layouts. -/
@[specialize] def vecContig (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  let L : Layout h(n) h(n) := Layout.rowMajor h(n)
  vecOps c ofFloat toFloat n0 h(n) L (FinHTupleMap.Lemmas.injective_rowMajorMap h(n))
    (Layout.contiguous1D (len := n) (n := 2 * n) 0 (by omega)) (Layout.contiguous1D n (by omega))
    (FinHTupleMap.Lemmas.injective_contiguous1D n (by omega)) (halves_disjoint n)

/-- The operations on vectors at `n` entries through the strided layouts: every second entry. -/
@[specialize] def vecStrided (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  vecOps c ofFloat toFloat n0 h(n) (stride2 n) (stride2_injective n) (stride2Lo n) (stride2Hi n)
    (stride2Hi_injective n) (stride2_disjoint n)

/-- The operations on vectors at `n` entries through the column-major layout of the 2-axis shape `colShape n`. -/
@[specialize] def vecCol (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  let shape := colShape n
  let L : Layout shape h(shape.numel) := Layout.colMajor shape
  vecOps c ofFloat toFloat n0 shape L (colMajor_injective shape) (halfLo L) (halfHi L)
    (halfHi_injective (colMajor_injective shape)) (half_disjoint L)

/-- **The operations on matrices `n x n` at one size**: every matrix operand through the layout `amap` in a
tensor of `AN` entries, every vector through `vmap` in a tensor of `XN` entries. The matrix products have the
rank-0 batch. A row is skipped when the time budget cuts it (`measure`). -/
@[inline] def matOps (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 n : Nat) {AN XN : Nat}
    (amap : Layout (h(n).prod h(n)) h(AN)) (hamap : amap.Injective)
    (vmap : Layout h(n) h(XN)) (hvmap : vmap.Injective) : IO Unit := do
  let a : R := ofFloat 0.001
  let half : R := ofFloat 0.5
  if c.op "gemv" then
    let A : R^[AN] := mk ofFloat AN 3
    let x : R^[XN] := mk ofFloat XN 1
    discard <| measure c "gemv" n0 (mk ofFloat XN 2)
      (fun y => TensorRingOps.tensorGemv false a (some half) A amap x vmap y vmap hvmap) (tensorSink toFloat)
  if c.op "gemvNew" then
    let A : R^[AN] := mk ofFloat AN 3
    let x : R^[XN] := mk ofFloat XN 1
    discard <| measure c "gemvNew" n0 (0 : Float)
      (fun acc => acc + first toFloat (TensorRingOps.tensorGemvNew false a A amap x vmap)) numSink
  if c.op "ger" then
    let x : R^[XN] := mk ofFloat XN 1
    let y : R^[XN] := mk ofFloat XN 2
    discard <| measure c "ger" n0 (mk ofFloat AN 3)
      (fun A => TensorRingOps.tensorGer a x vmap y vmap A amap hamap) (tensorSink toFloat)
  -- the matrix products
  let pmap := amap.unitBatch
  have hpmap : pmap.Injective := FinHTupleMap.Lemmas.injective_unitBatch hamap
  if c.op "gemm" then
    let A : R^[AN] := mk ofFloat AN 3
    let B : R^[AN] := mk ofFloat AN 4
    discard <| measure c "gemm" n0 (mk ofFloat AN 6)
      (fun C => TensorRingOps.tensorGemm false false a (some half) A pmap B pmap C pmap hpmap) (tensorSink toFloat)
  if c.op "gemmNew" then
    let A : R^[AN] := mk ofFloat AN 3
    let B : R^[AN] := mk ofFloat AN 4
    discard <| measure c "gemmNew" n0 (0 : Float)
      (fun acc => acc + first toFloat (TensorRingOps.tensorGemmNew false false a A pmap B pmap)) numSink

/-- **The matrix products of a batch of `batchCount` matrices `n x n`** at one size: every operand, and the
destination of `gemm`, through the layout `pmap` in a tensor of `AN` entries. A row is one call (the whole batch). -/
@[inline] def batchOps (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 n : Nat) {AN : Nat}
    (pmap : Layout (h(batchCount).prod (h(n).prod h(n))) h(AN)) (hpmap : pmap.Injective) : IO Unit := do
  let a : R := ofFloat 0.001
  let half : R := ofFloat 0.5
  if c.op "gemm" then
    let A : R^[AN] := mk ofFloat AN 3
    let B : R^[AN] := mk ofFloat AN 4
    discard <| measure c "gemm" n0 (mk ofFloat AN 6)
      (fun C => TensorRingOps.tensorGemm false false a (some half) A pmap B pmap C pmap hpmap) (tensorSink toFloat)
  if c.op "gemmNew" then
    let A : R^[AN] := mk ofFloat AN 3
    let B : R^[AN] := mk ofFloat AN 4
    discard <| measure c "gemmNew" n0 (0 : Float)
      (fun acc => acc + first toFloat (TensorRingOps.tensorGemmNew false false a A pmap B pmap)) numSink

/-- **The matrix products of a batch of `batchCount` row-major products `(I x K) (K x J)`** at one size, every
operand row-major (`gemm`: the destination too). A row is one call (the whole batch). For the batches of matrices
narrower than a tile (`batchj1`, `batchj4`, `batchi4`). -/
@[inline] def batchShapeOps (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 I J K : Nat) : IO Unit := do
  let a : R := ofFloat 0.001
  let half : R := ofFloat 0.5
  let amap : Layout (h(batchCount).prod (h(I).prod h(K))) h((h(batchCount).prod (h(I).prod h(K))).numel) :=
    Layout.rowMajor _
  let bmap : Layout (h(batchCount).prod (h(K).prod h(J))) h((h(batchCount).prod (h(K).prod h(J))).numel) :=
    Layout.rowMajor _
  let cmap : Layout (h(batchCount).prod (h(I).prod h(J))) h((h(batchCount).prod (h(I).prod h(J))).numel) :=
    Layout.rowMajor _
  have hc : cmap.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _
  let A : R^[(h(batchCount).prod (h(I).prod h(K))).numel] := mk ofFloat _ 3
  let B : R^[(h(batchCount).prod (h(K).prod h(J))).numel] := mk ofFloat _ 4
  if c.op "gemm" then
    discard <| measure c "gemm" n0 (mk ofFloat _ 6)
      (fun C => TensorRingOps.tensorGemm false false a (some half) A amap B bmap C cmap hc) (tensorSink toFloat)
  if c.op "gemmNew" then
    discard <| measure c "gemmNew" n0 (0 : Float)
      (fun acc => acc + first toFloat (TensorRingOps.tensorGemmNew false false a A amap B bmap)) numSink

/-- The matrix products of a batch of row-major matrices `n x n`. -/
@[specialize] def batchContig (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  batchOps c ofFloat toFloat n0 n (batchRows batchCount n) (batchRows_injective batchCount n)

/-- The matrix products of a batch of matrices `n x n` that are each stored column-major. -/
@[specialize] def batchCol (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  batchOps c ofFloat toFloat n0 n (batchCols batchCount n) (batchCols_injective batchCount n)

/-- The operations on matrices `n x n` through the row-major layouts. -/
@[specialize] def matContig (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  let vmap : Layout h(n) h(n) := Layout.rowMajor h(n)
  matOps c ofFloat toFloat n0 n (Layout.rowMajor (h(n).prod h(n))) (FinHTupleMap.Lemmas.injective_rowMajorMap _)
    vmap (FinHTupleMap.Lemmas.injective_rowMajorMap h(n))

/-- The operations on matrices `n x n` through the strided layouts: the sub-matrix `subMatrix n` and every second
entry of the vectors. -/
@[specialize] def matStrided (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  matOps c ofFloat toFloat n0 n (subMatrix n) (subMatrix_injective n) (stride2 n) (stride2_injective n)

/-- The operations on matrices `n x n` through the column-major layout of the matrices. -/
@[specialize] def matCol (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (n0 : Nat) : IO Unit := do
  let n := n0 + (← IO.rand 0 0)
  let vmap : Layout h(n) h(n) := Layout.rowMajor h(n)
  matOps c ofFloat toFloat n0 n (Layout.colMajor (h(n).prod h(n))) (colMajor_injective _)
    vmap (FinHTupleMap.Lemmas.injective_rowMajorMap h(n))

/-- One size of one series: the vectors (`mat = false`) or the matrices at `n`, through the layout of `c`. -/
@[specialize] def step (c : Ctx) (ofFloat : Float → R) (toFloat : R → Float) (mat : Bool) (n : Nat) : IO Unit := do
  match c.lay, mat with
  | "contig", false => vecContig c ofFloat toFloat n
  | "strided", false => vecStrided c ofFloat toFloat n
  | "colmajor", false => vecCol c ofFloat toFloat n
  | "contig", true => matContig c ofFloat toFloat n
  | "strided", true => matStrided c ofFloat toFloat n
  | "colmajor", true => matCol c ofFloat toFloat n
  | "batch", true => batchContig c ofFloat toFloat n
  | "batchcol", true => batchCol c ofFloat toFloat n
  | "batchj1", true => do let m := n + (← IO.rand 0 0); batchShapeOps c ofFloat toFloat n m 1 m
  | "batchj4", true => do let m := n + (← IO.rand 0 0); batchShapeOps c ofFloat toFloat n m 4 m
  | "batchi4", true => do let m := n + (← IO.rand 0 0); batchShapeOps c ofFloat toFloat n 4 m m
  | _, _ => pure ()

end

/-- One size of one layout, for the selected precisions and implementations. -/
def stepAll (cfg : Config) (lay : String) (mat : Bool) (n : Nat) : IO Unit := do
  if sel cfg.precs "f32" then
    if sel cfg.impls "generic" then
      step (R := Float32) (inst := instTensorRingOpsOfArrayType) ⟨cfg, lay, "f32", "generic"⟩
        Float.toFloat32 Float32.toFloat mat n
    if sel cfg.impls "compiled" then
      step (inst := NumLean.KernelLang.Host.tensorRingOps32) ⟨cfg, lay, "f32", "compiled"⟩
        Float.toFloat32 Float32.toFloat mat n
    if sel cfg.impls "auto" then
      step (R := Float32) ⟨cfg, lay, "f32", "auto"⟩ Float.toFloat32 Float32.toFloat mat n
  if sel cfg.precs "f64" then
    if sel cfg.impls "generic" then
      step (R := Float64) (inst := instTensorRingOpsOfArrayType) ⟨cfg, lay, "f64", "generic"⟩ id id mat n
    if sel cfg.impls "compiled" then
      step (inst := NumLean.KernelLang.Host.tensorRingOps64) ⟨cfg, lay, "f64", "compiled"⟩ id id mat n
    if sel cfg.impls "auto" then
      step (R := Float64) ⟨cfg, lay, "f64", "auto"⟩ id id mat n

/-- The names of the operations on vectors. -/
def vecNames : List String := ["sum", "dot", "axpy", "axpySelf", "scal", "mul"]

/-- The names of the operations on matrices. -/
def matNames : List String := ["gemv", "gemvNew", "ger", "gemm", "gemmNew"]

/-- The sizes of the vectors. -/
def vecSizes : List Nat := [1, 4, 16, 64, 256, 1000, 10000, 100000, 1000000, 10000000]

/-- The sizes `n` of the matrices `n x n`. -/
def matSizes : List Nat := [4, 16, 64, 288, 1000, 2000]

/-- The names of the operations on a batch of matrices. -/
def batchNames : List String := ["gemm", "gemmNew"]

/-- The sizes `n` of the matrices `n x n` of a batch. -/
def batchSizes : List Nat := [4, 16, 32, 64, 128, 256, 512]

/-- Reads the arguments `REPS` and `key=value` into a configuration. -/
def parse (args : List String) (est : IO.Ref (List (String × Float))) : IO Config := do
  let mut cfg : Config := { est, start := ← IO.monoNanosNow }
  for arg in args do
    match arg.splitOn "=" with
    | [r] =>
      match r.toNat? with
      | some k => cfg := { cfg with reps := k }
      | none => throw <| IO.userError s!"TableBench: unknown argument {arg}"
    | ["op", v] => cfg := { cfg with ops := v.splitOn "," }
    | ["prec", v] => cfg := { cfg with precs := v.splitOn "," }
    | ["layout", v] => cfg := { cfg with layouts := v.splitOn "," }
    | ["impl", v] => cfg := { cfg with impls := v.splitOn "," }
    | ["maxn", v] => cfg := { cfg with maxN := v.toNat?.getD cfg.maxN }
    | ["minn", v] => cfg := { cfg with minN := v.toNat?.getD cfg.minN }
    | ["sizes", v] => cfg := { cfg with sizes := (v.splitOn ",").filterMap String.toNat? }
    | ["bits", v] => cfg := { cfg with bits := v == "1" }
    | ["maxcall", v] => cfg := { cfg with maxCall := (v.toNat?.getD 20000).toFloat * 1e6 }
    | ["deadline", v] => cfg := { cfg with deadline := (v.toNat?.getD 0) * 1000000000 }
    | _ => throw <| IO.userError s!"TableBench: unknown argument {arg}"
  pure cfg

end NumLean.Benchmarks.Host.Table

open NumLean.Benchmarks.Host.Table in
/-- The program of the performance table: `[REPS] [op=…] [prec=…] [layout=…] [impl=…] [maxn=N] [minn=N]
[sizes=N,…] [maxcall=MS] [deadline=S]`. -/
def main (args : List String) : IO Unit := do
  let cfg ← parse args (← IO.mkRef [])
  for lay in ["contig", "strided", "colmajor"] do
    if sel cfg.layouts lay then
      if vecNames.any (sel cfg.ops) then
        for n in (if cfg.sizes.isEmpty then vecSizes else cfg.sizes) do
          if cfg.minN ≤ n ∧ n ≤ cfg.maxN then stepAll cfg lay false n
      if matNames.any (sel cfg.ops) then
        for n in (if cfg.sizes.isEmpty then matSizes else cfg.sizes) do
          if cfg.minN ≤ n ∧ n ≤ cfg.maxN then stepAll cfg lay true n
  for lay in ["batch", "batchcol", "batchj1", "batchj4", "batchi4"] do
    if sel cfg.layouts lay then
      if batchNames.any (sel cfg.ops) then
        for n in (if cfg.sizes.isEmpty then batchSizes else cfg.sizes) do
          if cfg.minN ≤ n ∧ n ≤ cfg.maxN then stepAll cfg lay true n
