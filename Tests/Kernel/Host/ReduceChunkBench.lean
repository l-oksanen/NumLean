module

public import NumLean.Interface.Host
public import NumLean.Kernel.Host.Lib
public import NumLean.Kernel.Host.ReduceFast
public import NumLean.Kernel.Ring.TensorRingOps

/-!
# Timings of the reductions on the host

Not a test: `Tests/Kernel/Host/run.sh Tests.Kernel.Host.ReduceChunkBench [REPS [overhead | chunk | layouts]]` builds and runs
it (`overhead`: the fixed cost of a call only; `chunk`: the reductions in the order of the host only; `layouts`:
sums through a strided and a column-major layout). One thread.
For `Float32` and `Float64`, on row-major layouts:

* `sum` (`n = 4, 1000, 10^5, 10^7`): `Host.Ops.sumC` (16 lanes over consecutive entries, one launch) against
  `Host.Ops.sumR` (256 lanes per work-group with a large stride, two launches) and NumLean's
  `TensorRingOps.tensorSum` (the generic instance);
* `dot` (the same sizes): `Host.Ops.dotC` against `Host.Ops.dotR` and `TensorRingOps.tensorDot`;
* `gemv` (`n x n`, `n = 100, 1000, 3000`): `Host.Ops.gemvNewC` against `Host.Ops.gemvNewR` and
  `TensorRingOps.tensorGemvNew`.

Every row is the best of `REPS` measurements (default 5); a measurement of a small size is the time of a loop of
calls divided by their number. A call includes what a method of `TensorRingOps` does around the launch: the
tensor of zeros the launch stores into, the test of the launch. The results of the kernels differ in bits from
one another and from NumLean's generic operations (they add in different orders), so nothing is compared here.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.ChunkBench

open NumLean.KernelLang NumLean NumLean.Tensor

/-- The time of `iters` runs of `f` from `init`, in nanoseconds per run: the best of `reps` measurements. -/
@[specialize] def timeLoop {α : Type} (reps iters : Nat) (init : α) (f : α → α) (sink : α → Float) :
    IO (Float × Float) := do
  let mut best : Float := 1e30
  let mut acc : Float := 0
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    let mut x := init
    for _ in [0:iters] do
      x := f x
    acc := acc + sink x
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0).toFloat / iters.toFloat
    if dt < best then best := dt
  pure (best, acc)

/-- The number of calls of a measurement for a problem of `work` scalar operations. -/
def itersFor (work : Nat) : Nat := max 1 (min 1000000 (20000000 / max 1 work))

/-- A time in a readable unit. -/
def showNs (t : Float) : String :=
  let f (x : Float) : String :=
    let n := (x * 100).round.toUInt64.toNat
    s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"
  if t < 1e3 then s!"{f t} ns" else if t < 1e6 then s!"{f (t / 1e3)} us" else s!"{f (t / 1e6)} ms"

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [TensorRingOps Rs R]

/-- Data. -/
@[specialize] def mk (ofFloat : Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat ((Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

/-- `sum` at one size. -/
@[specialize] def sum (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R)
    (C : Host.ChunkCodes R) (reps n : Nat) (only : Bool) : IO Unit := do
  let shape : Shape _ := h(n)
  let row : Layout shape h(n) := Layout.rowMajor shape
  let x : R^[n] := mk ofFloat n 1
  let G := reduceGroups n
  let iters := itersFor n
  let (tc, s0) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.sumC C x row (zeros 1))[(0 : Fin 1)]) id
  if only then
    IO.println s!"sum {name} n = {n}: chunk {showNs tc}   (checksum {s0 / iters.toFloat})"
    return
  let (tk, s1) ← timeLoop reps (max 1 (iters / 50)) (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.sumR L G x row (zeros G) (zeros 1))[(0 : Fin 1)]) id
  let (tn, s2) ← timeLoop reps iters (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorSum x row)) id
  IO.println s!"sum {name} n = {n}: chunk {showNs tc}, lanes {showNs tk}, NumLean {showNs tn}   (checksums {s0 / iters.toFloat} {s1 / (max 1 (iters / 50)).toFloat} {s2 / iters.toFloat})"

/-- `dot` at one size. -/
@[specialize] def dot (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R)
    (C : Host.ChunkCodes R) (reps n : Nat) (only : Bool) : IO Unit := do
  let shape : Shape _ := h(n)
  let row : Layout shape h(n) := Layout.rowMajor shape
  let x : R^[n] := mk ofFloat n 1
  let y : R^[n] := mk ofFloat n 2
  let G := reduceGroups n
  let iters := itersFor n
  let (tc, s0) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.dotC C x row y row (zeros 1))[(0 : Fin 1)]) id
  if only then
    IO.println s!"dot {name} n = {n}: chunk {showNs tc}   (checksum {s0 / iters.toFloat})"
    return
  let (tk, s1) ← timeLoop reps (max 1 (iters / 50)) (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.dotR L G x row y row (zeros G) (zeros 1))[(0 : Fin 1)]) id
  let (tn, s2) ← timeLoop reps iters (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorDot x row y row)) id
  IO.println s!"dot {name} n = {n}: chunk {showNs tc}, lanes {showNs tk}, NumLean {showNs tn}   (checksums {s0 / iters.toFloat} {s1 / (max 1 (iters / 50)).toFloat} {s2 / iters.toFloat})"

/-- `gemv` at one size: an `n x n` matrix. -/
@[specialize] def gemv (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R)
    (C : Host.ChunkCodes R) (reps n : Nat) (only : Bool) : IO Unit := do
  let (rows, cols) := (h(n), h(n))
  let an := (rows.prod cols).numel
  let A : R^[an] := mk ofFloat an 3
  let x : R^[cols.numel] := mk ofFloat _ 4
  let amap : Layout (rows.prod cols) h(an) := Layout.rowMajor _
  let xmap : Layout cols h(cols.numel) := Layout.rowMajor _
  let alpha : R := ofFloat 1.0
  let iters := itersFor (n * n)
  let at0 (P : R^[rows.numel]) : Float := if h : 0 < rows.numel then toFloat P[(⟨0, h⟩ : Fin _)] else 0
  let (tc, s0) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + at0 (Host.Ops.gemvNewC L C alpha A amap x xmap (zeros _))) id
  if only then
    IO.println s!"gemv {name} n = {n}: chunk {showNs tc}   (checksum {s0 / iters.toFloat})"
    return
  let (tk, s1) ← timeLoop reps (max 1 (iters / 20)) (0 : Float)
    (fun acc => acc + at0 (Host.Ops.gemvNewR L alpha A amap x xmap (zeros _))) id
  let (tn, s2) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + at0 (TensorRingOps.tensorGemvNew false alpha A amap x xmap)) id
  IO.println s!"gemv {name} n = {n}: chunk {showNs tc}, lanes {showNs tk}, NumLean {showNs tn}   (checksums {s0 / iters.toFloat} {s1 / (max 1 (iters / 20)).toFloat} {s2 / iters.toFloat})"

/-- **The fixed cost of a call**, on 4 entries: `Host.Ops.sumC` and `Host.Ops.dotC` (the normalisation of the
axes of the layouts, the integers of the launch, the tensor of zeros, the test of the launch, the C); and of the
sum, the launch alone (the normalised axes given) and the normalisation of the axes alone. -/
@[specialize] def overhead (name : String) (ofFloat : Float → R) (toFloat : R → Float) (C : Host.ChunkCodes R)
    (reps : Nat) : IO Unit := do
  let n := 4 + (← IO.rand 0 0)
  let shape : Shape _ := h(n)
  let row : Layout shape h(n) := Layout.rowMajor shape
  let x : R^[n] := mk ofFloat n 1
  let y : R^[n] := mk ofFloat n 2
  let iters := 2000000
  let (ts, _) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.sumC C x row (zeros 1))[(0 : Fin 1)]) id
  let (td, _) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.dotC C x row y row (zeros 1))[(0 : Fin 1)]) id
  -- the same launch with the normalised axes of the layout computed before the loop
  let ax := Layout.axes1 row
  let off := Layout.offZ row
  let (tl, _) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.sumCA C x (n + (acc.toUInt64.toNat % 1)) off ax (zeros 1))[(0 : Fin 1)]) id
  -- the normalisation of the axes alone
  let (ta, _) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + (Layout.axes1 (Layout.rowMajor h(n + (acc.toUInt64.toNat % 1)))).length.toFloat) id
  IO.println s!"overhead {name}: sumC on 4 entries {showNs ts} (the launch with the axes of the layout given {showNs tl}, the normalisation of the axes of the layout {showNs ta}), dotC on 4 entries {showNs td}"

/-- **Layouts that are not contiguous**: the sum of every third entry of a vector (one axis with the stride `3`:
the general loop, scalar loads) and the sum of a matrix through its column-major layout (two axes: the position
of an entry is computed from its row-major position by a division), against NumLean's `tensorSum`. -/
@[specialize] def layouts (name : String) (ofFloat : Float → R) (toFloat : R → Float) (C : Host.ChunkCodes R)
    (reps : Nat) : IO Unit := do
  let len := 100000
  let x : R^[3 * len] := mk ofFloat (3 * len) 1
  let smap : Layout h(len) h(3 * len) := FinHTupleMap.strided1D 0 3 (by decide)
  let iters := itersFor len
  let (t1, _) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.sumC C x smap (zeros 1))[(0 : Fin 1)]) id
  let (t2, _) ← timeLoop reps iters (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorSum x smap)) id
  IO.println s!"sum {name}, 100000 entries with the stride 3: chunk {showNs t1}, NumLean {showNs t2}"
  let shape : Shape _ := h(300, 300)
  let A : R^[shape.numel] := mk ofFloat _ 2
  let col : Layout shape h(shape.numel) := Layout.colMajor shape
  let iters := itersFor shape.numel
  let (t3, _) ← timeLoop reps iters (0 : Float)
    (fun acc => acc + toFloat (Host.Ops.sumC C A col (zeros 1))[(0 : Fin 1)]) id
  let (t4, _) ← timeLoop reps iters (0 : Float) (fun acc => acc + toFloat (TensorRingOps.tensorSum A col)) id
  IO.println s!"sum {name}, 300 x 300 through the column-major layout: chunk {showNs t3}, NumLean {showNs t4}"

/-- All the timings at one precision. -/
@[specialize] def all (name : String) (ofFloat : Float → R) (toFloat : R → Float) (L : Host.LibCodes R)
    (C : Host.ChunkCodes R) (reps : Nat) (only : Bool) : IO Unit := do
  for n in [4, 1000, 100000, 10000000] do
    sum name ofFloat toFloat L C reps n only
  for n in [4, 1000, 100000, 10000000] do
    dot name ofFloat toFloat L C reps n only
  for n in [100, 1000, 3000] do
    gemv name ofFloat toFloat L C reps n only

end

end NumLean.Tests.KernelLang.Host.ChunkBench

open NumLean.Tests.KernelLang.Host.ChunkBench in
/-- The timing program of the reductions. `overhead` as the second argument: the fixed cost of a call only;
`chunk`: the reductions in the order of the host only; `layouts`: sums through layouts that are not contiguous. -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 5
  if args.drop 1 == ["overhead"] then
    overhead "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.chunkCodes32 reps
    overhead "Float64" id id NumLean.KernelLang.Host.chunkCodes64 reps
    return
  if args.drop 1 == ["layouts"] then
    layouts "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.chunkCodes32 reps
    layouts "Float64" id id NumLean.KernelLang.Host.chunkCodes64 reps
    return
  let only := args.drop 1 == ["chunk"]
  all "Float32" Float.toFloat32 Float32.toFloat NumLean.KernelLang.Host.codes32 NumLean.KernelLang.Host.chunkCodes32
    reps only
  all "Float64" id id NumLean.KernelLang.Host.codes64 NumLean.KernelLang.Host.chunkCodes64 reps only
