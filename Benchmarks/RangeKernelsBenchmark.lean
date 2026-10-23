import NumLean

/-!
# Range kernels against hand-written loops (G1 plan, Phase 3, SciLeanAMR 12.2)

Each of `axpyRange`, `xpayRange`, `scalRange`, `dotRange`, `normSqRange`, `weightedDotRange` and
`residualUpdateRange` (`NumLean/Data/Tensor/RangeKernels.lean`) at `Float`, against a hand-written
loop that does the same arithmetic in the same order: a tail-recursive `USize` index over
`Tensor.uget`/`Tensor.uset` with the bound proof, the accumulators as loop arguments (the style of
`rSumsGo`/`axpyLeaf` of SciLeanAMR's `PoissonCG.lean`).

**Ranges** inside a larger pool (all sizes read at run time): length 0 (empty ranges: the cost of
the call alone, no element is touched), length 16, repeated over 4095 blocks
of a pool of 65536 (one repetition sweeps all blocks, as a solver does per block; the table is per
kernel call), length 4096 and length 10^6 (one block each).

**Harness.** As in `Blas1FixedCostBenchmark`: inputs outside the timed region, the output of one
repetition is the input of the next, `runtimeOne` for the constants, trials of at least 10 ms, the
kernel and the loop alternate run by run (the `timePair` scheme of `ForAllBenchmark`), results are
consumed by a checksum (the sums are accumulated into the checksum state; both sides make the same
number of repetitions, so the two checksums must agree).

The rows `control axpyLoop copy` and `control scalLoop copy` compare a hand-written loop with a
verbatim copy of itself under another name (the same instructions at another address): their ratio
is the noise of code placement, the floor under any other row.

Run pinned to an idle odd P-core thread at low load:
`LD_LIBRARY_PATH=.lake/build/lib taskset -c 11 .lake/build/bin/rangeKernelsBenchmark`.
-/

open NumLean Tensor

namespace Benchmarks.RangeKernelsBenchmark

/-! ### Harness -/

def padRight (width : Nat) (s : String) : String :=
  s.pushn ' ' (width - s.length)

/-- A float equal to `1` that the compiler cannot see. -/
def runtimeOne : IO Float := do
  let t ← IO.monoNanosNow
  return t.toUInt64.toFloat * 0.0 + 1.0

/-- `x` with `d` decimals. -/
def fixed (d : Nat) (x : Float) : String :=
  let scale := (10 ^ d : Nat).toFloat
  let t := (x.abs * scale).round.toUInt64.toNat
  let digits := toString (t % 10 ^ d)
  (if x < 0.0 then "-" else "") ++ s!"{t / 10 ^ d}." ++ "".pushn '0' (d - digits.length) ++ digits

/-- Number of timed runs of each of the two bodies. -/
def runs : Nat := 15

/-- A trial must take at least this long (ns). -/
def minTrialNs : Nat := 10000000

/-- `reps` repetitions of `step`, threaded; the elapsed nanoseconds. -/
@[inline] def block {α : Type} (reps : Nat) (s : α) (step : α → α) : IO (α × Nat) := do
  let t0 ← IO.monoNanosNow
  let mut s := s
  for _ in [0:reps] do
    s := step s
  let t1 ← IO.monoNanosNow
  return (s, t1 - t0)

/-- `reps` such that `reps` repetitions of `step` take at least `minTrialNs`; also returns the
state after the calibration and the number of repetitions it took. -/
@[inline] def calibrate {α : Type} (s : α) (step : α → α) : IO (α × Nat × Nat) := do
  let mut s := s
  let mut reps := 1
  let mut steps := 0
  let mut done := false
  while !done do
    let (s', ns) ← block reps s step
    s := s'
    steps := steps + reps
    if ns ≥ minTrialNs then
      done := true
    else
      reps := reps * (if ns * 8 < minTrialNs then 8 else 2)
  return (s, reps, steps)

/-- Times `op` (the kernel) and `ref` (the loop), each `runs` runs of `reps` repetitions on its own
state, alternating run by run with the order swapped every other run; prints the best and the
median trial in ns per kernel call (`calls` kernel calls per repetition) and the ratios
`op / ref`, and the two checksums. -/
@[inline] def timePair {α : Type} (name len : String) (calls : Nat) (initOp initRef : α)
    (op ref : α → α) (check : α → Float) : IO Unit := do
  let (sOp0, reps, steps) ← calibrate initOp op
  let (sRef0, _) ← block steps initRef ref
  let mut sOp := sOp0
  let mut sRef := sRef0
  let mut opNs : Array Nat := #[]
  let mut refNs : Array Nat := #[]
  for run in [0:runs] do
    if run % 2 == 0 then
      let (a, tOp) ← block reps sOp op
      let (b, tRef) ← block reps sRef ref
      sOp := a; sRef := b
      opNs := opNs.push tOp; refNs := refNs.push tRef
    else
      let (b, tRef) ← block reps sRef ref
      let (a, tOp) ← block reps sOp op
      sOp := a; sRef := b
      opNs := opNs.push tOp; refNs := refNs.push tRef
  let per (xs : Array Nat) (k : Nat) : Float :=
    Float.ofNat (xs.qsort (· < ·))[k]! / Float.ofNat reps / Float.ofNat calls
  let bestOp := per opNs 0
  let bestRef := per refNs 0
  let medOp := per opNs (runs / 2)
  let medRef := per refNs (runs / 2)
  IO.println s!"{padRight 10 len}{padRight 22 name}{padRight 8 (toString calls)}{padRight 9 (toString reps)}{padRight 13 (fixed 2 bestOp)}{padRight 13 (fixed 2 bestRef)}{padRight 8 (fixed 3 (bestOp / bestRef))}{padRight 13 (fixed 2 medOp)}{padRight 13 (fixed 2 medRef)}{padRight 8 (fixed 3 (medOp / medRef))}{padRight 20 (toString (check sOp))}{check sRef}"

def printHeader : IO Unit :=
  IO.println s!"{padRight 10 "len"}{padRight 22 "kernel"}{padRight 8 "calls"}{padRight 9 "reps"}{padRight 13 "op ns/call"}{padRight 13 "ref ns/call"}{padRight 8 "ratio"}{padRight 13 "op med"}{padRight 13 "ref med"}{padRight 8 "med ratio"}{padRight 20 "checksum op"}checksum ref"

/-! ### Data -/

/-- Cheap element values in `[-1, 1)`, `s` is a run-time scale. -/
def value (i : Nat) (s : Float) : Float :=
  (((i * 17 + 13) % 1024).toUInt64.toFloat / 512.0 - 1.0) * s

abbrev T (n : Nat) := Tensor Float (Fin n)

def mkFloat (n : Nat) (s : Float) : T n :=
  Tensor.ofFn fun i : Fin n => value i.val s

/-- The sum of the elements, the checksum of a tensor. -/
def sumFloat {n : Nat} (x : T n) : Float := Id.run do
  let mut s := 0.0
  for h : i in [0:n] do
    s := s + x[(⟨i, h.upper⟩ : Fin n)]
  return s

/-! ### Block sweeps

One repetition runs the kernel (or the loop) over `nb` blocks `[off + k * len, off + (k + 1) * len)`
of the pool. The sweeps carry the output tensor and the sums as loop arguments (no tuple as loop
state), and are specialized on the function. -/

@[specialize] partial def sweepT {α : Type} (nb len off : Nat) (f : Nat → Nat → α → α)
    (k : Nat) (z : α) : α :=
  if k < nb then
    sweepT nb len off f (k + 1) (f (off + k * len) (off + k * len + len) z)
  else z

@[specialize] partial def sweepF (nb len off : Nat) (f : Nat → Nat → Float) (k : Nat)
    (acc : Float) : Float :=
  if k < nb then sweepF nb len off f (k + 1) (acc + f (off + k * len) (off + k * len + len))
  else acc

instance {n : Nat} : Inhabited (ResidualUpdate Float n) := ⟨⟨default, 0.0, 0.0⟩⟩

@[specialize] partial def sweepR {n : Nat} (nb len off : Nat)
    (f : Nat → Nat → T n → ResidualUpdate Float n) (k : Nat) (z : T n) (t : Float) :
    T n × Float :=
  if k < nb then
    let u := f (off + k * len) (off + k * len + len) z
    sweepR nb len off f (k + 1) u.r (t + u.weightedNormSq + u.normSq)
  else (z, t)

/-! ### Hand-written loops

Tail-recursive over a `USize` index with the upper bound as a parameter; the arithmetic and its
order are those of the kernels (`y[i] + a * x[i]`, `x[i] + a * y[i]`, `a * x[i]`,
`acc + x[i] * y[i]`, `acc + x[i] * x[i]`, `acc + (x[i] * y[i]) * w[i]`, from `acc = 0`, in
increasing `i`; the residual `v = r[i] - a * Ad[i]`, `acc₁ + (v * v) * w[i]`, `acc₂ + v * v`). -/

/-- The `USize` bound `hi` and its proof. -/
def bound (n hi : Nat) (h : hi ≤ n) : { stop : USize // stop.toNat ≤ n } :=
  ⟨hi.toUSize, by
    simp only [Nat.toUSize]
    exact Nat.le_trans (Nat.mod_le _ _) h⟩

partial def axpyLoop {n : Nat} (a : Float) (x : T n) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : T n) : T n :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    axpyLoop a x stop hs (i + 1) (z.uset i (z.uget i hi + a * x.uget i hi) hi)
  else z

/-- A verbatim copy of `axpyLoop` under another name: the control row compares the two, which
are the same instructions at other addresses, so their ratio is the noise of code placement. -/
partial def axpyLoopCopy {n : Nat} (a : Float) (x : T n) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : T n) : T n :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    axpyLoopCopy a x stop hs (i + 1) (z.uset i (z.uget i hi + a * x.uget i hi) hi)
  else z

partial def xpayLoop {n : Nat} (a : Float) (x : T n) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : T n) : T n :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    xpayLoop a x stop hs (i + 1) (z.uset i (x.uget i hi + a * z.uget i hi) hi)
  else z

partial def scalLoop {n : Nat} (a : Float) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : T n) : T n :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    scalLoop a stop hs (i + 1) (z.uset i (a * z.uget i hi) hi)
  else z

/-- A verbatim copy of `scalLoop`, for the control row. -/
partial def scalLoopCopy {n : Nat} (a : Float) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (z : T n) : T n :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    scalLoopCopy a stop hs (i + 1) (z.uset i (a * z.uget i hi) hi)
  else z

partial def dotLoop {n : Nat} (x y : T n) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (acc : Float) : Float :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    dotLoop x y stop hs (i + 1) (acc + x.uget i hi * y.uget i hi)
  else acc

partial def weightedDotLoop {n : Nat} (w x y : T n) (stop : USize) (hs : stop.toNat ≤ n)
    (i : USize) (acc : Float) : Float :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    weightedDotLoop w x y stop hs (i + 1) (acc + (x.uget i hi * y.uget i hi) * w.uget i hi)
  else acc

partial def residualLoop {n : Nat} (a : Float) (Ad w : T n) (stop : USize)
    (hs : stop.toNat ≤ n) (i : USize) (r : T n) (s₁ s₂ : Float) : ResidualUpdate Float n :=
  if h : i < stop then
    have hi : i.toNat < n * 1 := by
      have := USize.lt_iff_toNat_lt.mp h
      omega
    let v := r.uget i hi - a * Ad.uget i hi
    let sq := v * v
    residualLoop a Ad w stop hs (i + 1) (r.uset i v hi) (s₁ + sq * w.uget i hi) (s₂ + sq)
  else { r := r, weightedNormSq := s₁, normSq := s₂ }

/-! ### The rows -/

/-- All seven kernels on one pool shape: `nb` blocks of length `len` from `off` in a pool of `n`.
A block outside the pool is skipped. `one` is `1` at run time; the scale factors are close to `1` so that the threaded results stay
finite and normal. -/
def benchShape (n nb len off : Nat) (label : String) (one : Float) :
    IO Unit := do
  let a := one - 1e-9 * one
  let eps := 1e-9 * one
  let x := mkFloat n one
  let y := mkFloat n (2.0 * one)
  let w := mkFloat n (0.5 * one)
  let Ad := mkFloat n (0.25 * one)
  let sw {α : Type} (f : Nat → Nat → α → α) (z : α) : α := sweepT nb len off f 0 z
  -- element-wise, the output is threaded
  timePair "axpyRange" label nb (mkFloat n one) (mkFloat n one)
    (fun z => sw (fun lo hi z => if h : hi ≤ n then axpyRange eps x z lo hi h else z) z)
    (fun z => sw (fun lo hi z =>
      if h : hi ≤ n then let b := bound n hi h; axpyLoop eps x b.1 b.2 lo.toUSize z else z) z)
    sumFloat
  -- control: `axpyLoop` against an identical copy of itself
  timePair "control axpyLoop copy" label nb (mkFloat n one) (mkFloat n one)
    (fun z => sw (fun lo hi z =>
      if h : hi ≤ n then let b := bound n hi h; axpyLoopCopy eps x b.1 b.2 lo.toUSize z else z) z)
    (fun z => sw (fun lo hi z =>
      if h : hi ≤ n then let b := bound n hi h; axpyLoop eps x b.1 b.2 lo.toUSize z else z) z)
    sumFloat
  timePair "control scalLoop copy" label nb (mkFloat n one) (mkFloat n one)
    (fun z => sw (fun lo hi z =>
      if h : hi ≤ n then let b := bound n hi h; scalLoopCopy a b.1 b.2 lo.toUSize z else z) z)
    (fun z => sw (fun lo hi z =>
      if h : hi ≤ n then let b := bound n hi h; scalLoop a b.1 b.2 lo.toUSize z else z) z)
    sumFloat
  timePair "xpayRange" label nb (mkFloat n one) (mkFloat n one)
    (fun z => sw (fun lo hi z => if h : hi ≤ n then xpayRange a x z lo hi h else z) z)
    (fun z => sw (fun lo hi z =>
      if h : hi ≤ n then let b := bound n hi h; xpayLoop a x b.1 b.2 lo.toUSize z else z) z)
    sumFloat
  timePair "scalRange" label nb (mkFloat n one) (mkFloat n one)
    (fun z => sw (fun lo hi z => if h : hi ≤ n then scalRange a z lo hi h else z) z)
    (fun z => sw (fun lo hi z =>
      if h : hi ≤ n then let b := bound n hi h; scalLoop a b.1 b.2 lo.toUSize z else z) z)
    sumFloat
  -- reductions, the sum is threaded
  timePair "dotRange" label nb 0.0 0.0
    (fun t => t * 0.0 + sweepF nb len off (fun lo hi =>
      if h : hi ≤ n then dotRange x y lo hi h else 0.0) 0 0.0 + one)
    (fun t => t * 0.0 + sweepF nb len off (fun lo hi =>
      if h : hi ≤ n then let b := bound n hi h; dotLoop x y b.1 b.2 lo.toUSize 0.0 else 0.0)
      0 0.0 + one) id
  timePair "normSqRange" label nb 0.0 0.0
    (fun t => t * 0.0 + sweepF nb len off (fun lo hi =>
      if h : hi ≤ n then normSqRange x lo hi h else 0.0) 0 0.0 + one)
    (fun t => t * 0.0 + sweepF nb len off (fun lo hi =>
      if h : hi ≤ n then let b := bound n hi h; dotLoop x x b.1 b.2 lo.toUSize 0.0 else 0.0)
      0 0.0 + one) id
  timePair "weightedDotRange" label nb 0.0 0.0
    (fun t => t * 0.0 + sweepF nb len off (fun lo hi =>
      if h : hi ≤ n then weightedDotRange w x y lo hi h else 0.0) 0 0.0 + one)
    (fun t => t * 0.0 + sweepF nb len off (fun lo hi =>
      if h : hi ≤ n then
        let b := bound n hi h; weightedDotLoop w x y b.1 b.2 lo.toUSize 0.0 else 0.0)
      0 0.0 + one) id
  -- fused: the residual and the two sums are threaded
  timePair "residualUpdateRange" label nb (mkFloat n one, 0.0) (mkFloat n one, 0.0)
    (fun (z, t) =>
      let (z, s) := sweepR nb len off (fun lo hi z =>
        if h : hi ≤ n then residualUpdateRange eps Ad w z lo hi h
        else { r := z, weightedNormSq := 0.0, normSq := 0.0 }) 0 z 0.0
      (z, t * 0.0 + s + one))
    (fun (z, t) =>
      let (z, s) := sweepR nb len off (fun lo hi z =>
        if h : hi ≤ n then
          let b := bound n hi h; residualLoop eps Ad w b.1 b.2 lo.toUSize z 0.0 0.0
        else { r := z, weightedNormSq := 0.0, normSq := 0.0 }) 0 z 0.0
      (z, t * 0.0 + s + one))
    (fun (z, t) => sumFloat z + t)

end Benchmarks.RangeKernelsBenchmark

open Benchmarks.RangeKernelsBenchmark in
def main : IO Unit := do
  let one ← runtimeOne
  let k := (one - 1.0).toUInt64.toNat
  IO.println "Range kernels vs hand-written loops (ns per kernel call, best trial)"
  printHeader
  -- length 0: 4095 empty blocks of the same pool, the cost of the call alone
  benchShape (65536 + k) (4095 + k) k (3 + k) "0" one
  -- length 16: 4095 blocks of a pool of 65536, from offset 3
  benchShape (65536 + k) (4095 + k) (16 + k) (3 + k) "16" one
  -- length 4096: one block of a pool of 16384, from offset 4097
  benchShape (16384 + k) (1 + k) (4096 + k) (4097 + k) "4096" one
  -- length 10^6: one block of a pool of 1.2 * 10^6, from offset 100000
  benchShape (1200000 + k) (1 + k) (1000000 + k) (100000 + k) "1000000" one
