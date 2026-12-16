/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Timing, data and formatting of the host benchmarks

The helpers of the benchmark programs of the host backend (`Benchmarks/Kernel/Host/*Bench.lean`, one `lean_exe`
each in `lakefile.lean`) and of the tuner of the host (`Tools/Tune/Host.lean`). Not a program.

* `iterate`, `timeLoop`, `timeLoopWith`: the best of `reps` loops of `iters` calls, in nanoseconds per call
  (`timeLoopWith` builds the state of a loop before its clock starts);
* `itersFor`: the number of calls of a loop for a problem of a given work;
* `timeCall`: the number of calls is doubled until a loop takes `calib` nanoseconds, then the best of `reps`
  loops of about `budget` nanoseconds each (the performance table and the tuner);
* `mk`, `first`: data in `[-2, 2]` and the first entry of a tensor, for a checksum;
* `showNs`, `fmt2`: a time with its unit, a number with two decimals.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host

open NumLean NumLean.Tensor

/-- `f` applied `k` times to `x`: a loop of its own, out of the monad, so that a run of the timed loop is a call
of `f` and a decrement. -/
@[specialize] def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterate f k (f x)

/-- The time of `iters` runs of `f` from `init r`, in nanoseconds per run: the best of `reps` measurements, and
the sum of `sink` of their results. The state of the measurement `r` is built before its clock starts. -/
@[specialize] def timeLoopWith {α : Type} (reps iters : Nat) (init : Nat → α) (f : α → α) (sink : α → Float) :
    IO (Float × Float) := do
  let mut best : Float := 1e30
  let mut acc : Float := 0
  for r in [0:reps] do
    let x0 := init r
    let t0 ← IO.monoNanosNow
    let x := iterate f iters x0
    let t1 ← IO.monoNanosNow
    acc := acc + sink x
    let dt := (t1 - t0).toFloat / iters.toFloat
    if dt < best then best := dt
  pure (best, acc)

/-- The time of `iters` runs of `f` from `init`, in nanoseconds per run: the best of `reps` measurements. -/
@[specialize] def timeLoop {α : Type} (reps iters : Nat) (init : α) (f : α → α) (sink : α → Float) :
    IO (Float × Float) :=
  timeLoopWith reps iters (fun _ => init) f sink

/-- The number of calls of a loop for a problem of `work` scalar operations: about `budget` operations, at most
`cap` calls. -/
def itersFor (work : Nat) (cap : Nat := 200000) (budget : Nat := 20000000) : Nat :=
  max 1 (min cap (budget / max 1 work))

/-- **The time of one call of `f`**, in nanoseconds. One call that is not timed comes first: the first launch of a kernel
compiles or loads it, and would end the calibration at one call. The number of calls is doubled until a loop takes
`calib` nanoseconds; then the best of `reps` loops of about `budget` nanoseconds (of the calls of the calibration when
`budget` is `0`). A call of more than a second is measured once (not at all from five seconds on). Returns the
time, the state after the last call and the number of calls of a loop. -/
@[specialize] def timeCall {α : Type} (reps : Nat) (init : α) (f : α → α) (calib : Float := 2e6)
    (budget : Float := 25e6) : IO (Float × α × Nat) := do
  let mut x := iterate f 1 init
  let mut iters := 1
  let mut per : Float := 0
  for _ in [0:40] do
    let t0 ← IO.monoNanosNow
    x := iterate f iters x
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0).toFloat
    per := dt / iters.toFloat
    if dt ≥ calib then break
    iters := iters * 2
  let mut best : Float := 1e30
  let mut reps := reps
  if per > 1e9 then
    best := per
    reps := if per > 5e9 then 0 else 1
  if budget > 0 then
    iters := max 1 (min 4000000 (budget / per).toUInt64.toNat)
  for _ in [0:reps] do
    let t0 ← IO.monoNanosNow
    x := iterate f iters x
    let t1 ← IO.monoNanosNow
    let dt := (t1 - t0).toFloat / iters.toFloat
    if dt < best then best := dt
  pure (best, x, iters)

section

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- Data in `[-2, 2]`. -/
@[specialize] def mk (ofFloat : Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat ((Float.ofNat (((i.val + seed) * 7919 + 13) % 4001) - 2000.0) * 0.001)

/-- The first entry of a tensor, for a checksum. -/
@[inline] def first (toFloat : R → Float) {m : Nat} (y : R^[m]) : Float :=
  if h : 0 < m then toFloat y[(⟨0, h⟩ : Fin m)] else 0

end

/-- `x` with two decimals. -/
def fmt2 (x : Float) : String :=
  let n := (x * 100).round.toUInt64.toNat
  s!"{n / 100}.{if n % 100 < 10 then "0" else ""}{n % 100}"

/-- A time in nanoseconds, in a readable unit. -/
def showNs (t : Float) : String :=
  if t < 1e3 then s!"{fmt2 t} ns" else if t < 1e6 then s!"{fmt2 (t / 1e3)} us"
  else if t < 1e9 then s!"{fmt2 (t / 1e6)} ms" else s!"{fmt2 (t / 1e9)} s"

/-! ### The loops of a map and a zip alone

What `Tensor.map` and `Tensor.zipWith` run below `KernelOps.loopBelow` entries. -/

/-- The Lean loop of a map. -/
@[inline] def mapLoop {X Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    (f : X → X) {n : Nat} (x : X^[n]) : X^[n] :=
  Tensor.updateLoop (fun _ v => f v) (fun _ _ _ v => f v) (fun _ _ _ => rfl) x

/-- The Lean loop of a zip. -/
@[inline] def zipLoop {X Ks K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
    (f : X → X → X) {n : Nat} (x y : X^[n]) : X^[n] :=
  Tensor.updateLoop (fun i v => f v y[i]) (fun hf i hi v => f v (Tensor.ugetEntry y i hi hf))
    (fun hf i hi => by funext v; rw [Tensor.Lemmas.ugetEntry_eq]) x

end NumLean.Benchmarks.Host
