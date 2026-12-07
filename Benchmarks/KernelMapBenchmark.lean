/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# `Tensor.map`, `logSumExp` and `softmax` against reference forms

Four kernels at `Float64`, at `n = 1000` and `n = 10^6` entries, in the machine-readable mode read by
`scripts/c_baseline.sh`. The script runs any command on its `--c` side, here this executable again:

* `kernelMapBenchmark --lines new`: the library side;
* `kernelMapBenchmark --lines ref`: the reference side.

Each mode prints on stdout only lines `kernel n ns_per_op` (ns per entry, the minimum over the trials
of the time of one call) and the checksums `guard <kernel> <n> <bits>` on stderr; the two modes must
print equal guards (the checksum of every entry of the result of the call with `salt = 0`).

| kernel       | new                                                    | ref                                         |
|--------------|--------------------------------------------------------|---------------------------------------------|
| `map_owned`  | `x.map fun v => 2 * sin v + exp v`, `x` exclusive      | `Buffer.mapInPlace` of the same function    |
| `map_shared` | the same map, `x` used again afterwards (shared)       | `Buffer.map` of the same function           |
| `logsumexp`  | `Tensor.logSumExp`                                     | `Master.logSumExp`                          |
| `softmax`    | `Tensor.softmax`                                       | `Master.softmax`                            |

`Master` holds verbatim copies of `maxEntry` (`NumLean/Tensor/Operations.lean`) and of `sumExpSub`,
`logSumExp` and `softmax` (`NumLean/Tensor/Operations.lean`) as they were written with
`Fin.foldl` (`Fin.foldl` max, `Fin.foldl` sum of `exp (x[i] - m)`, `Tensor.ofFn` quotient).

**Harness.** Every call gets a fresh input, built outside the timed region from a run-time `salt`
(`mkInput`, `@[noinline]`): the calls are therefore neither shared nor hoistable, and `map_owned`
runs on an exclusive buffer, so that it runs in place (iterating the map on its own output would
diverge to `inf`/`NaN`, which libm handles on a fast path). Only the call itself is between the two
clock reads. A trial makes `reps` calls, `reps` doubling until the timed part is at least `minTrialNs`;
the kernel reports the minimum of `trials` trials. The inputs are finite values in `[-10, 10)`.

Run pinned to an idle core: `scripts/c_baseline.sh --bench kernel_map --lean 'env LD_LIBRARY_PATH=.lake/build/lib
.lake/build/bin/kernelMapBenchmark --lines new' --c 'env LD_LIBRARY_PATH=.lake/build/lib
.lake/build/bin/kernelMapBenchmark --lines ref' --budget Benchmarks/CBaseline/kernel_map.budget`.
-/

open NumLean

/-! ### `Master`: the `Fin.foldl` definitions -/

namespace Benchmarks.KernelMapBenchmark.Master

variable {R Rs : Type} [ROps R] [ArrayType Rs R] [HasDefaultFlatRepr R Rs]

/-- The maximum of the entries of a nonempty vector tensor: a computable loop without allocation,
`NaN`-propagating like `ROps.max`. -/
@[inline] def maxEntry {n : ℕ} (x : Tensor R (Fin (n + 1))) : R :=
  Fin.foldl n (fun m i => ROps.max m x[i.succ]) x[0]

/-- The sum of the shifted exponentials `exp (xᵢ - m)`: a left-to-right loop from `0`. -/
@[inline] def sumExpSub {n : ℕ} (x : R^[n + 1]) (m : R) : R :=
  Fin.foldl (n + 1) (fun s i => s + ROps.exp (x[i] - m)) 0

/-- Max-shifted `logsumexp`: `m + log (Σ exp (xᵢ - m))` with `m = max xᵢ`. -/
def logSumExp {n : ℕ} (x : R^[n + 1]) : R :=
  let m := maxEntry x
  m + ROps.log (sumExpSub x m)

/-- Max-shifted `softmax`: `exp (xᵢ - m) / Σ exp (xⱼ - m)` with `m = max xᵢ`. -/
def softmax {n : ℕ} (x : R^[n + 1]) : R^[n + 1] :=
  let m := maxEntry x
  let s := sumExpSub x m
  Tensor.ofFn fun i => ROps.exp (x[i] - m) / s

end Benchmarks.KernelMapBenchmark.Master

namespace Benchmarks.KernelMapBenchmark

/-! ### Inputs and checksums -/

/-- A float in `[-10, 10)` from an index and a run-time salt. -/
@[inline] def value (salt i : Nat) : Float :=
  ((i * 17 + salt * 7919 + 13) % 2048).toUInt64.toFloat / 102.4 - 10.0

/-- The input of one call: `m + 1` entries, fresh memory. -/
@[noinline] def mkInput (m salt : Nat) : Float64^[m + 1] :=
  Tensor.ofFn fun i : Fin (m + 1) => value salt i.val

@[inline] def mix (h : UInt64) (x : Float) : UInt64 := (h ^^^ x.toBits) * 1099511628211

/-- A cheap sample of a result (three entries): the sink of the timed calls. -/
def sample (m : Nat) (b : Buffer Float) : UInt64 :=
  mix (mix (mix 14695981039346656037 (b.get! 0)) (b.get! (m / 2))) (b.get! m)

/-- The checksum of every entry of a result. -/
def checksum (m : Nat) (b : Buffer Float) : UInt64 := Id.run do
  let mut h : UInt64 := 14695981039346656037
  for i in [0:m + 1] do
    h := mix h (b.get! i)
  return h

/-! ### The kernels

Each takes the size `m` (the tensor has `m + 1` entries); a tensor result is returned as its
`Buffer Float`, the `logSumExp` as a `Float`. -/

@[noinline] def newMapOwned (m : Nat) (x : Float64^[m + 1]) : Buffer Float :=
  (x.map fun v => 2 * ROps.sin v + ROps.exp v).data

@[noinline] def refMapOwned (m : Nat) (x : Float64^[m + 1]) : Buffer Float :=
  Buffer.mapInPlace (fun v => 2 * ROps.sin v + ROps.exp v) x.data

/-- `x` stays alive in the caller, so the map cannot run in place. -/
@[noinline] def newMapShared (m : Nat) (x : Float64^[m + 1]) : Buffer Float :=
  (x.map fun v => 2 * ROps.sin v + ROps.exp v).data

@[noinline] def refMapShared (m : Nat) (x : Float64^[m + 1]) : Buffer Float :=
  Buffer.map (fun v => 2 * ROps.sin v + ROps.exp v) x.data

@[noinline] def newLse (m : Nat) (x : Float64^[m + 1]) : Float := x.logSumExp

@[noinline] def refLse (m : Nat) (x : Float64^[m + 1]) : Float := Master.logSumExp x

@[noinline] def newSoftmax (m : Nat) (x : Float64^[m + 1]) : Buffer Float := x.softmax.data

@[noinline] def refSoftmax (m : Nat) (x : Float64^[m + 1]) : Buffer Float := (Master.softmax x).data

/-! ### Harness -/

/-- A trial is at least this long (ns of the timed calls). -/
def minTrialNs : Nat := 30000000

/-- Number of trials; the minimum is reported. -/
def trials : Nat := 15

/-- `fixed d x`: `x` with `d` decimals (`x ≥ 0`). -/
def fixed (d : Nat) (x : Float) : String :=
  let scale := (10 ^ d : Nat).toFloat
  let t := (x.abs * scale).round.toUInt64.toNat
  let digits := toString (t % 10 ^ d)
  s!"{t / 10 ^ d}." ++ "".pushn '0' (d - digits.length) ++ digits

/-- `reps` calls of `go` on fresh inputs `prep salt` (salts `s0, s0 + 1, …`), the timed part being
the calls only; returns the elapsed ns of the calls and the xor of the samples. -/
@[inline] def trial {α β : Type} (prep : Nat → α) (go : α → β) (smp : β → UInt64) (reps s0 : Nat) :
    IO (Nat × UInt64) := do
  let mut total := 0
  let mut sink : UInt64 := 0
  for r in [0:reps] do
    let a := prep (s0 + r)
    let t0 ← IO.monoNanosNow
    let b := go a
    let t1 ← IO.monoNanosNow
    total := total + (t1 - t0)
    sink := sink ^^^ smp b
  return (total, sink)

/-- Times the kernel `go` on inputs of `n` entries: prints `name n ns_per_entry` on stdout, and the
xor of the samples (keeps the calls alive) and the guard on stderr. `smp` is the cheap sample of a result that keeps the call alive and
`guard` the checksum of the result of the call with `salt = 0`. -/
@[inline] def timeKernel {α β : Type} (name : String) (n : Nat) (prep : Nat → α) (go : α → β)
    (smp : β → UInt64) (guard : β → UInt64) : IO Unit := do
  IO.eprintln s!"guard {name} {n} {guard (go (prep 0))}"
  let mut reps := 1
  let mut salt := 1
  let mut sink : UInt64 := 0
  let mut done := false
  while !done do
    let (ns, s) ← trial prep go smp reps salt
    salt := salt + reps
    sink := sink ^^^ s
    if ns ≥ minTrialNs then done := true
    else reps := reps * (if ns * 8 < minTrialNs then 8 else 2)
  let mut best : Nat := 0
  for k in [0:trials] do
    let (ns, s) ← trial prep go smp reps salt
    salt := salt + reps
    sink := sink ^^^ s
    if k == 0 || ns < best then best := ns
  let perOp := Float.ofNat best / Float.ofNat reps / Float.ofNat n
  IO.eprintln s!"sink {name} {n} {sink}"
  IO.println s!"{name} {n} {fixed 4 perOp}"

/-- A buffer-valued kernel `go m` at size `m`. -/
@[inline] def runBuf (name : String) (m : Nat) (go : (m : Nat) → Float64^[m + 1] → Buffer Float) :
    IO Unit :=
  timeKernel name (m + 1) (mkInput m) (go m) (sample m) (checksum m)

/-- The scalar-valued kernel `go m` at size `m`. -/
@[inline] def runScalar (name : String) (m : Nat) (go : (m : Nat) → Float64^[m + 1] → Float) :
    IO Unit :=
  timeKernel name (m + 1) (mkInput m) (go m) (fun x => mix 0 x) (fun x => mix 0 x)

/-- The shared input of `map_shared` is used again after the map (`mix` of its first entry), so
the map sees a shared buffer. -/
@[inline] def runShared (name : String) (m : Nat)
    (go : (m : Nat) → Float64^[m + 1] → Buffer Float) : IO Unit :=
  timeKernel name (m + 1) (mkInput m)
    (fun x => (go m x, x.data.get! 0))
    (fun p => sample m p.1 ^^^ p.2.toBits) (fun p => checksum m p.1 ^^^ p.2.toBits)

def sizes : List Nat := [999, 999999]

def runNew : IO Unit := do
  for m in sizes do
    runBuf "map_owned" m newMapOwned
    runShared "map_shared" m newMapShared
    runScalar "logsumexp" m newLse
    runBuf "softmax" m newSoftmax

def runRef : IO Unit := do
  for m in sizes do
    runBuf "map_owned" m refMapOwned
    runShared "map_shared" m refMapShared
    runScalar "logsumexp" m refLse
    runBuf "softmax" m refSoftmax

def run (args : List String) : IO UInt32 := do
  match args with
  | ["--lines", "new"] => runNew; return 0
  | ["--lines", "ref"] => runRef; return 0
  | _ =>
    IO.eprintln "usage: kernelMapBenchmark --lines (new|ref)"
    return 2

end Benchmarks.KernelMapBenchmark

def main (args : List String) : IO UInt32 :=
  Benchmarks.KernelMapBenchmark.run args
