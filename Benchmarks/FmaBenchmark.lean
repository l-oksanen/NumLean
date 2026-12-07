/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import NumLean

/-!
# `fma` and error-free transformation benchmark

`ROps.fma` compiles to a call to C `fma`/`fmaf` (an inline `vfmadd` with `-mfma`, see the
lakefile); `a * b + c` is two inline instructions. Each row times a baseline and a
candidate over packed storage: `Float` elements live in a `FloatArray`, `Float32` elements in a
`ByteArray` (`NumLean.Bytes.readFloat32`/`writeFloat32`, an inline `memcpy`), never boxed. The two
sides run alternately run by run (the `timePair` pattern of `ForAllBenchmark` and `FloorBenchmark`)
because the clock of a laptop core moves 1.6–3.6 GHz within one execution.

Rows (per element):

* `fma map`: `out[i] = ROps.fma a[i] b[i] c[i]` against `out[i] = a[i] * b[i] + c[i]`; independent
  iterations (throughput).
* `fma chain`: `acc = ROps.fma a[i] b[i] acc` against `acc = a[i] * b[i] + acc`; a dependent chain
  (latency, a dot product).
* `twoSum`, `fastTwoSum`, `twoProd`: the library functions (`NumLean.IEEEBinary.twoSum`, …,
  generic in `[ROps F] [IEEEBinary F]`, here specialised at `Float`/`Float32`) writing both
  components, against the plain `a + b` (resp. `a * b`) written once, and against a hand-inlined
  copy of the same arithmetic on `Float` (does the generic code lose to the inlined copy?).

Run with `lake exe fmaBenchmark [n] [runs] [order]`; `order` (0 or 1) selects which side runs first
in the first run. `Benchmarks/fmaBenchmark.sh` runs it pinned and gated.

`fmaBenchmark --lines [n [runs]]` is the machine-readable mode read by `scripts/c_baseline.sh`: it
runs only the library side of each row (`fma`, `twoSum`, `fastTwoSum`, `twoProd`), without its
comparison side, and prints on stdout exactly one line `kernel n ns_per_op` per kernel (the minimum
over `runs` of the time of one pass, per element) and nothing else there. The checksum of the last
run of each kernel goes to stderr as `guard <kernel> <bits>` (`Float.toBits`). The C baseline
`Benchmarks/CBaseline/fma.c` generates the same data, does the same operations and prints the same
kernels and guards; run by hand with the same arguments the guards must be equal.
-/

open NumLean

namespace Benchmarks.FmaBenchmark

@[inline] def nextRand (s : UInt64) : UInt64 :=
  let s := s ^^^ (s <<< 13)
  let s := s ^^^ (s >>> 7)
  s ^^^ (s <<< 17)

/-- Three arrays of `n` values: `a, b ∈ [1/2, 3/2)` and `c ∈ [-1, 1)`; no overflow, no
subnormals, so the timing does not depend on the data. -/
def makeData (n : Nat) : FloatArray × FloatArray × FloatArray := Id.run do
  let mut s : UInt64 := 88172645463325252
  let mut as : FloatArray := FloatArray.emptyWithCapacity n
  let mut bs : FloatArray := FloatArray.emptyWithCapacity n
  let mut cs : FloatArray := FloatArray.emptyWithCapacity n
  for _ in [0:n] do
    s := nextRand s
    let u := s.toFloat / 18446744073709551616.0
    s := nextRand s
    let v := s.toFloat / 18446744073709551616.0
    s := nextRand s
    let w := s.toFloat / 18446744073709551616.0
    as := as.push (u + 0.5)
    bs := bs.push (v + 0.5)
    cs := cs.push (2.0 * w - 1.0)
  return (as, bs, cs)

/-! ## Packed storage -/

/-- The `Float32` values of `xs` packed into a `ByteArray`, 4 bytes each. -/
def packF32 (xs : FloatArray) : ByteArray := Id.run do
  let n := xs.size
  let mut bs := Bytes.zeros (4 * n)
  for i in [0:n] do
    if h : 4 * i + 4 ≤ bs.size then
      bs := Bytes.writeFloat32 bs (4 * i) (xs.get! i).toFloat32 h
  return bs

@[inline] def getF32 (bs : ByteArray) (i : Nat) : Float32 :=
  if h : 4 * i + 4 ≤ bs.size then Bytes.readFloat32 bs (4 * i) h else 0

@[inline] def setF32 (bs : ByteArray) (i : Nat) (x : Float32) : ByteArray :=
  if h : 4 * i + 4 ≤ bs.size then Bytes.writeFloat32 bs (4 * i) x h else bs

@[inline] def getF64 (xs : FloatArray) (i : Nat) : Float := xs.get! i
@[inline] def setF64 (xs : FloatArray) (i : Nat) (x : Float) : FloatArray := xs.set! i x

def zerosF64 (n : Nat) : FloatArray := Id.run do
  let mut xs : FloatArray := FloatArray.emptyWithCapacity n
  for _ in [0:n] do
    xs := xs.push 0.0
  return xs

/-! ## Kernels, generic in the element type and the storage (specialised at the call sites) -/

/-- `out[i] = f a[i] b[i] c[i]`. -/
@[specialize] def map3 {F S : Type} (f : F → F → F → F) (ga gb gc : Nat → F) (set : S → Nat → F → S)
    (out : S) (n : Nat) : S := Id.run do
  let mut out := out
  for i in [0:n] do
    out := set out i (f (ga i) (gb i) (gc i))
  return out

/-- `acc = f a[i] b[i] acc`. -/
@[specialize] def chain {F : Type} (f : F → F → F → F) (ga gb : Nat → F) (z : F) (n : Nat) : F :=
  Id.run do
    let mut acc := z
    for i in [0:n] do
      acc := f (ga i) (gb i) acc
    return acc

/-- `(out1[i], out2[i]) = f a[i] b[i]`, a pair-valued operation. -/
@[specialize] def map2P {F S : Type} (f : F → F → F × F) (ga gb : Nat → F) (set : S → Nat → F → S)
    (out1 out2 : S) (n : Nat) : S × S := Id.run do
  let mut out1 := out1
  let mut out2 := out2
  for i in [0:n] do
    let r := f (ga i) (gb i)
    out1 := set out1 i r.1
    out2 := set out2 i r.2
  return (out1, out2)

/-- `out[i] = f a[i] b[i]`. -/
@[specialize] def map2 {F S : Type} (f : F → F → F) (ga gb : Nat → F) (set : S → Nat → F → S)
    (out : S) (n : Nat) : S := Id.run do
  let mut out := out
  for i in [0:n] do
    out := set out i (f (ga i) (gb i))
  return out

/-! ## Hand-inlined copies of the error-free transformations on `Float` -/

@[inline] def twoSumI (a b : Float) : Float × Float :=
  let s := a + b
  let a' := s - b
  let b' := s - a'
  (s, (a - a') + (b - b'))

@[inline] def fastTwoSumI (a b : Float) : Float × Float :=
  let s := a + b
  let z := s - a
  (s, b - z)

@[inline] def twoProdI (a b : Float) : Float × Float :=
  let p := a * b
  (p, Float.fma a b (-p))

/-! ## Timing -/

def median (a : Array Nat) : Nat :=
  let s := a.qsort (· < ·)
  s[s.size / 2]!

def minimum (a : Array Nat) : Nat := a.foldl min (a.getD 0 0)

/-- Time `base` and `new` alternately, run by run (the first run starts with `base` iff
`order = 0`), and print the minimum and the median over the runs in ns/element and the ratio
`new / base` of the medians and of the minima. Each side returns a checksum, printed so that
nothing is dead code. -/
def timePair (name : String) (n runs order : Nat) (base new : Nat → IO Float) : IO Unit := do
  let mut guardBase ← base 0
  let mut guardNew ← new 0
  let mut nsBase : Array Nat := #[]
  let mut nsNew : Array Nat := #[]
  for run in [0:runs] do
    if (run + order) % 2 == 0 then
      let t0 ← IO.monoNanosNow
      guardBase ← base (run + 1)
      let t1 ← IO.monoNanosNow
      guardNew ← new (run + 1)
      let t2 ← IO.monoNanosNow
      nsBase := nsBase.push (t1 - t0)
      nsNew := nsNew.push (t2 - t1)
    else
      let t0 ← IO.monoNanosNow
      guardNew ← new (run + 1)
      let t1 ← IO.monoNanosNow
      guardBase ← base (run + 1)
      let t2 ← IO.monoNanosNow
      nsNew := nsNew.push (t1 - t0)
      nsBase := nsBase.push (t2 - t1)
  let per (ns : Nat) : Float := Float.ofNat ns / Float.ofNat n
  let ratio (a b : Nat) : Float := Float.ofNat a / Float.ofNat b
  IO.println s!"{name} | base min {per (minimum nsBase)} med {per (median nsBase)} | new min {per (minimum nsNew)} med {per (median nsNew)} | new/base min {ratio (minimum nsNew) (minimum nsBase)} med {ratio (median nsNew) (median nsBase)} | guards {guardBase} {guardNew}"

/-- Checksum of the output array(s): a few entries, perturbed by the run token. -/
def csF64 (xs : FloatArray) (t : Nat) : Float :=
  xs.get! 0 + xs.get! (xs.size / 2) + xs.get! (xs.size - 1) + t.toFloat * 1e-9
def csF32 (xs : ByteArray) (t : Nat) : Float :=
  (getF32 xs 0).toFloat + (getF32 xs (xs.size / 8)).toFloat + (getF32 xs (xs.size / 4 - 1)).toFloat
    + t.toFloat * 1e-9

/-- All rows over the data `a, b, c`. -/
def runAll (a b c : FloatArray) (runs order : Nat) : IO Unit := do
  let n := a.size
  let a32 := packF32 a
  let b32 := packF32 b
  let c32 := packF32 c
  let z64 := zerosF64 n
  let z32 := Bytes.zeros (4 * n)
  let ga := getF64 a
  let gb := getF64 b
  let gc := getF64 c
  let ga' := getF32 a32
  let gb' := getF32 b32
  let gc' := getF32 c32
  IO.println s!"--- n = {n}, runs = {runs}, order = {order} (ns/element; base is the first side)"
  -- fma: independent iterations
  timePair "fma map      Float   (a*b+c vs fma)" n runs order
    (fun t => pure (csF64 (map3 (fun x y z => x * y + z) ga gb gc setF64 z64 n) t))
    (fun t => pure (csF64 (map3 (ROps.fma (R := Float)) ga gb gc setF64 z64 n) t))
  timePair "fma map      Float32 (a*b+c vs fma)" n runs order
    (fun t => pure (csF32 (map3 (fun x y z => x * y + z) ga' gb' gc' setF32 z32 n) t))
    (fun t => pure (csF32 (map3 (ROps.fma (R := Float32)) ga' gb' gc' setF32 z32 n) t))
  -- fma: dependent chain (dot product)
  timePair "fma chain    Float   (a*b+acc vs fma)" n runs order
    (fun t => pure (chain (fun x y z => x * y + z) ga gb 0.0 n + t.toFloat * 1e-9))
    (fun t => pure (chain (ROps.fma (R := Float)) ga gb 0.0 n + t.toFloat * 1e-9))
  timePair "fma chain    Float32 (a*b+acc vs fma)" n runs order
    (fun t => pure ((chain (fun x y z => x * y + z) ga' gb' (0.0 : Float32) n).toFloat
      + t.toFloat * 1e-9))
    (fun t => pure ((chain (ROps.fma (R := Float32)) ga' gb' (0.0 : Float32) n).toFloat
      + t.toFloat * 1e-9))
  -- error-free transformations against one plain operation
  timePair "twoSum       Float   (a+b vs twoSum)" n runs order
    (fun t => pure (csF64 (map2 (· + ·) ga gb setF64 z64 n) t))
    (fun t => pure (csF64 (map2P (IEEEBinary.twoSum (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timePair "twoSum       Float32 (a+b vs twoSum)" n runs order
    (fun t => pure (csF32 (map2 (· + ·) ga' gb' setF32 z32 n) t))
    (fun t => pure (csF32 (map2P (IEEEBinary.twoSum (F := Float32)) ga' gb' setF32 z32 z32 n).2 t))
  timePair "fastTwoSum   Float   (a+b vs fastTwoSum)" n runs order
    (fun t => pure (csF64 (map2 (· + ·) ga gb setF64 z64 n) t))
    (fun t => pure (csF64 (map2P (IEEEBinary.fastTwoSum (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timePair "fastTwoSum   Float32 (a+b vs fastTwoSum)" n runs order
    (fun t => pure (csF32 (map2 (· + ·) ga' gb' setF32 z32 n) t))
    (fun t => pure (csF32 (map2P (IEEEBinary.fastTwoSum (F := Float32)) ga' gb' setF32 z32 z32 n).2 t))
  timePair "twoProd      Float   (a*b vs twoProd)" n runs order
    (fun t => pure (csF64 (map2 (· * ·) ga gb setF64 z64 n) t))
    (fun t => pure (csF64 (map2P (IEEEBinary.twoProd (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timePair "twoProd      Float32 (a*b vs twoProd)" n runs order
    (fun t => pure (csF32 (map2 (· * ·) ga' gb' setF32 z32 n) t))
    (fun t => pure (csF32 (map2P (IEEEBinary.twoProd (F := Float32)) ga' gb' setF32 z32 z32 n).2 t))
  -- library (generic) against a hand-inlined copy
  timePair "twoSum       Float   (inlined copy vs library)" n runs order
    (fun t => pure (csF64 (map2P twoSumI ga gb setF64 z64 z64 n).2 t))
    (fun t => pure (csF64 (map2P (IEEEBinary.twoSum (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timePair "fastTwoSum   Float   (inlined copy vs library)" n runs order
    (fun t => pure (csF64 (map2P fastTwoSumI ga gb setF64 z64 z64 n).2 t))
    (fun t => pure (csF64 (map2P (IEEEBinary.fastTwoSum (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timePair "twoProd      Float   (inlined copy vs library)" n runs order
    (fun t => pure (csF64 (map2P twoProdI ga gb setF64 z64 z64 n).2 t))
    (fun t => pure (csF64 (map2P (IEEEBinary.twoProd (F := Float)) ga gb setF64 z64 z64 n).2 t))

/-! ## The machine-readable mode `--lines` -/

/-- `ns / n` as a decimal with six digits, computed on integers. -/
def fmtNsPerOp (ns n : Nat) : String :=
  let micro := ns * 1000000 / n
  let frac := toString (micro % 1000000)
  s!"{micro / 1000000}.{"".pushn '0' (6 - frac.length)}{frac}"

/-- Time the library side `lib` alone: one untimed warm-up pass (token 0), then `runs` timed passes
(tokens `1 … runs`). Prints `name n ns_per_op` (minimum over the runs) on stdout and the checksum of the
last pass on stderr. -/
def timeLine (name : String) (n runs : Nat) (lib : Nat → IO Float) : IO Unit := do
  let mut guard ← lib 0
  let mut best : Nat := 0
  for run in [0:runs] do
    let t0 ← IO.monoNanosNow
    guard ← lib (run + 1)
    let t1 ← IO.monoNanosNow
    best := if run == 0 then t1 - t0 else min best (t1 - t0)
  IO.println s!"{name} {n} {fmtNsPerOp best n}"
  IO.eprintln s!"guard {name} {guard.toBits}"

/-- The library side of every row of `runAll`, for `--lines`. -/
def runLines (a b c : FloatArray) (runs : Nat) : IO Unit := do
  let n := a.size
  let a32 := packF32 a
  let b32 := packF32 b
  let c32 := packF32 c
  let z64 := zerosF64 n
  let z32 := Bytes.zeros (4 * n)
  let ga := getF64 a
  let gb := getF64 b
  let gc := getF64 c
  let ga' := getF32 a32
  let gb' := getF32 b32
  let gc' := getF32 c32
  timeLine "fma_map_f64" n runs
    (fun t => pure (csF64 (map3 (ROps.fma (R := Float)) ga gb gc setF64 z64 n) t))
  timeLine "fma_map_f32" n runs
    (fun t => pure (csF32 (map3 (ROps.fma (R := Float32)) ga' gb' gc' setF32 z32 n) t))
  timeLine "fma_chain_f64" n runs
    (fun t => pure (chain (ROps.fma (R := Float)) ga gb 0.0 n + t.toFloat * 1e-9))
  timeLine "fma_chain_f32" n runs
    (fun t => pure ((chain (ROps.fma (R := Float32)) ga' gb' (0.0 : Float32) n).toFloat
      + t.toFloat * 1e-9))
  timeLine "two_sum_f64" n runs
    (fun t => pure (csF64 (map2P (IEEEBinary.twoSum (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timeLine "two_sum_f32" n runs
    (fun t => pure (csF32 (map2P (IEEEBinary.twoSum (F := Float32)) ga' gb' setF32 z32 z32 n).2 t))
  timeLine "fast_two_sum_f64" n runs
    (fun t => pure (csF64 (map2P (IEEEBinary.fastTwoSum (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timeLine "fast_two_sum_f32" n runs
    (fun t => pure (csF32 (map2P (IEEEBinary.fastTwoSum (F := Float32)) ga' gb' setF32 z32 z32 n).2 t))
  timeLine "two_prod_f64" n runs
    (fun t => pure (csF64 (map2P (IEEEBinary.twoProd (F := Float)) ga gb setF64 z64 z64 n).2 t))
  timeLine "two_prod_f32" n runs
    (fun t => pure (csF32 (map2P (IEEEBinary.twoProd (F := Float32)) ga' gb' setF32 z32 z32 n).2 t))

def run (args : List String) : IO Unit := do
  if args.head? == some "--lines" then
    let n := (args.getD 1 "1000000").toNat!
    let runs := (args.getD 2 "16").toNat!
    let (a, b, c) := makeData n
    runLines a b c runs
    return
  let n := (args.getD 0 "1000000").toNat!
  let runs := (args.getD 1 "16").toNat!
  let order := (args.getD 2 "0").toNat!
  IO.println "fma / error-free transformation benchmark: packed FloatArray (Float) and ByteArray (Float32)"
  let (a, b, c) := makeData n
  runAll a b c runs order

end Benchmarks.FmaBenchmark

def main (args : List String) : IO Unit :=
  Benchmarks.FmaBenchmark.run args
