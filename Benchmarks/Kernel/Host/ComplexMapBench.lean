/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# Timings of element-wise maps of complex tensors: the launch against the Lean loop

Not a test: `lake build hostComplexMapBench && taskset -c CPU .lake/build/bin/hostComplexMapBench [REPS]`. One
thread. For maps written as a user writes them (`x.map fun z => …`, `x.zipWith …`) at `Complex64` and `Complex32`:
**map**, `Tensor.map` (the launch of the kernel on pairs of reals from `KernelOps.loopBelow` entries on); **loop**, the Lean loop
at every size (`mapLoop`, `zipLoop`). The results are compared bit for bit (`NaN`s aside).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.ComplexMapBench

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.Benchmarks.Host

/-! ### `Complex64` -/

@[noinline] def aff64 {n : Nat} (a : Complex64) (x : Complex64^[n]) : Complex64^[n] := x.map fun z => a * z + z
@[noinline] def aff64L {n : Nat} (a : Complex64) (x : Complex64^[n]) : Complex64^[n] :=
  mapLoop (fun z => a * z + z) x
@[noinline] def div64 {n : Nat} (x : Complex64^[n]) : Complex64^[n] := x.map fun z => (z * z - star z) / (z + z * z)
@[noinline] def div64L {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  mapLoop (fun z => (z * z - star z) / (z + z * z)) x
@[noinline] def abs64 {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  x.map fun z => RCOps.make (RCOps.cabs z) (ROps.exp (RCOps.im z))
@[noinline] def abs64L {n : Nat} (x : Complex64^[n]) : Complex64^[n] :=
  mapLoop (fun z => RCOps.make (RCOps.cabs z) (ROps.exp (RCOps.im z))) x
@[noinline] def zip64 {n : Nat} (y : @& Complex64^[n]) (x : Complex64^[n]) : Complex64^[n] :=
  x.zipWith (fun u v => u * v + u) y
@[noinline] def zip64L {n : Nat} (y : @& Complex64^[n]) (x : Complex64^[n]) : Complex64^[n] :=
  zipLoop (fun u v => u * v + u) x y

/-! ### `Complex32` -/

@[noinline] def aff32 {n : Nat} (a : Complex32) (x : Complex32^[n]) : Complex32^[n] := x.map fun z => a * z + z
@[noinline] def aff32L {n : Nat} (a : Complex32) (x : Complex32^[n]) : Complex32^[n] :=
  mapLoop (fun z => a * z + z) x
@[noinline] def div32 {n : Nat} (x : Complex32^[n]) : Complex32^[n] := x.map fun z => (z * z - star z) / (z + z * z)
@[noinline] def div32L {n : Nat} (x : Complex32^[n]) : Complex32^[n] :=
  mapLoop (fun z => (z * z - star z) / (z + z * z)) x

/-- Complex data with zeros. -/
def mk64 (n seed : Nat) : Complex64^[n] :=
  Tensor.ofFn fun i => ⟨(Float.ofNat (((i.val + seed) * 7919 + 13) % 601) - 300.0) * 0.01,
    (Float.ofNat (((i.val + seed) * 104729 + 7) % 401) - 200.0) * 0.02⟩

/-- The same at `Complex32`. -/
def mk32 (n seed : Nat) : Complex32^[n] :=
  Tensor.ofFn fun i => ⟨((Float.ofNat (((i.val + seed) * 7919 + 13) % 601) - 300.0) * 0.01).toFloat32,
    ((Float.ofNat (((i.val + seed) * 104729 + 7) % 401) - 200.0) * 0.02).toFloat32⟩

/-- Equal bits (two `NaN`s count as equal). -/
def same64 {n : Nat} (a b : Complex64^[n]) : Bool :=
  (List.finRange n).all fun i =>
    (a[i].re.toBits == b[i].re.toBits || (a[i].re.isNaN && b[i].re.isNaN)) &&
    (a[i].im.toBits == b[i].im.toBits || (a[i].im.isNaN && b[i].im.isNaN))

/-- Equal bits (two `NaN`s count as equal). -/
def same32 {n : Nat} (a b : Complex32^[n]) : Bool :=
  (List.finRange n).all fun i =>
    (a[i].re.toBits == b[i].re.toBits || (a[i].re.isNaN && b[i].re.isNaN)) &&
    (a[i].im.toBits == b[i].im.toBits || (a[i].im.isNaN && b[i].im.isNaN))

/-- One row of timings. -/
def row64 {n : Nat} (op : String) (reps : Nat) (x0 : Complex64^[n]) (fk fl : Complex64^[n] → Complex64^[n]) :
    IO Unit := do
  let it := itersFor (4 * n)
  let sink (y : Complex64^[n]) : Float := if h : 0 < n then y[(⟨n - 1, by omega⟩ : Fin n)].re else 0
  let (tk, _) ← timeLoop reps it x0 fk sink
  let (tl, _) ← timeLoop reps it x0 fl sink
  IO.println s!"{op} c64 {n}: map {showNs tk}, loop {showNs tl}, loop/map {fmt2 (tl / tk)}, equal {same64 (fk x0) (fl x0)}"

/-- One row of timings. -/
def row32 {n : Nat} (op : String) (reps : Nat) (x0 : Complex32^[n]) (fk fl : Complex32^[n] → Complex32^[n]) :
    IO Unit := do
  let it := itersFor (4 * n)
  let sink (y : Complex32^[n]) : Float := if h : 0 < n then y[(⟨n - 1, by omega⟩ : Fin n)].re.toFloat else 0
  let (tk, _) ← timeLoop reps it x0 fk sink
  let (tl, _) ← timeLoop reps it x0 fl sink
  IO.println s!"{op} c32 {n}: map {showNs tk}, loop {showNs tl}, loop/map {fmt2 (tl / tk)}, equal {same32 (fk x0) (fl x0)}"

def main (args : List String) : IO Unit := do
  let reps := (args.head? >>= String.toNat?).getD 5
  for n in [16, 64, 256, 1000, 4096, 100000, 1000000] do
    let n := n + (← IO.rand 0 0)
    let x := mk64 n 3
    let y := mk64 n 5
    let a : Complex64 := ⟨0.75, -1.25⟩
    row64 "aff" reps x (aff64 a) (aff64L a)
    row64 "div" reps x div64 div64L
    row64 "abs" reps x abs64 abs64L
    row64 "zip" reps x (zip64 y) (zip64L y)
    let x32 := mk32 n 3
    let a32 : Complex32 := ⟨0.75, -1.25⟩
    row32 "aff" reps x32 (aff32 a32) (aff32L a32)
    row32 "div" reps x32 div32 div32L

end NumLean.Benchmarks.Host.ComplexMapBench

public def main (args : List String) : IO Unit := NumLean.Benchmarks.Host.ComplexMapBench.main args
