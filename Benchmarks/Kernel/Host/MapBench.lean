/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# Timings of element-wise maps and their reductions: the launch against the Lean loop

Not a test: `lake build hostMapBench && taskset -c CPU .lake/build/bin/hostMapBench [REPS]`. One thread. For maps
written as a user writes them (`x.map fun v => …`, `x.zipWith …`) at `Float32` and `Float64`:

* **map**: `Tensor.map`, the Lean loop below `KernelOps.loopBelow` entries and the launch from there on;
* **loop**: the Lean loop at every size (`mapLoop`, `zipLoop`);
* **launch** (`aff`, at `Float64`): the launch at every size (`launch64`), from which the floor `loopBelow` is read.

The results are compared bit for bit (`NaN`s aside).

**The reductions** (`mapSum`, `mapMax`, `maxEntry`, `minEntry`) likewise: the Lean loop of the fold (`Tensor.foldLoop`,
`foldTailLoop`) against the function, whose launch is one work item that runs the fold in the same order.

**Generic code** (`hostMapBench REPS generic`, only these rows): a map and a sum in a definition that is generic in the scalar and
not specialised, against the same at `Float64`, and the launch of the generic one at every size.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.MapBench

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.Benchmarks.Host

/-! ### `Float64` -/

@[noinline] def aff64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v * 2.5 + 1.0
@[noinline] def aff64L {n : Nat} (x : Float^[n]) : Float^[n] := mapLoop (fun v => v * 2.5 + 1.0) x
@[noinline] def exp64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.exp v
@[noinline] def exp64L {n : Nat} (x : Float^[n]) : Float^[n] := mapLoop (fun v => ROps.exp v) x
@[noinline] def poly64 {n : Nat} (x : Float^[n]) : Float^[n] :=
  x.map fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)
@[noinline] def poly64L {n : Nat} (x : Float^[n]) : Float^[n] :=
  mapLoop (fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)) x
@[noinline] def zip64 {n : Nat} (y : @& Float^[n]) (x : Float^[n]) : Float^[n] := x.zipWith (fun u v => u * v + u) y
@[noinline] def zip64L {n : Nat} (y : @& Float^[n]) (x : Float^[n]) : Float^[n] :=
  zipLoop (fun u v => u * v + u) x y

/-! ### `Float32` -/

@[noinline] def aff32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => v * 2.5 + 1.0
@[noinline] def aff32L {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  mapLoop (fun v => v * 2.5 + 1.0) x
@[noinline] def exp32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => ROps.exp v
@[noinline] def exp32L {n : Nat} (x : Float32^[n]) : Float32^[n] := mapLoop (fun v => ROps.exp v) x
@[noinline] def poly32 {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  x.map fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)
@[noinline] def poly32L {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  mapLoop (fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)) x
@[noinline] def zip32 {n : Nat} (y : @& Float32^[n]) (x : Float32^[n]) : Float32^[n] :=
  x.zipWith (fun u v => u * v + u) y
@[noinline] def zip32L {n : Nat} (y : @& Float32^[n]) (x : Float32^[n]) : Float32^[n] :=
  zipLoop (fun u v => u * v + u) x y

/-! ### The launch alone -/

/-- The launch of a map, at every size. -/
@[inline, jit_unfold] def mapLaunch {R Rs : Type} [RealModelOps R Rs] {n : Nat} (f : R → R) (x : R^[n])
    (c : ∀ x : R^[n], MapKernel R (fun i : Fin n => f x[i]) x := by compile_map) : R^[n] := (c x).run

@[noinline] def launch64 {n : Nat} (x : Float^[n]) : Float^[n] := mapLaunch (fun v => v * 2.5 + 1.0) x

/-! ### The reductions -/

/-- The launch of a sum, at every size. -/
@[inline, jit_unfold] def sumLaunch {R Rs : Type} [RealModelOps R Rs] {n : Nat} (f : R → R) (x : R^[n])
    (c : ∀ x : R^[n], ReduceKernel R (Fin.foldl n (fun s i => s + f x[i]) 0) := by compile_map) : R := (c x).run

/-- The launch of a maximum, at every size. -/
@[inline, jit_unfold] def maxLaunch {n : Nat} (f : Float → Float) (x : Float^[n + 1])
    (c : ∀ x : Float^[n + 1], ReduceKernel Float
      (Fin.foldl n (fun m i => ROps.max m (f x[i.succ])) (f x[(0 : Fin (n + 1))])) := by compile_map) : Float := (c x).run

@[noinline] def sumSqLaunch {n : Nat} (x : @& Float^[n]) : Float := sumLaunch (fun v => v * v) x
@[noinline] def sumExpLaunch {n : Nat} (m : Float) (x : @& Float^[n]) : Float := sumLaunch (fun v => ROps.exp (v - m)) x
@[noinline] def maxLaunch64 {n : Nat} (x : @& Float^[n + 1]) : Float := maxLaunch (fun v => v * v) x

@[noinline] def sumExp64 {n : Nat} (m : Float) (x : @& Float^[n]) : Float := x.mapSum fun v => ROps.exp (v - m)
@[noinline] def sumExp64L {n : Nat} (m : Float) (x : @& Float^[n]) : Float := foldLoop (fun s v => s + ROps.exp (v - m)) 0 x
@[noinline] def sumSq64 {n : Nat} (x : @& Float^[n]) : Float := x.mapSum fun v => v * v
@[noinline] def sumSq64L {n : Nat} (x : @& Float^[n]) : Float := foldLoop (fun s v => s + v * v) 0 x
@[noinline] def max64 {n : Nat} (x : @& Float^[n + 1]) : Float := x.mapMax fun v => v * v
@[noinline] def max64L {n : Nat} (x : @& Float^[n + 1]) : Float :=
  foldTailLoop (fun m v => ROps.max m (v * v)) (x[(0 : Fin (n + 1))] * x[(0 : Fin (n + 1))]) x

/-- `maxEntry`. -/
@[noinline] def maxE64 {n : Nat} (x : @& Float^[n + 1]) : Float := x.maxEntry
/-- `maxEntry` by the Lean loop. -/
@[noinline] def maxE64L {n : Nat} (x : @& Float^[n + 1]) : Float := foldTailLoop (fun m v => ROps.max m v) x[(0 : Fin (n + 1))] x
/-- `minEntry`. -/
@[noinline] def minE64 {n : Nat} (x : @& Float^[n + 1]) : Float := x.minEntry
/-- `minEntry` by the Lean loop. -/
@[noinline] def minE64L {n : Nat} (x : @& Float^[n + 1]) : Float :=
  -(foldTailLoop (fun m v => ROps.max m (-v)) (-x[(0 : Fin (n + 1))]) x)
/-- `maxEntry` at `Float32`. -/
@[noinline] def maxE32 {n : Nat} (x : @& Float32^[n + 1]) : Float32 := x.maxEntry
/-- `maxEntry` at `Float32` by the Lean loop. -/
@[noinline] def maxE32L {n : Nat} (x : @& Float32^[n + 1]) : Float32 :=
  foldTailLoop (fun m v => ROps.max m v) x[(0 : Fin (n + 1))] x

/-! ### Generic code that is not specialised -/

section

variable {R Rs : Type} [RealModelOps R Rs]

set_option linter.numlean.jitSites false

@[noinline, nospecialize] def mapGen {n : Nat} (x : R^[n]) : R^[n] := x.map fun v => v * v
@[noinline, nospecialize] def sumGen {n : Nat} (x : @& R^[n]) : R := x.mapSum fun v => v * v
/-- The launch of `mapGen`, at every size. -/
@[noinline, nospecialize] def mapGenLaunch {n : Nat} (x : R^[n]) : R^[n] := mapLaunch (fun v => v * v) x
/-- The launch of `sumGen`, at every size. -/
@[noinline, nospecialize] def sumGenLaunch {n : Nat} (x : @& R^[n]) : R := sumLaunch (fun v => v * v) x

end

@[noinline] def sq64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v * v

/-- The rows of the generic code at one size. -/
def rowGen (reps n : Nat) : IO Unit := do
  let x : Float^[n] := Tensor.ofFn fun i => 1.0 - Float.ofNat (i.val % 7) * 1e-9
  let it := itersFor n 20000 400000
  let sink (y : Float^[n]) : Float := if h : 0 < n then y[(⟨n - 1, by omega⟩ : Fin n)] else 0
  let (mg, s1) ← timeLoop reps it x mapGen sink
  let (ml, s2) ← timeLoop reps it x mapGenLaunch sink
  let (ms, s3) ← timeLoop reps it x sq64 sink
  let (sg, s4) ← timeLoop reps it 0.0 (fun a => a + sumGen x) id
  let (sl, s5) ← timeLoop reps it 0.0 (fun a => a + sumGenLaunch x) id
  let (ss, s6) ← timeLoop reps it 0.0 (fun a => a + sumSq64 x) id
  IO.println s!"generic f64 {n}: map {showNs mg}, its launch {showNs ml}, at Float {showNs ms}; sum {showNs sg}, its launch {showNs sl}, at Float {showNs ss}   ({s1} {s2} {s3} {s4} {s5} {s6})"

/-- One row of a reduction: the Lean loop and the function. -/
def rowRed (op : String) (reps n : Nat) (fl fk : Unit → Float) : IO Unit := do
  let it := itersFor n
  let (tl, s1) ← timeLoop reps it 0.0 (fun a => a + fl ()) id
  let (tk, s2) ← timeLoop reps it 0.0 (fun a => a + fk ()) id
  IO.println s!"{op} f64 {n}: loop {showNs tl}, map {showNs tk}, loop/map {fmt2 (tl / tk)}, equal {(fl ()).toBits == (fk ()).toBits}   ({s1} {s2})"

section

variable {R Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- One row of timings. -/
@[specialize] def row {n : Nat} (op name : String) (reps : Nat) (bits : R → UInt64) (isNaN : R → Bool)
    (toFloat : R → Float) (x0 : R^[n]) (fk fl : R^[n] → R^[n]) : IO Unit := do
  let it := itersFor n
  let sink (y : R^[n]) : Float := if h : 0 < n then toFloat y[(⟨n - 1, by omega⟩ : Fin n)] else 0
  let (tk, s1) ← timeLoop reps it x0 fk sink
  let (tl, s2) ← timeLoop reps it x0 fl sink
  let a := fk x0
  let b := fl x0
  let same := (List.finRange n).all fun i => bits a[i] == bits b[i] || (isNaN a[i] && isNaN b[i])
  IO.println s!"{op} {name} {n}: map {showNs tk}, loop {showNs tl}, loop/map {fmt2 (tl / tk)}, equal {same}   ({s1} {s2})"

end

def main (args : List String) : IO Unit := do
  let reps := (args.head? >>= String.toNat?).getD 5
  for n in [1, 2, 3, 4, 8, 16, 64, 200, 399, 400, 500, 999, 1000, 4000] do
    rowGen reps (n + (← IO.rand 0 0))
  if args.contains "generic" then return
  for n in [1, 16, 64, 128, 256, 400, 500, 1000, 2000, 4000, 10000, 100000, 1000000] do
    let n := n + (← IO.rand 0 0)
    let x : Float^[n + 1] := mk id (n + 1) 3
    let y : Float^[n] := mk id n 3
    rowRed "sumExp" reps n (fun _ => sumExp64L 0.25 y) (fun _ => sumExp64 0.25 y)
    rowRed "sumSq" reps n (fun _ => sumSq64L y) (fun _ => sumSq64 y)
    rowRed "sumExp (the launch)" reps n (fun _ => sumExp64L 0.25 y) (fun _ => sumExpLaunch 0.25 y)
    rowRed "sumSq (the launch)" reps n (fun _ => sumSq64L y) (fun _ => sumSqLaunch y)
    rowRed "max (the launch)" reps n (fun _ => max64L x) (fun _ => maxLaunch64 x)
    rowRed "max" reps n (fun _ => max64L x) (fun _ => max64 x)
    rowRed "maxEntry" reps n (fun _ => maxE64L x) (fun _ => maxE64 x)
    rowRed "minEntry" reps n (fun _ => minE64L x) (fun _ => minE64 x)
    let x32 : Float32^[n + 1] := mk Float.toFloat32 (n + 1) 3
    rowRed "maxEntry f32" reps n (fun _ => (maxE32L x32).toFloat) (fun _ => (maxE32 x32).toFloat)
  for n in [1, 16, 64, 128, 256, 500, 1000, 4096, 1000000] do
    let n := n + (← IO.rand 0 0)
    let x64 : Float^[n] := mk id n 3
    let y64 : Float^[n] := mk id n 5
    let x32 : Float32^[n] := mk Float.toFloat32 n 3
    let y32 : Float32^[n] := mk Float.toFloat32 n 5
    row "aff" "f64" reps Float.toBits Float.isNaN id x64 aff64 aff64L
    row "aff (the launch)" "f64" reps Float.toBits Float.isNaN id x64 launch64 aff64L
    row "exp" "f64" reps Float.toBits Float.isNaN id x64 exp64 exp64L
    row "poly" "f64" reps Float.toBits Float.isNaN id x64 poly64 poly64L
    row "zip" "f64" reps Float.toBits Float.isNaN id x64 (zip64 y64) (zip64L y64)
    row "aff" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 aff32 aff32L
    row "exp" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 exp32 exp32L
    row "poly" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 poly32 poly32L
    row "zip" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 (zip32 y32) (zip32L y32)

end NumLean.Benchmarks.Host.MapBench

public def main (args : List String) : IO Unit := NumLean.Benchmarks.Host.MapBench.main args
