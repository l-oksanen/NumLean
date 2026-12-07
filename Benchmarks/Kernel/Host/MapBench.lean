/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# Timings of element-wise maps: `Tensor.map` with compiled code against NumLean's loop

Not a test: `lake build hostMapBench && taskset -c CPU .lake/build/bin/hostMapBench [REPS]`. One thread. For maps
written as a user writes them (`x.map fun v => …`, `x.zipWith …`) at `Float32` and `Float64`:

* **map**: `Tensor.map` with the code that `map_code` compiled at the call site: the compiled member of the kernel
  from the floor of the tuning key `map` (`zip`) on, NumLean's loop below it. To time the compiled kernel at every
  size, run with a tuning file whose floors are `0` (`NUMLEAN_TUNING_HOST=FILE` with the lines `f64 map fast 0:1`,
  `f32 map fast 0:1`, `f64 zip fast 0:1`, `f32 zip fast 0:1`);
* **loop**: the same lambda with no code (`MapCode₁.none`): the instance `TensorKernelOps (Buffer K) K`
  (`Buffer.mapInPlace` of the Lean function).

The results are compared bit for bit (`NaN`s aside).

**The reductions** (`mapSum`, `mapMax`): `Tensor.mapSum f` (NumLean's loop, the left fold of the law) against the
same left fold compiled as **one work item** (`Tensor.ofFnK` over `Fin 1` of `Fin.foldl n (fun s i => s + f x[i])
0`, the start written as a function of the index so that `compile_ofFn` sees a work item: `compile_ofFn`, the kernel's loop in the order of the fold, so the same bits), and `mapMax` likewise.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.MapBench

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.Benchmarks.Host

/-! ### `Float64` -/

@[noinline] def aff64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v * 2.5 + 1.0
@[noinline] def aff64L {n : Nat} (x : Float^[n]) : Float^[n] := x.map (fun v => v * 2.5 + 1.0) (c := MapCode₁.none _)
@[noinline] def exp64 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.exp v
@[noinline] def exp64L {n : Nat} (x : Float^[n]) : Float^[n] := x.map (fun v => ROps.exp v) (c := MapCode₁.none _)
@[noinline] def poly64 {n : Nat} (x : Float^[n]) : Float^[n] :=
  x.map fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)
@[noinline] def poly64L {n : Nat} (x : Float^[n]) : Float^[n] :=
  x.map (fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)) (c := MapCode₁.none _)
@[noinline] def zip64 {n : Nat} (y : @& Float^[n]) (x : Float^[n]) : Float^[n] := x.zipWith (fun u v => u * v + u) y
@[noinline] def zip64L {n : Nat} (y : @& Float^[n]) (x : Float^[n]) : Float^[n] :=
  x.zipWith (fun u v => u * v + u) y (c := MapCode₂.none _)

/-! ### `Float32` -/

@[noinline] def aff32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => v * 2.5 + 1.0
@[noinline] def aff32L {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  x.map (fun v => v * 2.5 + 1.0) (c := MapCode₁.none _)
@[noinline] def exp32 {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map fun v => ROps.exp v
@[noinline] def exp32L {n : Nat} (x : Float32^[n]) : Float32^[n] := x.map (fun v => ROps.exp v) (c := MapCode₁.none _)
@[noinline] def poly32 {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  x.map fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)
@[noinline] def poly32L {n : Nat} (x : Float32^[n]) : Float32^[n] :=
  x.map (fun v => ((v * 0.5 - 1.0) * v + 2.0) * v / (v * v + 1.0)) (c := MapCode₁.none _)
@[noinline] def zip32 {n : Nat} (y : @& Float32^[n]) (x : Float32^[n]) : Float32^[n] :=
  x.zipWith (fun u v => u * v + u) y
@[noinline] def zip32L {n : Nat} (y : @& Float32^[n]) (x : Float32^[n]) : Float32^[n] :=
  x.zipWith (fun u v => u * v + u) y (c := MapCode₂.none _)

/-! ### The reductions as one compiled work item -/

@[noinline] def sumExp64 {n : Nat} (m : Float) (x : @& Float^[n]) : Float := x.mapSum fun v => ROps.exp (v - m)
@[noinline] def sumExp64K {n : Nat} (m : Float) (x : @& Float^[n]) : Float :=
  let t : Float^[1] := Tensor.ofFnK fun j => Fin.foldl n (fun s i => s + ROps.exp (x[i] - m)) (if j.val = 0 then 0 else 1)
  t[(0 : Fin 1)]
@[noinline] def sumSq64 {n : Nat} (x : @& Float^[n]) : Float := x.mapSum fun v => v * v
@[noinline] def sumSq64K {n : Nat} (x : @& Float^[n]) : Float :=
  let t : Float^[1] := Tensor.ofFnK fun j => Fin.foldl n (fun s i => s + x[i] * x[i]) (if j.val = 0 then 0 else 1)
  t[(0 : Fin 1)]
@[noinline] def max64 {n : Nat} (x : @& Float^[n + 1]) : Float := x.mapMax fun v => v * v
@[noinline] def max64K {n : Nat} (x : @& Float^[n + 1]) : Float :=
  let t : Float^[1] := Tensor.ofFnK fun j =>
    Fin.foldl n (fun s i => ROps.max s (x[i.succ] * x[i.succ]))
      (if j.val = 0 then x[(0 : Fin (n + 1))] * x[(0 : Fin (n + 1))] else 1)
  t[(0 : Fin 1)]

/-- `maxEntry` with the instance of the host (the compiled fold of the library, `Kernel/Host/Ops/MapMax.lean`). -/
@[noinline] def maxE64 {n : Nat} (x : @& Float^[n + 1]) : Float := x.maxEntry
/-- `maxEntry` with NumLean's loop (the `Buffer` instance). -/
@[noinline] def maxE64L {n : Nat} (x : @& Float^[n + 1]) : Float :=
  @Tensor.maxEntry Float (Buffer Float) _ _ _ instTensorKernelOpsBuffer n x
/-- `minEntry` with the instance of the host. -/
@[noinline] def minE64 {n : Nat} (x : @& Float^[n + 1]) : Float := x.minEntry
/-- `minEntry` with NumLean's loop. -/
@[noinline] def minE64L {n : Nat} (x : @& Float^[n + 1]) : Float :=
  @Tensor.minEntry Float (Buffer Float) _ _ _ instTensorKernelOpsBuffer n x
/-- `maxEntry` at `Float32` with the instance of the host. -/
@[noinline] def maxE32 {n : Nat} (x : @& Float32^[n + 1]) : Float32 := x.maxEntry
/-- `maxEntry` at `Float32` with NumLean's loop. -/
@[noinline] def maxE32L {n : Nat} (x : @& Float32^[n + 1]) : Float32 :=
  @Tensor.maxEntry Float32 (Buffer Float32) _ _ _ instTensorKernelOpsBuffer n x

/-- One row of a reduction: NumLean's loop and the one compiled work item. -/
def rowRed (op : String) (reps n : Nat) (fl fk : Unit → Float) : IO Unit := do
  let it := itersFor n
  let (tl, s1) ← timeLoop reps it 0.0 (fun a => a + fl ()) id
  let (tk, s2) ← timeLoop reps it 0.0 (fun a => a + fk ()) id
  IO.println s!"{op} f64 {n}: loop {showNs tl}, one work item {showNs tk}, loop/kernel {fmt2 (tl / tk)}, equal {(fl ()).toBits == (fk ()).toBits}   ({s1} {s2})"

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
  for n in [16, 64, 256, 1000, 100000, 1000000] do
    let n := n + (← IO.rand 0 0)
    let x : Float^[n + 1] := mk id (n + 1) 3
    let y : Float^[n] := mk id n 3
    rowRed "sumExp" reps n (fun _ => sumExp64 0.25 y) (fun _ => sumExp64K 0.25 y)
    rowRed "sumSq" reps n (fun _ => sumSq64 y) (fun _ => sumSq64K y)
    rowRed "max" reps n (fun _ => max64 x) (fun _ => max64K x)
    rowRed "maxEntry (loop, instance)" reps n (fun _ => maxE64L x) (fun _ => maxE64 x)
    rowRed "minEntry (loop, instance)" reps n (fun _ => minE64L x) (fun _ => minE64 x)
    let x32 : Float32^[n + 1] := mk Float.toFloat32 (n + 1) 3
    rowRed "maxEntry f32 (loop, instance)" reps n (fun _ => (maxE32L x32).toFloat) (fun _ => (maxE32 x32).toFloat)
  for n in [256, 1000, 2000, 4096, 10000, 100000, 1000000, 10000000] do
    let n := n + (← IO.rand 0 0)
    let x64 : Float^[n] := mk id n 3
    let y64 : Float^[n] := mk id n 5
    let x32 : Float32^[n] := mk Float.toFloat32 n 3
    let y32 : Float32^[n] := mk Float.toFloat32 n 5
    row "aff" "f64" reps Float.toBits Float.isNaN id x64 aff64 aff64L
    row "exp" "f64" reps Float.toBits Float.isNaN id x64 exp64 exp64L
    row "poly" "f64" reps Float.toBits Float.isNaN id x64 poly64 poly64L
    row "zip" "f64" reps Float.toBits Float.isNaN id x64 (zip64 y64) (zip64L y64)
    row "aff" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 aff32 aff32L
    row "exp" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 exp32 exp32L
    row "poly" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 poly32 poly32L
    row "zip" "f32" reps (fun x => x.toBits.toUInt64) Float32.isNaN Float32.toFloat x32 (zip32 y32) (zip32L y32)

end NumLean.Benchmarks.Host.MapBench

public def main (args : List String) : IO Unit := NumLean.Benchmarks.Host.MapBench.main args
