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
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.MapBench

open NumLean NumLean.Tensor NumLean.Benchmarks.Host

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
