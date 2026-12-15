/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# Compiled kernels from many tasks at once

`run` (called from the `main` of `Tests.lean`) starts `N` tasks on dedicated threads, releases them together, and has
each compute with compiled kernels; every result is compared **bit for bit** with the same computation run
sequentially afterwards. The cases:

* `maps`: eight map call sites of this module (`compile_map`), never called before the tasks: their first calls, and so
  the probe of each compiled function (`Dialect.hostGuards`, the flag `hk_ieee`), race; fresh inputs per task.
* `mapsShared`: the same maps on one input shared by every task (marked multi-threaded: read, never written).
* `ring`, `ringShared`: `a • x + y`, `inner`, `x - a • y` on fresh and on shared operands.
* `gemm`, `gemmShared`: `matMul` and `matVecMul` (`128 x 128`: at the floor of the schedule `gemm fast`, so the tiles
  run on the pool of threads, `Host/Extern/Par.lean`);
* `gemmPar`, `gemmParShared`: `matMul` of `288 x 200` by `200 x 300` (well above the floor): eight tasks launch parallel
  products at once, sharing the threads of the pool (the budget), the first launches of the process among them.
* `inplace`: an accumulator of the task updated in place 50 times (`a • x + y`, a map).
* `inplaceShared`: the same from a shared start: its first update copies it (a shared tensor is not exclusive, Lean's
  rule), the others are in place, and the shared tensor is unchanged (its hash is part of the result).

Each case runs twice (the second time every kernel exists). The sizes are above the floors of the tuning tables, so
the compiled members run. A few seconds in all.
-/

namespace NumLean.Tests.Concurrent

open NumLean NumLean.Tensor

/-- Data in `[-3, 3]`, with zeros. -/
def dat (n seed : Nat) : Float^[n] :=
  Tensor.ofFn fun i => (Float.ofNat (((i.val + seed) * 7919 + 13) % 601) - 300.0) * 0.01

/-- A matrix of data. -/
def mat (m n seed : Nat) : Float^[m, n] :=
  Tensor.ofFn fun ij => (Float.ofNat (((ij.1.val * 31 + ij.2.val * 17 + seed) * 7919 + 13) % 601) - 300.0) * 0.001

/-- A hash of the bits of the entries. -/
@[noinline] def h64 {n : Nat} (x : Float^[n]) : UInt64 :=
  (List.range n).foldl (fun h i => mixHash h (x.data.getD i 0).toBits) 7

/-- A hash of the bits of the entries of a matrix. -/
@[noinline] def hm {m n : Nat} (x : Float^[m, n]) : UInt64 :=
  (List.range (m * n)).foldl (fun h i => mixHash h (x.data.getD i 0).toBits) 7

/-! Eight map call sites, compiled here and called first by the tasks. -/
def m0 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v * v * 0.5 + ROps.sin v
def m1 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.exp (v / 4.0) - v
def m2 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.sqrt (ROps.abs v) + 1.0
def m3 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.cos v * 3.0 - v * v
def m4 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.max v 0.25 + ROps.min v (-0.25)
def m5 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => ROps.log (ROps.abs v + 1.0) * v
def m6 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v / (v * v + 1.0)
def m7 {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => -(ROps.abs v) + 2.0 * v

/-- The eight maps of `x`, hashed. -/
@[noinline] def mapsAll {n : Nat} (x : Float^[n]) : UInt64 :=
  mixHash (mixHash (mixHash (h64 (m0 x)) (h64 (m1 x))) (mixHash (h64 (m2 x)) (h64 (m3 x))))
    (mixHash (mixHash (h64 (m4 x)) (h64 (m5 x))) (mixHash (h64 (m6 x)) (h64 (m7 x))))

/-- The operands shared by the tasks. -/
structure Shared where
  xs : Float^[100000]
  ys : Float^[100000]
  A : Float^[128, 128]
  B : Float^[128, 128]
  C : Float^[288, 200]
  D : Float^[200, 300]

/-- One unit of work of task `i` (its seed), hashed. -/
@[noinline] def work (test : String) (i : Nat) (S : Shared) : UInt64 :=
  match test with
  | "maps" => mapsAll (dat 50000 i)
  | "mapsShared" => mapsAll S.xs
  | "ring" =>
    let x := dat 100000 i
    let y := dat 100000 (i + 1)
    mixHash (mixHash (h64 ((2.5 : Float) • x + y)) (inner Float x y).toBits) (h64 (x - (0.75 : Float) • y))
  | "ringShared" =>
    mixHash (mixHash (h64 ((2.5 : Float) • S.xs + S.ys)) (inner Float S.xs S.ys).toBits)
      (h64 (S.xs - (0.75 : Float) • S.ys))
  | "gemm" =>
    let A := mat 128 128 i
    let B := mat 128 128 (i + 1)
    mixHash (hm (Tensor.matMul A B)) (h64 (Tensor.matVecMul A (dat 128 i)))
  | "gemmShared" => mixHash (hm (Tensor.matMul S.A S.B)) (h64 (Tensor.matVecMul S.A (dat 128 i)))
  | "gemmPar" => hm (Tensor.matMul (mat 288 200 i) (mat 200 300 (i + 1)))
  | "gemmParShared" => mixHash (hm (Tensor.matMul S.C S.D)) (h64 (Tensor.matVecMul S.A (dat 128 i)))
  | "inplace" =>
    let x := dat 100000 i
    let y := Id.run do
      let mut y := dat 100000 (i + 7)
      for k in [0:50] do
        y := (Float.ofNat (k % 5) * 0.125 : Float) • x + y
        y := m6 y
      return y
    h64 y
  | "inplaceShared" =>
    let y := Id.run do
      let mut y := S.ys
      for k in [0:50] do
        y := (Float.ofNat (k % 5) * 0.125 : Float) • S.xs + y
        y := m6 y
      return y
    mixHash (h64 y) (h64 S.ys)
  | _ => 0

/-- `n` tasks on dedicated threads, released together; the results in the order of the tasks. -/
def together (n : Nat) (act : Nat → UInt64) : IO (Array UInt64) := do
  let started ← IO.mkRef 0
  let go ← IO.mkRef false
  let mut tasks := #[]
  for i in [0:n] do
    tasks := tasks.push (← IO.asTask (prio := .dedicated) do
      started.modify (· + 1)
      while !(← go.get) do IO.sleep 0
      return act i)
  while (← started.get) < n do IO.sleep 0
  go.set true
  tasks.mapM fun t => do IO.ofExcept (← IO.wait t)

/-- The cases in `N` tasks against a sequential run, bit for bit. -/
public def run : IO Unit := do
  let N := 8
  let S ← IO.lazyPure fun _ =>
    ({ xs := dat 100000 0, ys := dat 100000 1, A := mat 128 128 0, B := mat 128 128 1, C := mat 288 200 2,
       D := mat 200 300 3 } : Shared)
  let mut bad := #[]
  -- the parallel products first: their first launches (and the start of the pool) race
  for test in ["gemmPar", "gemmParShared", "maps", "mapsShared", "ring", "ringShared", "gemm", "gemmShared", "inplace",
      "inplaceShared"] do
    for r in [0:2] do
      let got ← together N fun i => work test (i + r * N) S
      for i in [0:N] do
        let want ← IO.lazyPure fun _ => work test (i + r * N) S
        if got[i]! != want then bad := bad.push s!"{test} task {i} round {r}: {got[i]!} vs {want}"
  unless bad.isEmpty do
    throw <| IO.userError s!"concurrent compiled kernels differ from a sequential run: {bad}"
  IO.println s!"concurrent compiled kernels: {N} tasks, 10 cases, bit for bit"

end NumLean.Tests.Concurrent
