/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.Common
public import Benchmarks.Kernel.Host.StepBench.Kernels

/-!
# Time steps on small grids: what the launch of a `Tensor.ofFnK` costs a program

Not a test: `lake build hostStepBench && NUMLEAN_THREADS=1 taskset -c CPU .lake/build/bin/hostStepBench [FILTER] [REPS]`, at
`Float64`. One line per row: the case, the number of points, the nanoseconds of a step (the best of many short loops) and
a hash of the bits of the state after the same number of steps from the same data. Two builds of the library are compared by
running their binaries in turns; the hashes must agree. `FILTER`: only the rows whose `CASE N ` contains it (`burgers`, `"burgers 100 "`).

* `axpb`, `bz`: one launch at `1, 16, 100, 1000, 10^6` points;
* `burgers` (2 launches), `maxwell` (6), `vlasov` (2), `euler` (4): a time step of `StepBench/Kernels.lean`, on the small grids of
  the tests of Lanyon (`100` cells, `32 × 32`), on the smallest of its benchmarks (`10^4`, `100 × 100`, `64 × 64`) and on a large one.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.StepBench

open NumLean NumLean.Tensor NumLean.Benchmarks.Host

/-- A hash of the bits of a tensor. -/
@[noinline] def hashBits {n : Nat} (x : Float^[n]) : UInt64 :=
  n.fold (init := 1469598103934665603) fun i h s => (s ^^^ x[(⟨i, h⟩ : Fin n)].toBits) * 1099511628211

/-- The time of a step from `init`, and the hash of the state after five steps. -/
@[specialize] def row {α : Type} (filter case : String) (reps n : Nat) (init : Unit → α) (f : α → α)
    (hash : α → UInt64) : IO Unit := do
  if !filter.isEmpty && (s!"{case} {n} ".splitOn filter).length ≤ 1 then return
  let (t, _, _) ← if n ≤ 20000 then timeCall (reps * 40) (init ()) f (calib := 2e5) (budget := 5e5)
    else timeCall reps (init ()) f
  IO.println s!"{case} {n} {fmt2 t} {hash (iterate f 5 (init ()))}"

/-- Data on a grid, in `[c - s, c + s]`. -/
def data (nx ny seed : Nat) (c s : Float) : Float^[nx, ny] :=
  (mk (fun v => c + s * v / 2) (h(nx, ny).numel) seed : Float^[h(nx, ny).numel]).reindex rfl

/-- The fields of `Maxwell` as one tensor of the sum of their bits. -/
def fieldsHash {nx ny : Nat} (F : Maxwell.Fields nx ny) : UInt64 :=
  let h (x : Float^[nx, ny]) : UInt64 := hashBits (KernelLang.flatT x)
  ((((h F.ex * 31 + h F.ey) * 31 + h F.ez) * 31 + h F.bx) * 31 + h F.by') * 31 + h F.bz

/-- `bz` with the result fed back. -/
@[noinline] def bz {nx ny : Nat} (ax ay : Float) (ex ey b : Float^[nx, ny]) : Float^[nx, ny] :=
  Maxwell.bzKernel ax ay ex ey b

/-- `axpb` at `Float64`. -/
@[noinline] def axpb64 {n : Nat} (a b : Float) (x : Float^[n]) : Float^[n] := axpb a b x

/-- The rows. -/
def rows (filter : String) (reps : Nat) : IO Unit := do
  for n in [1, 16, 100, 1000, 1000000] do
    row filter "axpb" reps n (fun _ => (mk id n 1 : Float^[n])) (axpb64 0.5 0.25) hashBits
  for (nx, ny) in [(1, 1), (4, 4), (10, 10), (25, 40), (1000, 1000)] do
    let ex := data nx ny 1 0 1
    let ey := data nx ny 2 0 1
    row filter "bz" reps (nx * ny) (fun _ => data nx ny 3 0 1) (bz 0.1 0.2 ex ey) fun x => hashBits (KernelLang.flatT x)
  for n in [100, 400, 10000, 1000000] do
    row filter "burgers" reps n (fun _ => (mk id n 1 : Float^[n])) (Burgers.step 1.0 0.05) hashBits
  for n in [32, 64, 100, 400] do
    row filter "maxwell" reps (n * n)
      (fun _ => (⟨data n n 1 0 1, data n n 2 0 1, data n n 3 0 1, data n n 4 0 1, data n n 5 0 1, data n n 6 0 1⟩ : Maxwell.Fields n n))
      (Maxwell.step 0.3 0.3) fieldsHash
  for n in [32, 64, 256] do
    let v : Float^[n] := mk id n 1
    let a : Float^[n] := mk id n 2
    row filter "vlasov" reps (n * n) (fun _ => data n n 3 1 0.5) (Vlasov.step 1.0 1.0 0.05 v a)
      fun x => hashBits (KernelLang.flatT x)
  for n in [100, 400, 10000, 100000] do
    if hn : 0 < n then
      -- density near 1, momentum near 0, energy near 2.5
      let u : Float^[n, 3] := Tensor.ofFn fun ik => (if ik.2.val = 0 then 1.0 else if ik.2.val = 1 then 0.0 else 2.5) +
        0.01 * Float.ofNat ((ik.1.val * 7 + ik.2.val) % 11)
      row filter "euler" reps n (fun _ => (u, (0 : Float))) (Euler.step hn 1.0 0.05)
        fun s => hashBits (KernelLang.flatT s.1) + s.2.toBits

end NumLean.Benchmarks.Host.StepBench

open NumLean.Benchmarks.Host.StepBench in
/-- The rows, filtered (see the module documentation). -/
def main (args : List String) : IO Unit := do
  match args with
  | [] => rows "" 3
  | [f] => match f.toNat? with
    | some r => rows "" r
    | none => rows f 3
  | f :: r :: _ => rows (if f == "all" then "" else f) (r.toNat?.getD 3)
