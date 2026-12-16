/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import NumLean.Kernel.Host.Complex.RealAction

/-!
# The real action on `Complex64` tensors: timings

Not a test: `lake build hostRealActionBench && taskset -c CPU .lake/build/bin/hostRealActionBench [REPS [N...]]` times,
on `n` complex elements, the best of `REPS` (default 40) runs of each of

* `Complex64.realScal`, `realAxpy`, `realInner`: the operations as the instances run them (`realScal`, `realAxpy`:
  the dispatch `realScalCode`, `realAxpyCode`, attached by `@[csimp]`, `Kernel/Host/CsimpSwaps.lean`;
  `realInner`: NumLean's loop);
* `Complex64.realScalK`, `realAxpyK`: the kernels on the flat storage (`Kernel/Complex/Lib/RealAction.lean`);
* `Tensor.Internal.realScal`, `realAxpy`, `realInner`: NumLean's loops;
* `Complex64.realScalCode`, `realAxpyCode`: the loop below the threshold, the kernel from it on.

Each line prints the time per call in nanoseconds and the ratio to the first column (the operation). The columns
are measured one after the other in every round, and the best of the rounds is printed. The C that the operations
ran before (the former `c/complex64_tensor_ops.c`) is compared in `docs/performance/host.md`.
-/

@[expose] public section

namespace NumLean.Tests.Interface.Complex64RealActionBench

open NumLean NumLean.Tensor

/-- `f` applied `k` times to `x`. -/
@[specialize] def iterate {α : Type} (f : α → α) : Nat → α → α
  | 0, x => x
  | k + 1, x => iterate f k (f x)

/-- The time per run of `iters` runs of `f` from `init`, in nanoseconds, and the sink of the result. -/
@[specialize] def timeOnce {α : Type} (iters : Nat) (init : α) (f : α → α) (sink : α → Float) : IO (Float × Float) := do
  let t0 ← IO.monoNanosNow
  let x := iterate f iters init
  let sx := sink x
  let t1 ← IO.monoNanosNow
  pure ((t1 - t0).toFloat / iters.toFloat, sx)

/-- The best of `reps` rounds of the measurements `ms`, run one after the other inside every round (the clock of
the core moves between rounds, so the columns are compared on the same rounds). -/
def bestOf (reps : Nat) (ms : Array (IO (Float × Float))) : IO (Array (Float × Float)) := do
  let mut best : Array (Float × Float) := ms.map fun _ => (1e30, 0)
  for _ in [0:reps] do
    for k in [0:ms.size] do
      let (t, s) ← ms[k]!
      if t < best[k]!.1 then best := best.set! k (t, s)
  pure best

/-- `x` with two decimals. -/
def fmt (x : Float) : String :=
  let t := (x * 100).round.toUInt64.toNat
  let d := t % 100
  s!"{t / 100}.{if d < 10 then "0" else ""}{d}"

@[noinline] def scalOp {n : Nat} (a : Float64) (y : Complex64^[n]) : Complex64^[n] := Complex64.realScal a y
@[noinline] def scalK {n : Nat} (a : Float64) (y : Complex64^[n]) : Complex64^[n] := Complex64.realScalK a y
@[noinline] def scalCode {n : Nat} (a : Float64) (y : Complex64^[n]) : Complex64^[n] := Complex64.realScalCode a y
@[noinline] def axpyCode {n : Nat} (a : Float64) (x : @& Complex64^[n]) (y : Complex64^[n]) : Complex64^[n] :=
  Complex64.realAxpyCode a x y
@[noinline] def scalLoop {n : Nat} (a : Float64) (y : Complex64^[n]) : Complex64^[n] :=
  Tensor.Internal.realScal a y
@[noinline] def axpyOp {n : Nat} (a : Float64) (x : @& Complex64^[n]) (y : Complex64^[n]) : Complex64^[n] :=
  Complex64.realAxpy a x y
@[noinline] def axpyK {n : Nat} (a : Float64) (x : @& Complex64^[n]) (y : Complex64^[n]) : Complex64^[n] :=
  Complex64.realAxpyK a x y
@[noinline] def axpyLoop {n : Nat} (a : Float64) (x : @& Complex64^[n]) (y : Complex64^[n]) : Complex64^[n] :=
  Tensor.Internal.realAxpy a x y
@[noinline] def dotOp {n : Nat} (x y : @& Complex64^[n]) : Float64 := Complex64.realInner x y
@[noinline] def dotLoop {n : Nat} (x y : @& Complex64^[n]) : Float64 := Tensor.Internal.realInner x y

/-- The three timings of one operation at one size. -/
def report (name : String) (n : Nat) (t : Array (Float × Float)) : IO Unit := do
  let base := t[0]!.1
  let cols := t.toList.map fun r => s!"{fmt r.1} ({fmt (r.1 / base)})"
  IO.println s!"{name} n = {n}: {" / ".intercalate cols}"

end NumLean.Tests.Interface.Complex64RealActionBench

open NumLean.Tests.Interface.Complex64RealActionBench NumLean NumLean.Tensor in
/-- The timing program: `REPS`, then the sizes. Columns: the operation, the kernel, NumLean's loop, the
code with the dispatch (`dot`: the operation, NumLean's loop). -/
def main (args : List String) : IO Unit := do
  let reps := (args.head?.bind String.toNat?).getD 40
  let sizes := (args.drop 1).filterMap String.toNat?
  let sizes := if sizes.isEmpty then [4, 16, 32, 64, 1024, 65536, 1000000] else sizes
  let z := (← IO.rand 0 0).toFloat
  for n0 in sizes do
    let n := n0 + (← IO.rand 0 0)
    let iters := max 4 (1000000 / (n + 8))
    let mk (s : Nat) : Complex64^[n] := Tensor.ofFn fun i =>
      ⟨(Float.ofNat ((i.val * 7 + s) % 13)) * 0.01 + z, (Float.ofNat ((i.val * 5 + s) % 11)) * 0.01⟩
    let sink (y : Complex64^[n]) : Float := if h : 0 < n then y[(⟨0, h⟩ : Fin n)].re else 0
    let x := mk 3
    let a : Float64 := 1.0000001 + z
    report "scal" n (← bestOf reps #[timeOnce iters (mk 1) (fun y => scalOp a y) sink,
      timeOnce iters (mk 1) (fun y => scalK a y) sink, timeOnce iters (mk 1) (fun y => scalLoop a y) sink,
      timeOnce iters (mk 1) (fun y => scalCode a y) sink])
    let b : Float64 := 1e-7 + z
    report "axpy" n (← bestOf reps #[timeOnce iters (mk 1) (fun y => axpyOp b x y) sink,
      timeOnce iters (mk 1) (fun y => axpyK b x y) sink, timeOnce iters (mk 1) (fun y => axpyLoop b x y) sink,
      timeOnce iters (mk 1) (fun y => axpyCode b x y) sink])
    report "dot " n (← bestOf reps #[timeOnce iters (0 : Float) (fun acc => acc + dotOp x x) id,
      timeOnce iters (0 : Float) (fun acc => acc + dotLoop x x) id])
