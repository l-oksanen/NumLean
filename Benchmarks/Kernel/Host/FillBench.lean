/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# Timings of constant fills and of fresh outputs

Not a test: `lake build hostFillBench && taskset -c CPU .lake/build/bin/hostFillBench [REPS]`. One thread. At
`Float64`, for `m` entries:

* `replicate 0`, `replicate 1.5`: `Tensor.replicate` (`Buffer.replicate`: one `memset` for a value encoded as
  zero bytes, block copies otherwise);
* `loop`: the fill one entry at a time (`Buffer.replicateInPlace` of an uninitialised buffer: what `replicate` was).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.FillBench

open NumLean NumLean.Tensor NumLean.Benchmarks.Host

@[noinline] def fillZero (m : Nat) (_ : Float) : Float :=
  let t : Float^[m] := Tensor.replicate 0
  if h : 0 < m then t[(⟨m - 1, by omega⟩ : Fin m)] else 0

@[noinline] def fillConst (m : Nat) (x : Float) : Float :=
  let t : Float^[m] := Tensor.replicate (x + 1.5)
  if h : 0 < m then t[(⟨m - 1, by omega⟩ : Fin m)] else 0

@[noinline] def fillLoop (m : Nat) (x : Float) : Float :=
  let b : Buffer Float := Buffer.replicateInPlace (Buffer.uninit m) (x * 0)
  b.getD (m - 1) 0

def run (reps : Nat) : IO Unit := do
  for m in [64, 256, 1024, 4096, 65536, 1000000] do
    let (tz, _, _) ← timeCall reps 0.0 (fillZero m)
    let (tc, _, _) ← timeCall reps 0.0 (fillConst m)
    let (tl, _, _) ← timeCall reps 0.0 (fillLoop m)
    IO.println s!"m = {m}: replicate 0 {showNs tz}, replicate 1.5 {showNs tc}, loop {showNs tl}"

end NumLean.Benchmarks.Host.FillBench

open NumLean.Benchmarks.Host.FillBench in
public def main (args : List String) : IO Unit := do
  let reps := (args.head? >>= String.toNat?).getD 7
  run reps
