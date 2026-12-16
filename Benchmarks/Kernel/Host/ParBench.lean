/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# The parallel matrix product: speed against the threads of the process

Not a test: `NUMLEAN_THREADS=K .lake/build/bin/hostParBench [REPS] [key=value ...]` measures the matrix product by tiles
(`Host.gemmNew`) with `B` read in place (`c`), with `B` packed into panels first (`p`), and by the tuning of the build (`auto`: what
`Tensor.matMul` runs), at `Float32` and `Float64`, square sizes. A launch takes its team from its work and from the threads of
the process (`Host.Jit.launchTeam`), so the speed against the team is one run per value of `NUMLEAN_THREADS`; the first line of the
output names it. One line per measurement: `gemm <prec> <variant> n=<n> <GFLOP/s> GFLOP/s (<µs> us)`, the best of
`REPS` loops (default 5).

`op=gemv`: the fresh matrix-vector product of a row-major `n x n` matrix (`Ops.gemvNewByChunks`), in GB/s of the matrix read.

`nest=1`: the throughput of `k` tasks (`k = 1, 8, 32`) each running `512 x 512 x 512` products at `Float32`, in multiply-adds
per second.

Filters and settings: `prec=f32,f64`, `variant=c,p,auto`, `n=64,128,…` (any sizes; default `64` to `2000`), `mb=8,32,…` (the rows
of tiles per block of `p`; default that of the tuning).
-/

namespace NumLean.Benchmarks.Host.ParBench

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host NumLean.Benchmarks.Host

/-- One product at `Float64`: `variant` `c`, `p` or `auto`; `s` the state (it keeps every call a call: the scale `alpha`
depends on it). -/
@[noinline] def run64 (variant : String) (n : Nat) (A B : Float64^[(h(n).prod h(n)).numel]) (s : Float)
    (mb : Option Nat := none) : Float :=
  let alpha : Float64 := if s > 1e300 then 2.0 else 1.25
  let t := Host.gemmTune64
  let t := { t with rowBlock := mb.getD t.rowBlock, rowBlockPar := mb.getD t.rowBlockPar }
  let t := match variant with
    | "c" => { t with packFrom := Tuning.never, packParPct := none }
    | "p" => { t with packFrom := 0, packParPct := some 0 }
    | _ => t
  let l := (Layout.rowMajor (h(n).prod h(n))).unitBatch
  first id (Host.gemmNew t alpha A l B l)

/-- One product at `Float32`: `variant` `c`, `p` or `auto`; `s` the state (it keeps every call a call: the scale `alpha`
depends on it). -/
@[noinline] def run32 (variant : String) (n : Nat) (A B : Float32^[(h(n).prod h(n)).numel]) (s : Float)
    (mb : Option Nat := none) : Float :=
  let alpha : Float32 := if s > 1e300 then 2.0 else 1.25
  let t := Host.gemmTune32
  let t := { t with rowBlock := mb.getD t.rowBlock, rowBlockPar := mb.getD t.rowBlockPar }
  let t := match variant with
    | "c" => { t with packFrom := Tuning.never, packParPct := none }
    | "p" => { t with packFrom := 0, packParPct := some 0 }
    | _ => t
  let l := (Layout.rowMajor (h(n).prod h(n))).unitBatch
  first Float32.toFloat (Host.gemmNew t alpha A l B l)

/-- One fresh matrix-vector product `alpha A x` of a row-major `n x n` matrix at `Float64`. -/
@[noinline] def gemv64 (n : Nat) (A : Float64^[(h(n, n)).numel]) (x : Float64^[n]) (s : Float) : Float :=
  let alpha : Float64 := if s > 1e300 then 2.0 else 1.25
  let amap : Layout h(n, n) h(h(n, n).numel) := Layout.rowMajor _
  let xmap : Layout h(n) h(n) := FinHTupleMap.contiguous1D 0 (by omega)
  first id (KernelLang.Ops.gemvNewByChunks alpha A amap x xmap)

/-- One fresh matrix-vector product `alpha A x` of a row-major `n x n` matrix at `Float32`. -/
@[noinline] def gemv32 (n : Nat) (A : Float32^[(h(n, n)).numel]) (x : Float32^[n]) (s : Float) : Float :=
  let alpha : Float32 := if s > 1e300 then 2.0 else 1.25
  let amap : Layout h(n, n) h(h(n, n).numel) := Layout.rowMajor _
  let xmap : Layout h(n) h(n) := FinHTupleMap.contiguous1D 0 (by omega)
  first Float32.toFloat (KernelLang.Ops.gemvNewByChunks alpha A amap x xmap)

/-- The value of a filter `key=a,b,…`, or `none`. -/
def filter (args : List String) (key : String) : Option (List String) :=
  args.findSome? fun a => if a.startsWith (key ++ "=") then some ((a.drop (key.length + 1)).toString.splitOn ",")
    else none

/-- Whether `v` passes the filter `key`. -/
def pass (args : List String) (key v : String) : Bool := (filter args key).all (·.contains v)

/-- `k` tasks on dedicated threads, released together, each running `act`; the wall time in nanoseconds. -/
def together (k : Nat) (act : Nat → Float) : IO Nat := do
  let started ← IO.mkRef 0
  let go ← IO.mkRef false
  let mut tasks := #[]
  for i in [0:k] do
    tasks := tasks.push (← IO.asTask (prio := .dedicated) do
      started.modify (· + 1)
      while !(← go.get) do IO.sleep 0
      return act i)
  while (← started.get) < k do IO.sleep 0
  let t0 ← IO.monoNanosNow
  go.set true
  for t in tasks do discard <| IO.wait t
  return (← IO.monoNanosNow) - t0

def benchMain (args : List String) : IO UInt32 := do
  let reps := (args.head? >>= String.toNat?).getD 5
  IO.println s!"# NUMLEAN_THREADS → {← (Par.threads : BaseIO UInt32)} threads; {← (Par.describe : BaseIO String)}"
  if pass args "nest" "1" && (filter args "nest").isSome then
    let n := 512
    let A := mk Float.toFloat32 (h(n).prod h(n)).numel 1
    let B := mk Float.toFloat32 (h(n).prod h(n)).numel 2
    -- a first round that is not reported: the data, the pool and the dedicated threads exist afterwards
    discard <| together 8 fun i => run32 "c" n A B i.toFloat
    for k in [1, 8, 32] do
      let calls := 8
      let ns ← together k fun i => Id.run do
        let mut s : Float := i.toFloat
        for _ in [0:calls] do s := run32 "c" n A B s
        return s
      let flop := 2.0 * (n * n * n * calls * k).toFloat
      IO.println s!"nest f32 n={n} tasks={k} {fmt2 (flop / ns.toFloat)} GFLOP/s ({fmt2 (ns.toFloat / 1e6)} ms)"
    return 0
  if (filter args "op").any (·.contains "gemv") then
    let sizes := ((filter args "n").map (·.filterMap String.toNat?)).getD [64, 128, 256, 512, 1000, 2000, 4000]
    for prec in ["f32", "f64"] do
      unless pass args "prec" prec do continue
      for n in sizes do
        let f : Float → Float := if prec == "f32" then gemv32 n (mk Float.toFloat32 _ 1) (mk Float.toFloat32 _ 2)
          else gemv64 n (mk id _ 1) (mk id _ 2)
        let mut best : Float := 1e30
        for _ in [0:reps] do
          let (ns, _, _) ← timeCall 1 0.0 f (calib := 2e6) (budget := 25e6)
          best := min best ns
        let bytes := (n * n * (if prec == "f32" then 4 else 8)).toFloat
        IO.println s!"gemv {prec} n={n} {fmt2 (bytes / best)} GB/s ({fmt2 (best / 1e3)} us)"
    return 0
  let sizes := ((filter args "n").map (·.filterMap String.toNat?)).getD [64, 100, 128, 160, 200, 288, 512, 1000, 2000]
  let mbs : List (Option Nat) := ((filter args "mb").map (·.map String.toNat?)).getD [none]
  for prec in ["f32", "f64"] do
    unless pass args "prec" prec do continue
    for n in sizes do
      let A64 := mk id (h(n).prod h(n)).numel 1
      let B64 := mk id (h(n).prod h(n)).numel 2
      let A32 := mk Float.toFloat32 (h(n).prod h(n)).numel 1
      let B32 := mk Float.toFloat32 (h(n).prod h(n)).numel 2
      for variant in ["c", "p", "auto"] do
        unless pass args "variant" variant do continue
        for mb in (if variant == "p" then mbs else [none]) do
          let f : Float → Float := if prec == "f32" then run32 variant n A32 B32 (mb := mb)
            else run64 variant n A64 B64 (mb := mb)
          let mut best : Float := 1e30
          for _ in [0:reps] do
            let (ns, _, _) ← timeCall 1 0.0 f (calib := 2e6) (budget := 25e6)
            best := min best ns
          let flop := 2.0 * (n * n * n).toFloat
          IO.println s!"gemm {prec} {variant} n={n}{match mb with | some m => s!" mb={m}" | none => ""} \
            {fmt2 (flop / best)} GFLOP/s ({fmt2 (best / 1e3)} us)"
  return 0

end NumLean.Benchmarks.Host.ParBench

/-- `lake exe hostParBench` (see the module documentation). -/
public def main (args : List String) : IO UInt32 := NumLean.Benchmarks.Host.ParBench.benchMain args
