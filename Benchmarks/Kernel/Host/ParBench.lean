/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# The parallel matrix product: speed against the team

Not a test: `lake exe hostParBench [REPS] [key=value ...]` measures the tiles of the matrix product
(`Host.Ops.tiledC`, `B` read in place; `Host.Ops.tiledCP`, `B` packed into panels first, the panels with the same
team), and the dispatch of the instance (`Host.Ops.tiledAuto` with the tables of the build: what `Tensor.matMul`
runs), at `Float32` and `Float64`, square sizes, with the team words `1`, `2`, `4`, `8`, `16`, `32` (capped by
`NUMLEAN_THREADS` and the allowed CPUs, `Host/Extern/Par.lean`). One line per measurement:
`gemm <prec> <variant> n=<n> team=<word> <GFLOP/s> GFLOP/s (<µs> us)`, the best of `REPS` loops (default 5). The
output buffer is a fresh tensor of zeros per call (one fill, as in the library).

`op=gemv`: the fresh matrix-vector product of a row-major `n x n` matrix (`Host.Ops.gemvNewMat`) by team
(`team=0`: the schedule of the build), in GB/s of the matrix read.

`nest=1`: the throughput of `k` tasks (`k = 1, 8, 32`) each running `512 x 512 x 512` products at `Float32`, with
the team of the table (`cores`) and with the calling thread alone, in multiply-adds per second.

Filters and settings: `prec=f32,f64`, `variant=c,p,auto` (also `p1`: the panels on the calling thread, `pack`: the
panels alone), `n=64,128,…` (any sizes; default `64` to `2000`), `team=1,16,…` (any team words, `65536` is `cores`),
`mb=8,32,…` (the rows of tiles per block of `p`, `p1`; default the table's `gemmRowBlock`), `pteam=W` (the team word
of the panels of `p`; default the team of the tiles).
-/

namespace NumLean.Benchmarks.Host.ParBench

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host NumLean.Benchmarks.Host

/-- Data in `[-3, 3]`. -/
def val (i seed : Nat) : Float := (Float.ofNat (((i + seed) * 7919 + 13) % 601) - 300.0) * 0.0101

/-- One product at `Float64`: `variant` `c`, `p` or `auto`, with the team word `team`; `s` the state (it keeps
every call a call: the scale `alpha` depends on it). -/
@[noinline] def run64 (variant : String) (n team : Nat) (A B : AnyBuf Float64 .real) (s : Float)
    (mb : Option Nat := none) (pteam : Option Nat := none) : Float :=
  let alpha : Float := if s > 1e300 then 2.0 else 1.25
  let L := Host.gemmCodes64
  let L := { L with rowBlock := mb.getD L.rowBlock }
  let pt := pteam.getD team
  match L.pick n n with
  | some T =>
    match variant with
      | "c" => (Host.Ops.tiledRowMajor T 1 n n n alpha A B team).data.getD 0 0
      | "p" => (Host.Ops.tiledCP T L.rowBlock n n n alpha A 0 (n : Int) 1 B pt team).data.getD 0 0
      | "p1" => (Host.Ops.tiledCP T L.rowBlock n n n alpha A 0 (n : Int) 1 B 1 team).data.getD 0 0
      | "pack" => (Host.Ops.packB T 1 n n 0 0 (n : Int) 1 B team).data.getD 0 0 + alpha
      | _ => (Host.Ops.tiledAuto L T 1 n n n alpha A 0 ((n * n : Nat) : Int) (n : Int) 1 B 0 ((n * n : Nat) : Int) (n : Int) 1).data.getD 0 0
  | none => 0

/-- One product at `Float32` (see `run64`). -/
@[noinline] def run32 (variant : String) (n team : Nat) (A B : AnyBuf Float32 .real) (s : Float)
    (mb : Option Nat := none) (pteam : Option Nat := none) : Float :=
  let alpha : Float32 := if s > 1e300 then 2.0 else 1.25
  let L := Host.gemmCodes32
  let L := { L with rowBlock := mb.getD L.rowBlock }
  let pt := pteam.getD team
  match L.pick n n with
  | some T =>
    let r : Float32 := match variant with
      | "c" => (Host.Ops.tiledRowMajor T 1 n n n alpha A B team).data.getD 0 0
      | "p" => (Host.Ops.tiledCP T L.rowBlock n n n alpha A 0 (n : Int) 1 B pt team).data.getD 0 0
      | "p1" => (Host.Ops.tiledCP T L.rowBlock n n n alpha A 0 (n : Int) 1 B 1 team).data.getD 0 0
      | "pack" => (Host.Ops.packB T 1 n n 0 0 (n : Int) 1 B team).data.getD 0 0 + alpha
      | _ => (Host.Ops.tiledAuto L T 1 n n n alpha A 0 ((n * n : Nat) : Int) (n : Int) 1 B 0 ((n * n : Nat) : Int) (n : Int) 1).data.getD 0 0
    r.toFloat
  | none => 0

/-- One fresh matrix-vector product `alpha A x` of a row-major `n x n` matrix at `Float64` (`Host.Ops.gemvNewMat`):
the team word `team` on every launch (`0`: the schedule of the build). -/
@[noinline] def gemv64 (n team : Nat) (A : Float64^[n * n]) (x : Float64^[n]) (s : Float) : Float :=
  let alpha : Float := if s > 1e300 then 2.0 else 1.25
  let M := if team == 0 then Host.matCodes64 else { Host.matCodes64 with sched := { per := 1, max := team, cap := 4096 } }
  let amap : Layout h(n, n) h(h(n, n).numel) := Layout.rowMajor _
  let xmap : Layout h(n) h(n) := FinHTupleMap.contiguous1D 0 (by omega)
  (Host.Ops.gemvNewMat M alpha A amap x xmap (Tensor.replicate 0)).data.getD 0 0

/-- The same at `Float32`. -/
@[noinline] def gemv32 (n team : Nat) (A : Float32^[n * n]) (x : Float32^[n]) (s : Float) : Float :=
  let alpha : Float32 := if s > 1e300 then 2.0 else 1.25
  let M := if team == 0 then Host.matCodes32 else { Host.matCodes32 with sched := { per := 1, max := team, cap := 4096 } }
  let amap : Layout h(n, n) h(h(n, n).numel) := Layout.rowMajor _
  let xmap : Layout h(n) h(n) := FinHTupleMap.contiguous1D 0 (by omega)
  ((Host.Ops.gemvNewMat M alpha A amap x xmap (Tensor.replicate 0)).data.getD 0 0).toFloat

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
    let A := AnyBuf.ofTensor (Tensor.ofFn (I := Fin (n * n)) fun i => (val i.1 1).toFloat32)
    let B := AnyBuf.ofTensor (Tensor.ofFn (I := Fin (n * n)) fun i => (val i.1 2).toFloat32)
    -- a first round that is not reported: the data, the pool and the dedicated threads exist afterwards
    discard <| together 8 fun i => run32 "c" n Tuning.ParMax.cores.word A B i.toFloat
    for k in [1, 8, 32] do
      for (name, team) in [("serial", 1), ("cores", Tuning.ParMax.cores.word)] do
        let calls := 8
        let ns ← together k fun i => Id.run do
          let mut s : Float := i.toFloat
          for _ in [0:calls] do s := run32 "c" n team A B s
          return s
        let flop := 2.0 * (n * n * n * calls * k).toFloat
        IO.println s!"nest f32 n={n} tasks={k} team={name} {fmt2 (flop / ns.toFloat)} GFLOP/s ({fmt2 (ns.toFloat / 1e6)} ms)"
    return 0
  if (filter args "op").any (·.contains "gemv") then
    let sizes := ((filter args "n").map (·.filterMap String.toNat?)).getD [64, 128, 256, 512, 1000, 2000, 4000]
    for prec in ["f32", "f64"] do
      unless pass args "prec" prec do continue
      for n in sizes do
        let A64 : Float64^[n * n] := Tensor.ofFn fun i => val i.1 1
        let x64 : Float64^[n] := Tensor.ofFn fun i => val i.1 2
        let A32 : Float32^[n * n] := Tensor.ofFn fun i => (val i.1 1).toFloat32
        let x32 : Float32^[n] := Tensor.ofFn fun i => (val i.1 2).toFloat32
        for team in ((filter args "team").map (·.filterMap String.toNat?)).getD [1, 2, 4, 8, 16, 0] do
          let f : Float → Float := if prec == "f32" then gemv32 n team A32 x32 else gemv64 n team A64 x64
          let mut best : Float := 1e30
          for _ in [0:reps] do
            let (ns, _, _) ← timeCall 1 0.0 f (calib := 2e6) (budget := 25e6)
            best := min best ns
          let bytes := (n * n * (if prec == "f32" then 4 else 8)).toFloat
          IO.println s!"gemv {prec} n={n} team={if team == 0 then "table" else toString team} \
            {fmt2 (bytes / best)} GB/s ({fmt2 (best / 1e3)} us)"
    return 0
  let sizes := ((filter args "n").map (·.filterMap String.toNat?)).getD [64, 100, 128, 160, 200, 288, 512, 1000, 2000]
  let mbs : List (Option Nat) := ((filter args "mb").map (·.map String.toNat?)).getD [none]
  let pteam : Option Nat := (filter args "pteam").bind (·.head? >>= String.toNat?)
  for prec in ["f32", "f64"] do
    unless pass args "prec" prec do continue
    for n in sizes do
      unless pass args "n" (toString n) do continue
      let A64 := AnyBuf.ofTensor (Tensor.ofFn (I := Fin (n * n)) fun i => val i.1 1)
      let B64 := AnyBuf.ofTensor (Tensor.ofFn (I := Fin (n * n)) fun i => val i.1 2)
      let A32 := AnyBuf.ofTensor (Tensor.ofFn (I := Fin (n * n)) fun i => (val i.1 1).toFloat32)
      let B32 := AnyBuf.ofTensor (Tensor.ofFn (I := Fin (n * n)) fun i => (val i.1 2).toFloat32)
      for variant in ["c", "p", "auto", "p1", "pack"] do
        if (variant == "p1" || variant == "pack") && (filter args "variant").isNone then continue
        unless pass args "variant" variant do continue
        for team in (if variant == "auto" then [0] else ((filter args "team").map (·.filterMap String.toNat?)).getD [1, 2, 4, 8, 16, 32]) do
         for mb in (if variant == "p" || variant == "p1" then mbs else [none]) do
          let f : Float → Float := if prec == "f32" then run32 variant n team A32 B32 (mb := mb) (pteam := pteam)
            else run64 variant n team A64 B64 (mb := mb) (pteam := pteam)
          let mut best : Float := 1e30
          for _ in [0:reps] do
            let (ns, _, _) ← timeCall 1 0.0 f (calib := 2e6) (budget := 25e6)
            best := min best ns
          let flop := 2.0 * (n * n * n).toFloat
          IO.println s!"gemm {prec} {variant} n={n} team={if variant == "auto" then "table" else toString team}\
            {match mb with | some m => s!" mb={m}" | none => ""} {fmt2 (flop / best)} GFLOP/s ({fmt2 (best / 1e3)} us)"
  return 0

end NumLean.Benchmarks.Host.ParBench

/-- `lake exe hostParBench` (see the module documentation). -/
public def main (args : List String) : IO UInt32 := NumLean.Benchmarks.Host.ParBench.benchMain args
