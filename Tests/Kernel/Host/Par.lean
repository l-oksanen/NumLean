/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean

/-!
# The parallel matrix product: the same bits for every team

The tiles of the matrix product (`gemmTileC…`, `gemmTileCP…`, `gemmPackB…`) are compiled with
`@[kernel_extern (parallel := true)]`: a launch with a team word above `1` runs its groups on the pool of threads
(`Host/Extern/Par.lean`, `c/numlean_par.c`). What is checked here, in the test program (`run`, from the `main` of
`Tests.lean`) and in child processes of it (`child`, the variable `NUMLEAN_TEST_PAR_CHILD`):

* **bit identity across teams**, in one process: `Host.Ops.tiledC` (one matrix and a batch of three) and `tiledCP`
  (the panels and the tiles) with the
  team words `1`, `2`, `7`, `cores`, `all`, `2xl3`, at `Float32` and `Float64`, `n ∈ {64, 100, 128, 288, 517, 1000}`
  (square, and `n x (n + 13) x (n - 5)`): every result has the bits of the team `1` (the calling thread alone);
* **the regimes** of `Host.Ops.tiledAuto` (`regimes32`, `regimes64`: serial or parallel, `B` packed or not, blocks
  of rows of tiles of `8`, `16` or one block, the panels on `7` threads or the performance cores): the bits of the
  unpacked tiles on the calling thread; and the decisions themselves (`decisionsOK`: the floor and `cap` of the
  parallel regime, the footprint of `B` against the L3 cache, the cache assumed when unknown);
* **across processes**: the product through the instance (`Tensor.matMul`, which decides its team from the shape and
  the tuning table; the sizes up to `517`, `childSizes`) in children with `NUMLEAN_THREADS` = `1` (forced serial),
  `2`, `7`, `32`: the same hashes as this process;
* **no thread with `NUMLEAN_THREADS=1`**: a child computes the products and counts the threads of its process
  (`/proc/self/task`) before and after: no new thread, and the pool has no worker;
* **invalid values** (`0`, `abc`, `4097`): the child stops with NumLean's message and a non-zero exit code;
* **first calls racing, under load**: a child whose 8 tasks call the parallel product for the first time together,
  while 32 more tasks keep every core busy, then compares with the calling thread's bits;
* **nesting**: 8 and 32 tasks each running a `512 x 512 x 512` product at once: no deadlock, the serial bits;
* **a table of another machine**: children under `taskset -c 0-3` (a 4-CPU machine) with `NUMLEAN_THREADS=32`: the
  same hashes, and the team words of a 32-thread table (`32`, `all`, `cores`) give the serial bits on at most 4
  threads (the pool has 3 workers: the team is capped by the allowed CPUs).

Some seconds in all.
-/

namespace NumLean.Tests.KernelLang.Host.Par

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host

/-- The sizes of the products. -/
def sizes : List Nat := [64, 100, 128, 288, 517, 1000]

/-- The team words tried in one process: `1` (the reference), `2`, `7`, the performance cores, every CPU, two per
L3 domain. -/
def teams : List Nat :=
  [1, 2, 7, Tuning.ParMax.cores.word, Tuning.ParMax.all.word, (Tuning.ParMax.perL3 2).word]

/-- Data in `[-3, 3]`, not exactly representable, with zeros. -/
def val (i seed : Nat) : Float := (Float.ofNat (((i + seed) * 7919 + 13) % 601) - 300.0) * 0.0101

/-- A buffer of `Float64` data. -/
def buf64 (n seed : Nat) : AnyBuf Float64 .real := AnyBuf.ofTensor (Tensor.ofFn (I := Fin n) fun i => val i.1 seed)

/-- A buffer of `Float32` data. -/
def buf32 (n seed : Nat) : AnyBuf Float32 .real :=
  AnyBuf.ofTensor (Tensor.ofFn (I := Fin n) fun i => (val i.1 seed).toFloat32)

/-- A hash of the bits of a tensor of `Float64`. -/
@[noinline] def hash64 {n : Nat} (x : Tensor Float64 (Fin n)) : UInt64 :=
  (List.range n).foldl (fun h i => mixHash h (x.data.getD i 0).toBits) 7

/-- A hash of the bits of a tensor of `Float32`. -/
@[noinline] def hash32 {n : Nat} (x : Tensor Float32 (Fin n)) : UInt64 :=
  (List.range n).foldl (fun h i => mixHash h (x.data.getD i 0).toBits.toUInt64) 7

/-- The products of one shape `I x K` by `K x J` at `Float64` with the team word `team`: by tiles reading `B`, by
tiles on packed panels (the panels with the same team), and a batch of three by tiles, hashed. -/
@[noinline] def gemmCodes64 (I J K team : Nat) (seed : Nat := 1) : UInt64 :=
  match Host.gemmCodes64.pick I J with
  | some T =>
    let A := buf64 (I * K) seed
    let B := buf64 (K * J) (seed + 1)
    mixHash (mixHash (hash64 (Host.Ops.tiledRowMajor T 1 I J K 1.25 A B team))
      (hash64 (Host.Ops.tiledCP T Host.gemmCodes64.rowBlock I J K 1.25 A 0 (J : Int) 1 B team team)))
      (hash64 (Host.Ops.tiledRowMajor T 3 I J K 1.25 (buf64 (3 * (I * K)) seed) (buf64 (3 * (K * J)) (seed + 1))
        team))
  | none => 0

/-- The same at `Float32`. -/
@[noinline] def gemmCodes32 (I J K team : Nat) (seed : Nat := 1) : UInt64 :=
  match Host.gemmCodes32.pick I J with
  | some T =>
    let A := buf32 (I * K) seed
    let B := buf32 (K * J) (seed + 1)
    mixHash (mixHash (hash32 (Host.Ops.tiledRowMajor T 1 I J K 1.25 A B team))
      (hash32 (Host.Ops.tiledCP T Host.gemmCodes32.rowBlock I J K 1.25 A 0 (J : Int) 1 B team team)))
      (hash32 (Host.Ops.tiledRowMajor T 3 I J K 1.25 (buf32 (3 * (I * K)) seed) (buf32 (3 * (K * J)) (seed + 1))
        team))
  | none => 0

/-- **The regimes of `Host.Ops.tiledAuto`** at `Float32` (`Host.GemmCodes.parallel`, `packPar`): the codes of the
build with the decisions forced: serial unpacked, serial packed (blocks of `8` rows of tiles), parallel unpacked,
parallel packed (blocks of `16`, the panels on the performance cores), parallel packed in one block. -/
def regimes32 : List (GemmCodes Float32) :=
  let L := Host.gemmCodes32
  let par : GemmCodes Float32 := { L with parFloor := 1, parTeam := Tuning.ParMax.cores.word, cap := 16 }
  [{ L with parFloor := 0, packFrom := Tuning.never }, { L with parFloor := 0, packFrom := 0, rowBlock := 8 },
   { par with packParPct := Tuning.never },
   { par with packParPct := 0, rowBlockPar := 16, packParFloor := 1, packParTeam := Tuning.ParMax.cores.word },
   { par with packParPct := 0, rowBlockPar := Tuning.never, packParFloor := 1, packParTeam := 7 }]

/-- The same at `Float64`. -/
def regimes64 : List (GemmCodes Float64) :=
  let L := Host.gemmCodes64
  let par : GemmCodes Float64 := { L with parFloor := 1, parTeam := Tuning.ParMax.cores.word, cap := 16 }
  [{ L with parFloor := 0, packFrom := Tuning.never }, { L with parFloor := 0, packFrom := 0, rowBlock := 8 },
   { par with packParPct := Tuning.never },
   { par with packParPct := 0, rowBlockPar := 16, packParFloor := 1, packParTeam := Tuning.ParMax.cores.word },
   { par with packParPct := 0, rowBlockPar := Tuning.never, packParFloor := 1, packParTeam := 7 }]

/-- The product of `tiledAuto` in the regime `i` of `regimes32` / `regimes64` (`f32`), hashed. -/
@[noinline] def autoHash (f32 : Bool) (i I J K : Nat) : UInt64 :=
  if f32 then
    match Host.gemmCodes32.pick I J with
    | some T => hash32 (Host.Ops.tiledAuto (regimes32.getD i Host.gemmCodes32) T 1 I J K 1.25 (buf32 (I * K) 1)
        0 ((I * K : Nat) : Int) (K : Int) 1 (buf32 (K * J) 2) 0 ((K * J : Nat) : Int) (J : Int) 1)
    | none => 0
  else
    match Host.gemmCodes64.pick I J with
    | some T => hash64 (Host.Ops.tiledAuto (regimes64.getD i Host.gemmCodes64) T 1 I J K 1.25 (buf64 (I * K) 1)
        0 ((I * K : Nat) : Int) (K : Int) 1 (buf64 (K * J) 2) 0 ((K * J : Nat) : Int) (J : Int) 1)
    | none => 0

/-- The hash of the unpacked tiles on the calling thread (the reference of `autoHash`). -/
@[noinline] def refHash (f32 : Bool) (I J K : Nat) : UInt64 :=
  if f32 then
    match Host.gemmCodes32.pick I J with
    | some T => hash32 (Host.Ops.tiledRowMajor T 1 I J K 1.25 (buf32 (I * K) 1) (buf32 (K * J) 2) 1)
    | none => 0
  else
    match Host.gemmCodes64.pick I J with
    | some T => hash64 (Host.Ops.tiledRowMajor T 1 I J K 1.25 (buf64 (I * K) 1) (buf64 (K * J) 2) 1)
    | none => 0

/-- **The decisions of the regimes**: a product is parallel from the floor of the schedule on and only with more
than one thread in the process; a parallel product packs `B` from its footprint against the L3 cache (8 MiB when
unknown). -/
def decisionsOK : Bool :=
  let L : GemmCodes Float32 :=
    { Host.gemmCodes32 with
      parFloor := 1000
      parTeam := Tuning.ParMax.cores.word
      cap := 16
      packParPct := 100
      l3 := 32 * 1024 * 1024
      bytes := 4 }
  L.parallel 1000 && !L.parallel 999 && !({ L with cap := 1 }.parallel 1000) &&
    !({ L with parTeam := 1 }.parallel 1000) && !({ L with parFloor := 0 }.parallel 1000) &&
    -- 2897^2 * 4 bytes is just above the 32 MiB cache; 2896^2 * 4 just below
    L.packPar 2897 2897 && !L.packPar 2896 2896 && { L with packParPct := 200 }.packPar 4096 4096 &&
    !({ L with packParPct := 200 }.packPar 4095 4096) && !({ L with packParPct := Tuning.never }.packPar 100000 100000) &&
    -- an unknown cache is 8 MiB: 1449^2 * 4 bytes is above it, 1448^2 * 4 below
    { L with l3 := 0 }.packPar 1449 1449 && !({ L with l3 := 0 }.packPar 1448 1448)

/-- The shapes `(I, J, K)` of a size: square, and with three different extents. -/
def shapes (n : Nat) : List (Nat × Nat × Nat) := [(n, n, n), (n, n + 13, n - 5)]

/-- A matrix of `Float64` data. -/
def mat64 (m n seed : Nat) : Float64^[m, n] := Tensor.ofFn fun ij => val (ij.1.val * n + ij.2.val) seed

/-- A matrix of `Float32` data. -/
def mat32 (m n seed : Nat) : Float32^[m, n] := Tensor.ofFn fun ij => (val (ij.1.val * n + ij.2.val) seed).toFloat32

/-- The sizes of the products through the instance in the child processes (the largest of `sizes` is left out: the
data of a `1000 x 1000` matrix take seconds to make and hash, and every child makes them). -/
def childSizes : List Nat := [64, 100, 128, 288, 517]

/-- The hashes of the products through the instance (`Tensor.matMul`: the dispatch decides the team), every size
of `childSizes` and both scalars, as one line. -/
@[noinline] def instanceHashes : IO String := do
  let mut out := #[]
  for n in childSizes do
    let a := mat64 n (n - 5) 1
    let b := mat64 (n - 5) n 2
    let c := Tensor.matMul a b
    out := out.push (toString ((List.range (n * n)).foldl (fun h i => mixHash h (c.data.getD i 0).toBits) 7))
    let a := mat32 n (n - 5) 1
    let b := mat32 (n - 5) n 2
    let c := Tensor.matMul a b
    out := out.push (toString ((List.range (n * n)).foldl (fun h i => mixHash h (c.data.getD i 0).toBits.toUInt64) 7))
  return " ".intercalate out.toList

/-- The number of threads of this process (the entries of `/proc/self/task`). -/
def threadCount : IO Nat := do
  return (← System.FilePath.readDir "/proc/self/task").size

/-- `n` tasks on dedicated threads, released together; their results in order. -/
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

/-- A unit of load: a serial computation of about a millisecond, which keeps a core busy. -/
@[noinline] def load (i : Nat) : UInt64 := Id.run do
  let mut h : UInt64 := i.toUInt64
  for k in [0:400000] do
    h := mixHash h k.toUInt64
  return h

/-- **The child processes**: `hashes` prints the hashes of the products through the instance; `threads` computes them
and prints the threads of the process before and after and the workers of the pool; `race` runs the first calls of
the parallel product from 8 tasks under load from 32 more and compares with the serial bits; `nest` runs 8 and 32
tasks of a `512`-product at once. -/
public def child (mode : String) : IO Unit := do
  match mode with
  | "hashes" => IO.println (← instanceHashes)
  | "threads" =>
    let before ← threadCount
    let h ← instanceHashes
    let after ← threadCount
    IO.println s!"threads {before} {after} workers {← (Par.workers : BaseIO UInt32)} {h.length}"
  | "race" =>
    -- 32 tasks of load, then 8 tasks that call the parallel product first
    let stop ← IO.mkRef false
    let mut loaders := #[]
    for i in [0:32] do
      loaders := loaders.push (← IO.asTask (prio := .dedicated) do
        let mut h : UInt64 := 0
        while !(← stop.get) do h := mixHash h (load i)
        return h)
    -- the data of a task depend on it (its seed), so that no task's product is a constant computed once
    let got ← together 8 fun i => if i % 2 == 0 then gemmCodes32 288 288 288 Tuning.ParMax.cores.word (i + 1)
      else gemmCodes64 288 288 288 Tuning.ParMax.cores.word (i + 1)
    stop.set true
    for t in loaders do discard <| IO.wait t
    let ok := (List.range 8).all fun i =>
      got[i]! == (if i % 2 == 0 then gemmCodes32 288 288 288 1 (i + 1) else gemmCodes64 288 288 288 1 (i + 1))
    IO.println s!"race {if ok then "equal" else "DIFFER"} workers {← (Par.workers : BaseIO UInt32)}"
  | "nest" =>
    for k in [8, 32] do
      let t0 ← IO.monoMsNow
      let got ← together k fun i => gemmCodes32 512 512 512 Tuning.ParMax.cores.word (i % 4 + 1)
      let t1 ← IO.monoMsNow
      let want := (List.range 4).toArray.map fun j => gemmCodes32 512 512 512 1 (j + 1)
      let ok := (List.range k).all fun i => got[i]! == want[i % 4]!
      IO.println s!"nest {k} tasks {if ok then "equal" else "DIFFER"} {t1 - t0} ms"
  | "capped" =>
    -- a table of a 32-thread machine (the team words `32` and `all`) on the CPUs this process may use
    let ok := [32, Tuning.ParMax.all.word, Tuning.ParMax.cores.word].all fun t =>
      gemmCodes32 288 300 200 t == gemmCodes32 288 300 200 1 && gemmCodes64 288 300 200 t == gemmCodes64 288 300 200 1
    IO.println s!"capped {if ok then "equal" else "DIFFER"} threads {← (Par.threads : BaseIO UInt32)} \
      workers {← (Par.workers : BaseIO UInt32)}"
  | m => throw <| IO.userError s!"Par.child: no mode {m}"

/-- Run this test program as a child in the mode `mode`, with the environment `env` and optionally under
`taskset -c <cpus>`: its exit code, standard output and error. -/
def runChild (mode : String) (env : Array (String × Option String)) (cpus : Option String := none) :
    IO IO.Process.Output := do
  let app ← IO.appPath
  let env := env.push ("NUMLEAN_TEST_PAR_CHILD", some mode)
  match cpus with
  | some c => IO.Process.output { cmd := "taskset", args := #["-c", c, app.toString], env := env }
  | none => IO.Process.output { cmd := app.toString, env := env }

/-- **The checks** (see the module documentation). -/
public def run : IO Unit := do
  let mut bad : Array String := #[]
  -- 1. every team, in this process
  for n in sizes do
    for (I, J, K) in shapes n do
      let r64 := gemmCodes64 I J K 1
      let r32 := gemmCodes32 I J K 1
      for t in teams.drop 1 do
        if gemmCodes64 I J K t != r64 then bad := bad.push s!"Float64 {I}x{J}x{K} team {t}"
        if gemmCodes32 I J K t != r32 then bad := bad.push s!"Float32 {I}x{J}x{K} team {t}"
  -- the regimes of `tiledAuto` (serial or parallel, packed or not, any blocks): the bits of the unpacked tiles
  unless decisionsOK do bad := bad.push "the decisions of the regimes"
  for n in [100, 288] do
    for (I, J, K) in shapes n do
      for f32 in [true, false] do
        let r := refHash f32 I J K
        for i in [0:5] do
          if autoHash f32 i I J K != r then bad := bad.push s!"tiledAuto regime {i} {if f32 then "f32" else "f64"} {I}x{J}x{K}"
  -- 2. the instance, in children with several NUMLEAN_THREADS
  let here ← instanceHashes
  for v in ["1", "2", "7", "32"] do
    let o ← runChild "hashes" #[("NUMLEAN_THREADS", some v)]
    if o.exitCode != 0 || o.stdout.trimAscii.toString != here then
      bad := bad.push s!"NUMLEAN_THREADS={v}: other hashes (exit {o.exitCode}) {o.stderr}"
  if (← System.FilePath.pathExists "/usr/bin/taskset") then
    let o ← runChild "hashes" #[("NUMLEAN_THREADS", some "32")] (cpus := some "0-3")
    if o.exitCode != 0 || o.stdout.trimAscii.toString != here then
      bad := bad.push s!"taskset -c 0-3, NUMLEAN_THREADS=32: other hashes (exit {o.exitCode}) {o.stderr}"
    -- the team words of a 32-thread table on 4 allowed CPUs: at most 4 threads (3 workers), the same bits
    let o ← runChild "capped" #[("NUMLEAN_THREADS", some "32")] (cpus := some "0-3")
    unless o.stdout.trimAscii.toString == "capped equal threads 4 workers 3" do
      bad := bad.push s!"taskset -c 0-3, a 32-thread table: {o.stdout} {o.stderr}"
  -- 3. no thread with NUMLEAN_THREADS=1
  let o ← runChild "threads" #[("NUMLEAN_THREADS", some "1")]
  match (o.stdout.trimAscii.toString.splitOn " ") with
  | ["threads", b, a, "workers", "0", _] =>
    unless b == a do bad := bad.push s!"NUMLEAN_THREADS=1: the threads went from {b} to {a}"
  | _ => bad := bad.push s!"NUMLEAN_THREADS=1: {o.stdout} {o.stderr}"
  let o ← runChild "threads" #[("NUMLEAN_THREADS", none)]
  unless (o.stdout.splitOn "workers 0 ").length == 1 do
    bad := bad.push s!"NUMLEAN_THREADS unset: the pool has no worker after the products: {o.stdout}"
  -- 4. invalid values
  for v in ["0", "abc", "4097"] do
    let o ← runChild "hashes" #[("NUMLEAN_THREADS", some v)]
    unless o.exitCode != 0 && (o.stderr.splitOn "is not a number of threads from 1 to 4096").length > 1 do
      bad := bad.push s!"NUMLEAN_THREADS={v}: exit {o.exitCode}, {o.stderr}"
  -- 5. first calls racing under load; 6. nesting
  let o ← runChild "race" #[]
  unless (o.stdout.splitOn "race equal").length > 1 do bad := bad.push s!"race: {o.stdout} {o.stderr}"
  let o ← runChild "nest" #[]
  unless (o.stdout.splitOn "DIFFER").length == 1 && (o.stdout.splitOn "equal").length == 3 do
    bad := bad.push s!"nest: {o.stdout} {o.stderr}"
  IO.print o.stdout
  unless bad.isEmpty do
    throw <| IO.userError s!"the parallel matrix product: {bad}"
  IO.println s!"parallel matrix product: {sizes.length} sizes x 2 shapes x 2 scalars x {teams.length} teams, \
    the 5 regimes of tiledAuto, NUMLEAN_THREADS 1/2/7/32 and taskset, races, nesting: bit for bit"

end NumLean.Tests.KernelLang.Host.Par
