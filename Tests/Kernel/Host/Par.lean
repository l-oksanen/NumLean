/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Tests.Kernel.Host.AxpySelfGerUtil

/-!
# The launches on several threads: the same bits for every number of threads

A large launch runs on the pool of threads (`Host/Par.lean`, `c/numlean_par.c`), which the entry
of each launch asks for by the work of the launch (`Host.Jit.launchTeam`). No launch names its team, so the number of threads is
that of a process: child processes of the test program (`child`, the variable `NUMLEAN_TEST_PAR_CHILD`) run with other values of
`NUMLEAN_THREADS`. What is checked (`run`, from the `main` of `Tests.lean`):

* **the regimes** of `Ops.gemmNewByTiles` (`regimes`: the choices for one thread or for several, `B` packed or not, blocks of rows
  of tiles of `1`, `8`, `16` or one block) at `Float32` and `Float64`, `n ∈ {100, 288}` (square, and `n x (n + 13) x (n - 5)`):
  the bits of the unpacked tiles; and the decisions themselves (`decisionsOK`: the floor of the regime for several threads, the
  footprint of `B` against the L3 cache, the cache assumed when unknown);
* **across processes**: the product through the instance (`Tensor.matMul`) and through every regime in children with
  `NUMLEAN_THREADS` = `1` (the calling thread alone), `2`, `7`, `32`: the same hashes as this process;
* **the other operations on a team** (`teamOps`: updates, `axpySelf`, `gemv` and `ger` on `600 x 600` entries and a product of
  `288 x 288` matrices at the real and the complex scalars, scatter-add and copies at the real ones): the same hashes in children with `NUMLEAN_THREADS` = `1`, `2`,
  `7` as in this process, and each operation alone in a child with `4` threads leaves workers in the pool, so it did run on a team;
* **no thread with `NUMLEAN_THREADS=1`**: a child computes the products and counts the threads of its process
  (`/proc/self/task`) before and after: no new thread, and the pool has no worker;
* **invalid values** (`0`, `abc`, `4097`): the child stops with NumLean's message and a non-zero exit code;
* **first calls racing, under load**: a child whose 8 tasks call the parallel product for the first time together,
  while 32 more tasks keep every core busy, then compares with the product computed alone;
* **nesting**: 8 and 32 tasks each running a `512 x 512 x 512` product at once: no deadlock, the same bits;
* **more threads asked than allowed**: children under `taskset -c 0-3` (a 4-CPU machine) with `NUMLEAN_THREADS=32`: the same
  hashes on at most 4 threads (the pool has 3 workers).

Some seconds in all.
-/

namespace NumLean.Tests.KernelLang.Host.Par

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.KernelLang.Host

/-- Data in `[-3, 3]`, not exactly representable, with zeros. -/
def val (i seed : Nat) : Float := (Float.ofNat (((i + seed) * 7919 + 13) % 601) - 300.0) * 0.0101

/-- **The regimes of `Ops.tiledAuto`**: the tuning `t` and the machine with the choices forced: those for one thread unpacked,
packed in blocks of `8` and of `1` rows of tiles; those for several threads unpacked, packed in blocks of `16`, and packed in one
block. -/
def regimes (t : Ops.GemmTune) (wide : Bool) : List (Ops.GemmTune × Ops.GemmMachine) :=
  let one : Ops.GemmMachine := { wide := wide, several := false, l3 := 0 }
  let many : Ops.GemmMachine := { one with several := true }
  [({ t with packFrom := Tuning.never }, one), ({ t with packFrom := 0, rowBlock := 8 }, one),
    ({ t with packFrom := 0, rowBlock := 1 }, one), ({ t with parFloor := 1, packParPct := none }, many),
    ({ t with parFloor := 1, packParPct := some 0, rowBlockPar := 16 }, many),
    ({ t with parFloor := 1, packParPct := some 0, rowBlockPar := Tuning.never }, many)]

section

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R] [KernelOps R]

/-- A hash of the bits (`bits`) of the product of an `I x K` by a `K x J` matrix by the tiles of `t` on the machine `m`, of data
that depend on `seed`. -/
@[jit_unfold]
def gemmHash (ofFloat : Float → R) (bits : R → UInt64) (t : Ops.GemmTune) (m : Ops.GemmMachine) (I J K seed : Nat) : UInt64 :=
  let la : Layout (h(1).prod (h(I).prod h(K))) h((h(1).prod (h(I).prod h(K))).numel) := Layout.rowMajor _
  let lb : Layout (h(1).prod (h(K).prod h(J))) h((h(1).prod (h(K).prod h(J))).numel) := Layout.rowMajor _
  let A : R^[(h(1).prod (h(I).prod h(K))).numel] := Tensor.ofFn fun i => ofFloat (val i.1 seed)
  let B : R^[(h(1).prod (h(K).prod h(J))).numel] := Tensor.ofFn fun i => ofFloat (val i.1 (seed + 1))
  let C := Ops.gemmNewByTiles t m (ofFloat 1.25) A la B lb
  (List.finRange (h(1).prod (h(I).prod h(J))).numel).foldl (fun h i => mixHash h (bits C[i])) 7

end

/-- `gemmHash` at `Float64`. -/
@[noinline] def gemm64 (t : Ops.GemmTune) (m : Ops.GemmMachine) (I J K : Nat) (seed : Nat := 1) : UInt64 :=
  gemmHash (R := Float64) (fun x => x) Float.toBits t m I J K seed

/-- `gemmHash` at `Float32`. -/
@[noinline] def gemm32 (t : Ops.GemmTune) (m : Ops.GemmMachine) (I J K : Nat) (seed : Nat := 1) : UInt64 :=
  gemmHash (R := Float32) Float.toFloat32 (·.toBits.toUInt64) t m I J K seed

/-- The product of one size with the choices for several threads, at the precision that `seed` picks. -/
@[noinline] def gemmPar (n seed : Nat) : UInt64 :=
  if seed % 2 == 0 then
    let (t, m) := (regimes gemmTune32 false).getD 4 (gemmTune32, ⟨false, true, 0⟩)
    gemm32 t m n n n seed
  else
    let (t, m) := (regimes gemmTune64 false).getD 4 (gemmTune64, ⟨false, true, 0⟩)
    gemm64 t m n n n seed

/-- **The decisions of the regimes**: a product is tuned for several threads from the floor of the schedule on, and only in a
process with several; such a product packs `B` from its footprint against the L3 cache (8 MiB when unknown). -/
def decisionsOK : Bool :=
  let t : Ops.GemmTune := { gemmTune32 with parFloor := 1000, packParPct := some 100, bytes := 4 }
  let m : Ops.GemmMachine := { wide := false, several := true, l3 := 32 * 1024 * 1024 }
  t.parallel m 1000 && !t.parallel m 999 && !t.parallel { m with several := false } 1000 &&
    !({ t with parFloor := 0 }.parallel m 1000) &&
    -- 2897^2 * 4 bytes is just above the 32 MiB cache; 2896^2 * 4 just below
    t.packPar m 2897 2897 && !t.packPar m 2896 2896 && { t with packParPct := some 200 }.packPar m 4096 4096 &&
    !({ t with packParPct := some 200 }.packPar m 4095 4096) && !({ t with packParPct := none }.packPar m 100000 100000) &&
    -- an unknown cache is 8 MiB: 1449^2 * 4 bytes is above it, 1448^2 * 4 below
    t.packPar { m with l3 := 0 } 1449 1449 && !t.packPar { m with l3 := 0 } 1448 1448

/-- The shapes `(I, J, K)` of a size: square, and with three different extents. -/
def shapes (n : Nat) : List (Nat × Nat × Nat) := [(n, n, n), (n, n + 13, n - 5)]

/-- A matrix of `Float64` data. -/
def mat64 (m n seed : Nat) : Float64^[m, n] := Tensor.ofFn fun ij => val (ij.1.val * n + ij.2.val) seed

/-- A matrix of `Float32` data. -/
def mat32 (m n seed : Nat) : Float32^[m, n] := Tensor.ofFn fun ij => (val (ij.1.val * n + ij.2.val) seed).toFloat32

/-- The sizes of the products through the instance in the child processes (the data of a `1000 x 1000` matrix take seconds to make
and hash, and every child makes them). -/
def childSizes : List Nat := [64, 100, 128, 288, 517]

/-- The hashes of the products through the instance (`Tensor.matMul`), every size of `childSizes` and both scalars, and of the
regimes at `288`, as one line. -/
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
  for (t, m) in regimes gemmTune32 false do out := out.push (toString (gemm32 t m 288 301 283))
  for (t, m) in regimes gemmTune64 false do out := out.push (toString (gemm64 t m 288 301 283))
  return " ".intercalate out.toList

/-! ### The other operations, on a team -/

section

open NumLean.Tests.KernelLang.Host.SelfGer (halves_disjoint)

variable {R Rs : Type} [RingOps R] [Star R] [HasDefaultFlatRepr R Rs] [ArrayType Rs R]

/-- The side of the matrices of `teamOps`: `600 x 600` entries are the work of five threads at `Float32` and of ten at `Float64`. -/
def teamSide : Nat := 600

/-- The row-major and the column-major layout of the matrix of `teamOps`. -/
def rowMat : Layout h(teamSide, teamSide) h((h(teamSide, teamSide)).numel) := FinHTupleMap.rowMajorMap h(teamSide, teamSide)

@[inherit_doc rowMat]
def colMat : Layout h(teamSide, teamSide) h((h(teamSide, teamSide)).numel) := FinHTupleMap.colMajorMap h(teamSide, teamSide)

theorem rowMat_injective : rowMat.Injective := FinHTupleMap.Lemmas.injective_rowMajorMap _

theorem colMat_injective : colMat.Injective := (FinHTupleMap.Lemmas.bijective_colMajorMap _).1

/-- A hash of the bits of a tensor. -/
@[specialize] def hashOf {n : Nat} (bits : R → UInt64) (y : R^[n]) : UInt64 :=
  (List.finRange n).foldl (fun h i => mixHash h (bits y[i])) 7

/-- The data of `teamOps`. -/
@[specialize] def teamData (ofFloat : Float → Float → R) (n seed : Nat) : R^[n] :=
  Tensor.ofFn fun i => ofFloat (val i.1 seed) (val i.1 (seed + 5))

/-- **The operations of the algebra by the structure `K`**, each on enough entries for a team: a name and the hash of the
result. -/
@[specialize] def algebraOps (K : TensorRingOps Rs R) (name : String) (ofFloat : Float → Float → R) (bits : R → UInt64) :
    List (String × (Unit → UInt64)) :=
  let N := (h(teamSide, teamSide)).numel
  let a : R := ofFloat 1.25 0.75
  let x (_ : Unit) : R^[N] := teamData ofFloat N 1
  let y (_ : Unit) : R^[N] := teamData ofFloat N 2
  let v (seed : Nat) : R^[teamSide] := teamData ofFloat teamSide seed
  let line : Layout h(teamSide) h(teamSide) := Layout.contiguous1D 0 (by omega)
  have hline : line.Injective := FinHTupleMap.Lemmas.injective_contiguous1D _ _
  let all : Layout h(N) h(N) := Layout.contiguous1D 0 (by omega)
  have hall : all.Injective := FinHTupleMap.Lemmas.injective_contiguous1D _ _
  [(s!"axpy {name}", fun _ => hashOf bits (K.tensorAxpy a (x ()) all (y ()) all hall)),
   (s!"axpy colmajor {name}", fun _ => hashOf bits (K.tensorAxpy a (x ()) colMat (y ()) rowMat rowMat_injective)),
   (s!"mul {name}", fun _ => hashOf bits (K.tensorMul (x ()) all (y ()) all hall)),
   (s!"mul colmajor {name}", fun _ => hashOf bits (K.tensorMul (x ()) rowMat (y ()) colMat colMat_injective)),
   (s!"scal {name}", fun _ => hashOf bits (K.tensorScal a (y ()) all hall)),
   (s!"scal colmajor {name}", fun _ => hashOf bits (K.tensorScal a (y ()) colMat colMat_injective)),
   (s!"axpySelf {name}", fun _ => hashOf bits (K.tensorAxpySelf a (teamData ofFloat (2 * N) 3)
      (Layout.contiguous1D (len := N) 0 (by omega)) (Layout.contiguous1D (len := N) N (by omega))
      (FinHTupleMap.Lemmas.injective_contiguous1D _ _) (halves_disjoint N))),
   (s!"gemv {name}", fun _ => hashOf bits
      (K.tensorGemv false a (some a) (x ()) (rows := h(teamSide)) (cols := h(teamSide)) rowMat (v 3) line (v 4) line hline)),
   (s!"ger {name}", fun _ => hashOf bits
      (K.tensorGer a (v 3) line (v 4) line (x ()) (rows := h(teamSide)) (cols := h(teamSide)) rowMat rowMat_injective)),
   (s!"gemm {name}", fun _ => hashOf bits
      (K.tensorGemmNew (bs := (HTuple.unit : Shape .unit)) (is := h(288)) (js := h(288)) (ks := h(288)) true false a
        (teamData ofFloat _ 1) (Layout.rowMajor _) (teamData ofFloat _ 2) (Layout.rowMajor _)))]

/-- **The exact data movement through the instances of a scalar**: a transpose, a copy of one axis and the sums of the columns. -/
@[specialize] def moveOps [TensorType Rs] [TensorScatterAddOps Rs R] (name : String) (ofFloat : Float → Float → R)
    (bits : R → UInt64) : List (String × (Unit → UInt64)) :=
  let N := (h(teamSide, teamSide)).numel
  let x (_ : Unit) : R^[N] := teamData ofFloat N 1
  let y (_ : Unit) : R^[N] := teamData ofFloat N 2
  let all : Layout h(N) h(N) := Layout.contiguous1D 0 (by omega)
  [(s!"copySlice transposed {name}", fun _ => hashOf bits
      (TensorType.copySlice (Ks := Rs) (x ()) colMat (y ()) rowMat rowMat_injective)),
   (s!"copySlice {name}", fun _ => hashOf bits
      (TensorType.copySlice (Ks := Rs) (x ()) all (y ()) all (FinHTupleMap.Lemmas.injective_contiguous1D _ _))),
   (s!"scatterAdd {name}", fun _ => hashOf bits
      (TensorScatterAddOps.tensorScatterAdd (x ()) rowMat (teamData ofFloat teamSide 2) (FinHTupleMap.sndMap h(teamSide) h(teamSide))))]

end

/-- **The operations on a team** (besides the matrix product): a name and the hash of the result. The real scalars through their
instances; the complex ones by the structures of the compiled launches, because the instance has no size from which it launches
`axpySelf` and `ger` (`Host.Tuning`, the complex tables). -/
def teamOps : List (String × (Unit → UInt64)) :=
  algebraOps (R := Float32) inferInstance "f32" (fun x _ => x.toFloat32) (·.toBits.toUInt64) ++
  algebraOps (R := Float64) inferInstance "f64" (fun x _ => x) Float.toBits ++
  algebraOps (R := Complex32) Host.Cx.tensorRingOps32 "c32" (fun x y => ⟨x.toFloat32, y.toFloat32⟩) (fun z => mixHash z.re.toBits.toUInt64 z.im.toBits.toUInt64) ++
  algebraOps (R := Complex64) Host.Cx.tensorRingOps64 "c64" (fun x y => ⟨x, y⟩) (fun z => mixHash z.re.toBits z.im.toBits) ++
  moveOps (R := Float32) "f32" (fun x _ => x.toFloat32) (·.toBits.toUInt64) ++
  moveOps (R := Float64) "f64" (fun x _ => x) Float.toBits

/-- The hashes of `teamOps`, as one line. -/
@[noinline] def teamHashes : IO String := do
  let mut out := #[]
  for (_, f) in teamOps do out := out.push (toString (f ()))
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
the parallel product from 8 tasks under load from 32 more and compares with the product computed alone; `nest` runs 8 and 32
tasks of a `512`-product at once. -/
public def child (mode : String) : IO Unit := do
  match mode with
  | "hashes" => IO.println (← instanceHashes)
  | "teamHashes" => IO.println (← teamHashes)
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
    let got ← together 8 fun i => gemmPar 288 (i + 1)
    stop.set true
    for t in loaders do discard <| IO.wait t
    let ok := (List.range 8).all fun i =>
      got[i]! == gemmPar 288 (i + 1)
    IO.println s!"race {if ok then "equal" else "DIFFER"} workers {← (Par.workers : BaseIO UInt32)}"
  | "nest" =>
    for k in [8, 32] do
      let t0 ← IO.monoMsNow
      let got ← together k fun i => gemmPar 512 (i % 4 + 1)
      let t1 ← IO.monoMsNow
      let want := (List.range 4).toArray.map fun j => gemmPar 512 (j + 1)
      let ok := (List.range k).all fun i => got[i]! == want[i % 4]!
      IO.println s!"nest {k} tasks {if ok then "equal" else "DIFFER"} {t1 - t0} ms"
  | "capped" =>
    let h ← instanceHashes
    IO.println s!"capped threads {← (Par.threads : BaseIO UInt32)} workers {← (Par.workers : BaseIO UInt32)} {h.length}"
  | m =>
    -- `team <i>`: the operation `i` of `teamOps` alone, then the workers of the pool
    let some (_, f) := (m.dropPrefix? "team ").bind fun i => i.toString.toNat?.bind (teamOps[·]?)
      | throw <| IO.userError s!"Par.child: no mode {m}"
    let h := f ()
    IO.println s!"hash {h}"
    IO.println s!"workers {← (Par.workers : BaseIO UInt32)}"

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
  -- 1. the regimes (the choices for one thread or several, packed or not, any blocks): the bits of the unpacked tiles
  unless decisionsOK do bad := bad.push "the decisions of the regimes"
  for n in [100, 288] do
    for (I, J, K) in shapes n do
      let h32 := (regimes gemmTune32 false).map fun (t, m) => gemm32 t m I J K
      let h64 := (regimes gemmTune64 false).map fun (t, m) => gemm64 t m I J K
      unless h32.all (· == h32.head!) && h64.all (· == h64.head!) do
        bad := bad.push s!"the regimes of {I}x{J}x{K}: {h32} {h64}"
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
    -- 32 threads asked on 4 allowed CPUs: at most 4 threads (3 workers)
    let o ← runChild "capped" #[("NUMLEAN_THREADS", some "32")] (cpus := some "0-3")
    unless o.stdout.startsWith "capped threads 4 workers 3 " do
      bad := bad.push s!"taskset -c 0-3, 32 threads asked: {o.stdout} {o.stderr}"
  -- the other operations: the same bits for every number of threads, and each does run on a team
  let here ← teamHashes
  for v in ["1", "2", "7"] do
    let o ← runChild "teamHashes" #[("NUMLEAN_THREADS", some v)]
    if o.exitCode != 0 || o.stdout.trimAscii.toString != here then
      let names := ((o.stdout.trimAscii.toString.splitOn " ").zip ((here.splitOn " ").zip (teamOps.map (·.1)))).filterMap
        fun (g, w, n) => if g == w then none else some n
      bad := bad.push s!"NUMLEAN_THREADS={v}: other bits (exit {o.exitCode}) of {names} {o.stderr}"
  for ((name, _), i) in teamOps.zipIdx do
    let o ← runChild s!"team {i}" #[("NUMLEAN_THREADS", some "4")]
    unless o.exitCode == 0 && (o.stdout.splitOn "workers ").length == 2 && (o.stdout.splitOn "workers 0").length == 1 do
      bad := bad.push s!"{name}: not on a team with 4 threads (exit {o.exitCode}): {o.stdout} {o.stderr}"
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
    throw <| IO.userError s!"the launches on several threads: {bad}"
  IO.println s!"parallel matrix product: the 6 regimes of Ops.gemmNewByTiles, {childSizes.length} sizes x 2 scalars through the instance with \
    NUMLEAN_THREADS 1/2/7/32 and taskset, races, nesting: bit for bit"
  IO.println s!"launches on a team: {teamOps.length} other operations with NUMLEAN_THREADS 1/2/7, bit for bit, each on several threads"

end NumLean.Tests.KernelLang.Host.Par
