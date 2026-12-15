/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public import Benchmarks.Kernel.Host.Common

/-!
# Code generic in the scalar against concrete code at the host scalars

Not a test: `lake build hostJitBench && taskset -c CPU .lake/build/bin/hostJitBench [run | reduce | model | large] [REPS]` (`large [REPS] [N]`: the in-place rows at `N = 10^6` in turn; `run`: only the rows of `ElemKernel.run`; `reduce`: only `mapSum` and `mapMax`;
`model`: calls through the model's dictionary, not specialised). One thread. The
generic functions take `{R Rs : Type} [RealModelOps R Rs]` and nothing else; each row runs them at `Float64`
(`n = 1, 16, 1000, 10^6`) and once at `Float32` (`n = 1000`), against the same computation written at the concrete
scalar. Columns:

* `concrete`: the function at `Float64` (`Float32`): `map_code`; for `ofFnK` the kernel compiled with the module
  (`@[jit_precompile]`), launched as the others;
* `generic, annotated`: the generic `Tensor.ofFnK` with `@[jit_precompile Float64, Float32]`, its kernel compiled with the
  module; in the other rows the column repeats `generic`;
* `generic`: the generic function without the attribute: `Tensor.ofFnK` launched through `KernelOps`, its kernel
  compiled by the JIT at the first launch; `map`/`zipWith` by the instance of `TensorKernelOps` of the scalar (the loop below
  the floor of the tuning keys `map`/`zip`, the kernel of the tree by the JIT from it on); `mapSum` by the instance
  (the loop); `ElemKernel.run` of a kernel of a user through the host's `KernelOps` (the JIT);
* `ratio`: `generic / concrete`.

The rows: `update` (`y := a x + y` in place, `Axpy R R` of the model), `map`, `zipWith`, `mapSum`, `ofFnK`, `run`
(`ElemKernel.run` of `runK`). Every row compares the bits of its columns (`bits` says `equal` or names
the first difference). **The budget** (stated before the run): `generic` within `10` ns of `concrete` at `n = 1`,
within `1.1×` at `n ≥ 1000`; a row outside it is marked `OUT`.

**The first launch** (the cold and the disk columns): a child process with a fresh cache directory launches each
generic kernel once and times it (the JIT compiles: `cold`); a second child with the same directory times it again
(the JIT loads the library: `disk`).
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.JitBench

open NumLean NumLean.Tensor NumLean.KernelLang NumLean.Benchmarks.Host

/-! ### The generic functions -/

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

/-- The update in place `y := a x + y` (the model's `Axpy R R`). -/
def updG {n : Nat} (a : R) (x y : R^[n]) : R^[n] := Axpy.axpy a x y

/-- A map. -/
def mapG {n : Nat} (x : R^[n]) : R^[n] := x.map fun v => v * 0.5 + 0.25

/-- A zip. -/
def zipG {n : Nat} (x y : R^[n]) : R^[n] := Tensor.zipWith (fun a b => a * 0.5 + b * 0.25) x y

/-- A map-reduction. -/
def sumG {n : Nat} (x : R^[n]) : R := x.mapSum fun v => v * v

/-- A max-reduction of a map. -/
def maxG {n : Nat} (x : R^[n + 1]) : R := x.mapMax fun v => v * v

/-- A per-element kernel. -/
def ofG {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => x[i] * 0.5 + 0.25

/-- The same, precompiled at both host scalars, the sum in the other order: with the text of `ofG` it would serve `ofG`. -/
@[jit_precompile Float64, Float32]
def ofA {n : Nat} (x : R^[n]) : R^[n] := Tensor.ofFnK fun i => 0.25 + x[i] * 0.5

end Generic

/-! ### The concrete functions -/

/-- The update at `Float64`. -/
@[noinline] def updC {n : Nat} (a : Float) (x y : Float^[n]) : Float^[n] := Axpy.axpy a x y
/-- The map at `Float64`. -/
@[noinline] def mapC {n : Nat} (x : Float^[n]) : Float^[n] := x.map fun v => v * 0.5 + 0.25
/-- The zip at `Float64`. -/
@[noinline] def zipC {n : Nat} (x y : Float^[n]) : Float^[n] := Tensor.zipWith (fun a b => a * 0.5 + b * 0.25) x y
/-- The map-reduction at `Float64`. -/
@[noinline] def sumC {n : Nat} (x : Float^[n]) : Float := x.mapSum fun v => v * v
/-- The max-reduction at `Float64`. -/
@[noinline] def maxC {n : Nat} (x : Float^[n + 1]) : Float := x.mapMax fun v => v * v
/-- The per-element kernel at `Float64`, the text of `ofA`. -/
@[noinline, jit_precompile Float64] def ofC {n : Nat} (x : Float^[n]) : Float^[n] := Tensor.ofFnK fun i => 0.25 + x[i] * 0.5
/-- The per-element kernel at `Float32`, the text of `ofA`. -/
@[noinline, jit_precompile Float32] def ofC32 {n : Nat} (x : Float32^[n]) : Float32^[n] := Tensor.ofFnK fun i => 0.25 + x[i] * 0.5

/-- The kernel of `runG`: that of `ofG` with the factors in the other order, so that the launches of `ofG` do not compile it. -/
def runK : ElemKernel .real := kernel% [x] => return 0.5 * x[gid] + 0.25

/-- `ElemKernel.run` of a kernel of a user from generic code: the host's `KernelOps`. -/
def runG {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R^[n] :=
  runK.run () (AnyBuf.ofTensor x, ()) (Fin n)

/-! ### The generic functions at the host scalars (each a function of its own, the generic code specialized) -/

@[noinline] def updG64 {n : Nat} (a : Float) (x y : Float^[n]) : Float^[n] := updG a x y
@[noinline] def mapG64 {n : Nat} (x : Float^[n]) : Float^[n] := mapG x
@[noinline] def zipG64 {n : Nat} (x y : Float^[n]) : Float^[n] := zipG x y
@[noinline] def sumG64 {n : Nat} (x : Float^[n]) : Float := sumG x
@[noinline] def maxG64 {n : Nat} (x : Float^[n + 1]) : Float := maxG x
@[noinline] def ofG64 {n : Nat} (x : Float^[n]) : Float^[n] := ofG x
@[noinline] def ofA64 {n : Nat} (x : Float^[n]) : Float^[n] := ofA x
@[noinline] def runG64 {n : Nat} (x : Float^[n]) : Float^[n] := runG x
@[noinline] def ofG32 {n : Nat} (x : Float32^[n]) : Float32^[n] := ofG x
@[noinline] def ofA32 {n : Nat} (x : Float32^[n]) : Float32^[n] := ofA x

/-! ### Calls through the model's dictionary, not specialised (`hostJitBench model`)

The generic function is compiled once, `@[noinline, nospecialize]`, and called with the dictionary: the cost of a call
through `[RealModelOps R Rs]` (whose parents and fields grew: `HasPlatform`, `TensorKernelOps`, `SmallRep`) against
the same call through the tier classes it needs only, and against the concrete call. -/

/-- `Tensor.dot` through the model's dictionary. -/
@[noinline, nospecialize] def dotM {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x y : R^[n]) : R := x.dot y

/-- `Tensor.dot` through the classes it needs only. -/
@[noinline, nospecialize] def dotT {R Rs : Type} [ArrayType Rs R] [HasDefaultFlatRepr R Rs] [RingOps R] [Star R]
    [TensorRingOps Rs R] {n : Nat} (x y : R^[n]) : R := x.dot y

/-- `Tensor.dot` at `Float64`. -/
@[noinline] def dotC {n : Nat} (x y : Float^[n]) : Float := x.dot y

/-- The update in place through the model's dictionary. -/
@[noinline, nospecialize] def updM {R Rs : Type} [RealModelOps R Rs] {n : Nat} (a : R) (x y : R^[n]) : R^[n] :=
  Axpy.axpy a x y

/-! ### Timing -/

/-- The bits of a tensor of `Float64`. -/
def bits {n : Nat} (x : Float^[n]) : Array UInt64 := (Array.finRange n).map fun i => x[i].toBits

/-- The bits of a tensor of `Float32`. -/
def bits32 {n : Nat} (x : Float32^[n]) : Array UInt64 := (Array.finRange n).map fun i => x[i].toBits.toUInt64

/-- `equal`, or the first position where the bits differ. -/
def compare (a b : Array UInt64) : String :=
  match (List.range a.size).find? (fun i => a[i]! != b[i]!) with
  | none => if a.size == b.size then "equal" else "sizes differ"
  | some i => s!"differ at {i}"

/-- The verdict of the budget: within `10` ns at `n = 1`, within `1.1×` from `n = 1000` on. -/
def budget (n : Nat) (c g : Float) : String :=
  if n == 1 then (if g - c ≤ 10 then "ok" else "OUT")
  else if n ≥ 1000 then (if g ≤ 1.1 * c then "ok" else "OUT")
  else "-"

/-- A line of the table. -/
def line (row : String) (n : Nat) (c a g : Float) (b : String) (shown : Bool := true) : IO Unit :=
  if shown then IO.println s!"| {row} | {n} | {showNs c} | {showNs a} | {showNs g} | {fmt2 (g / c)} | {budget n c g} | {b} |"
  else pure ()

/-- The time of one call of a map of tensors (the result fed back: a stable affine map). -/
@[specialize] def timeMap {n : Nat} (reps : Nat) (x : Float^[n]) (f : Float^[n] → Float^[n]) : IO Float := do
  let (t, _, _) ← timeCall reps x f
  pure t

/-- The rows at `Float64` for `n`. -/
def rows64 (reps n : Nat) (shown : Bool := true) : IO Unit := do
  let x : Float^[n] := mk id n 1
  let y : Float^[n] := mk id n 2
  -- update in place
  do
    let c ← timeMap reps y (updC 0.5 x)
    let g ← timeMap reps y (updG64 0.5 x)
    line "update" n c g g (compare (bits (updC 0.5 x y)) (bits (updG64 0.5 x y))) shown
  -- map
  do
    let c ← timeMap reps x mapC
    let g ← timeMap reps x mapG64
    line "map" n c g g (compare (bits (mapC x)) (bits (mapG64 x))) shown
  -- zipWith
  do
    let c ← timeMap reps x (zipC · y)
    let g ← timeMap reps x (zipG64 · y)
    line "zipWith" n c g g (compare (bits (zipC x y)) (bits (zipG64 x y))) shown
  -- mapSum
  do
    let (c, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + sumC x)
    let (g, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + sumG64 x)
    line "mapSum" n c g g (compare #[(sumC x).toBits] #[(sumG64 x).toBits]) shown
  -- ofFnK
  do
    let c ← timeMap reps x ofC
    let a ← timeMap reps x ofA64
    let g ← timeMap reps x ofG64
    line "ofFnK" n c a g (compare (bits (ofC x)) (bits (ofG64 x)) ++ ", annotated " ++
      compare (bits (ofC x)) (bits (ofA64 x))) shown
  -- ElemKernel.run of a kernel of a user
  do
    let c ← timeMap reps x ofC
    let g ← timeMap reps x runG64
    line "run" n c g g (compare (bits (ofC x)) (bits (runG64 x))) shown

/-- The in-place rows at `n` entries in turn (`hostJitBench large`): `rounds` times the concrete function and the generic one,
each on the same storage, so that a difference is one of the code and not of the pages that a row got. A line per round:
both times and their ratio, and the one that ran first. -/
def largeRows (rounds reps n : Nat) : IO Unit := do
  let y : Float^[n] := mk id n 2
  let turn (row : String) (c g : Float^[n] → Float^[n]) : IO Unit := do
    let mut x : Float^[n] := mk id n 1
    for r in [0:rounds] do
      let first := r % 2 == 0
      let (t1, x1, _) ← timeCall reps x (if first then c else g)
      let (t2, x2, _) ← timeCall reps x1 (if first then g else c)
      x := x2
      let (tc, tg) := if first then (t1, t2) else (t2, t1)
      IO.println s!"| {row} | {n} | {showNs tc} | {showNs tg} | {fmt2 (tg / tc)} | {if first then "concrete" else "generic"} |"
  turn "update" (updC 0.5 y) (updG64 0.5 y)
  turn "map" mapC mapG64
  turn "zipWith" (zipC · y) (zipG64 · y)

/-- The kernel of `runG`, a constant. -/
def kRun : Kernel := runK.toKernel

/-- The prepared kernel of `kRun` (the memo). -/
@[noinline] def memoCost (u : Nat) : Nat := (Host.Jit.Prepared.ofKernelMemo kRun).name.length + u

/-- `ElemKernel.run` with the kernel object given (`K := kRun`). -/
@[noinline] def runK64 {n : Nat} (x : Float^[n]) : Float^[n] :=
  runK.run () (AnyBuf.ofTensor x, ()) (Fin n) kRun rfl

/-- Parts of the launch of `ElemKernel.run` (`hostJitBench parts`). -/
def partsRows (reps : Nat) : IO Unit := do
  let (t, _, _) ← timeCall reps 0 memoCost
  IO.println s!"memo of a constant kernel object: {showNs t}"
  for n in [1, 1000] do
    let x : Float^[n] := mk id n 1
    let c ← timeMap reps x ofC
    let g ← timeMap reps x runG64
    let k ← timeMap reps x runK64
    IO.println s!"n = {n}: concrete {showNs c}, run (default K) {showNs g}, run (K := constant) {showNs k}"

/-- Only the rows of `ElemKernel.run` (`hostJitBench run`): concrete and generic in turn. -/
def runRows (reps n : Nat) : IO Unit := do
  let x : Float^[n] := mk id n 1
  let c ← timeMap reps x ofC
  let g ← timeMap reps x runG64
  let c2 ← timeMap reps x ofC
  let g2 ← timeMap reps x runG64
  line "run" n (min c c2) (min g g2) (min g g2) (compare (bits (ofC x)) (bits (runG64 x)))

/-- Only the rows of the reductions at a generic scalar (`hostJitBench reduce`): `mapSum` and `mapMax`. -/
def reduceRows (reps n : Nat) : IO Unit := do
  let x : Float^[n + 1] := mk id (n + 1) 1
  let (c, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + sumC x)
  let (g, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + sumG64 x)
  line "mapSum" (n + 1) c g g (compare #[(sumC x).toBits] #[(sumG64 x).toBits])
  let (c, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + maxC x)
  let (g, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + maxG64 x)
  line "mapMax" (n + 1) c g g (compare #[(maxC x).toBits] #[(maxG64 x).toBits])

/-- The rows of calls through the dictionary (`hostJitBench model`): concrete, through the classes `dot` needs, through
the model. For the update: concrete, the generic function specialised, through the model. -/
def modelRows (reps n : Nat) : IO Unit := do
  let x : Float^[n] := mk id n 1
  let y : Float^[n] := mk id n 2
  let (c, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + dotC x y)
  let (t, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + dotT x y)
  let (m, _, _) ← timeCall reps (x, (0 : Float)) fun (x, s) => (x, s + dotM x y)
  line "dot: concrete, classes, model" n c t m
    (compare #[(dotC x y).toBits] #[(dotM x y).toBits] ++ ", classes " ++ compare #[(dotC x y).toBits] #[(dotT x y).toBits])
  let c ← timeMap reps y (updC 0.5 x)
  let g ← timeMap reps y (updG64 0.5 x)
  let m ← timeMap reps y (updM 0.5 x)
  line "update: concrete, specialised, model" n c g m (compare (bits (updC 0.5 x y)) (bits (updM 0.5 x y)))

/-- The row at `Float32`. -/
def rows32 (reps n : Nat) : IO Unit := do
  let x : Float32^[n] := mk Float.toFloat32 n 1
  let (c, _, _) ← timeCall reps x ofC32
  let (a, _, _) ← timeCall reps x ofA32
  let (g, _, _) ← timeCall reps x ofG32
  line "ofFnK Float32" n c a g (compare (bits32 (ofC32 x)) (bits32 (ofG32 x)) ++ ", annotated " ++
    compare (bits32 (ofC32 x)) (bits32 (ofA32 x)))

/-- The time of one call, once, in nanoseconds. -/
def once (f : Unit → Float) : IO Float := do
  let t0 ← IO.monoNanosNow
  let v := f ()
  let t1 ← IO.monoNanosNow
  if v.isNaN then IO.println "(a NaN)"
  pure (t1 - t0).toFloat

/-- **The child**: the first launch of each generic kernel, once. -/
def child : IO Unit := do
  let x : Float^[1000] := mk id 1000 1
  let big : Float^[1000000] := mk id 1000000 1
  let x32 : Float32^[1000] := mk Float.toFloat32 1000 1
  let a ← once fun _ => (ofG64 x)[(0 : Fin 1000)]
  let b ← once fun _ => (ofG32 x32)[(0 : Fin 1000)].toFloat
  let c ← once fun _ => (runG64 x)[(0 : Fin 1000)]
  let d ← once fun _ => (mapG64 big)[(0 : Fin 1000000)]
  let e ← once fun _ => (zipG64 big big)[(0 : Fin 1000000)]
  IO.println s!"{a.toUInt64} {b.toUInt64} {c.toUInt64} {d.toUInt64} {e.toUInt64}"

/-- The first launches: a child with a fresh cache (compiled), then a child with the same cache (loaded). -/
def firstLaunches : IO Unit := do
  let dir ← IO.FS.createTempDir
  try
    let app ← IO.appPath
    let run1 : IO (List Float) := do
      let env : Array (String × Option String) :=
        #[("NUMLEAN_JIT_BENCH_CHILD", some "1"), ("XDG_CACHE_HOME", some dir.toString)]
      let out ← IO.Process.output { cmd := app.toString, args := #[], env := env }
      if out.exitCode != 0 then throw <| IO.userError s!"hostJitBench: the child failed:\n{out.stderr}"
      pure ((out.stdout.trimAscii.toString.splitOn " ").map fun s => (s.toNat?.getD 0).toFloat)
    let cold ← run1
    let disk ← run1
    IO.println "\n| first launch (one child each) | cold (compiled) | disk (loaded) |\n|---|---|---|"
    let names := ["ofFnK Float64 n = 1000", "ofFnK Float32 n = 1000", "run Float64 n = 1000",
      "map Float64 n = 10^6", "zipWith Float64 n = 10^6"]
    for (nm, c, d) in names.zip (cold.zip disk) do
      IO.println s!"| {nm} | {showNs c} | {showNs d} |"
  finally
    IO.FS.removeDirAll dir

/-! ### Small maps: the fixed cost of a call (`small`)

`Float64` at `n = 4` and `16`, below the floor of the tuning keys `map` and `zip`: a map whose tree has a parameter
of the call (`v * 0.5 + m`, its parameters a closure, the shape of the map of `Tensor.softmax`) through the instance
(`MapCode.none`: generic code, `Tensor.softmax`) and with the code of `map_code`; the same for a zip; `Tensor.softmax`
itself; and `Buffer.tensorMap`, `Buffer.tensorZip` called directly: the code of `main` below the floor, where the
instance was the loop. One thread; the best of many loops of calls. -/

/-- A map with a parameter through the instance. -/
@[noinline] def smallMapNone (m : Float) {n : Nat} (x : Float^[n]) : Float^[n] :=
  x.map (fun v => v * 0.5 + m) (c := MapCode₁.none _)

/-- The map with the code of `map_code`. -/
@[noinline] def smallMapCode (m : Float) {n : Nat} (x : Float^[n]) : Float^[n] :=
  x.map fun v => v * 0.5 + m

/-- The map by the loop alone (`main` below the floor). -/
@[noinline] def smallMapLoop (m : Float) {n : Nat} (x : Float^[n]) : Float^[n] :=
  Buffer.tensorMap (fun v => v * 0.5 + m) x (Layout.id h(n)) (Layout.Lemmas.injective_id h(n))

/-- A zip with a parameter through the instance. -/
@[noinline] def smallZipNone (m : Float) {n : Nat} (y x : Float^[n]) : Float^[n] :=
  x.zipWith (fun a b => a * 0.5 + b * m) y (c := MapCode₂.none _)

/-- The zip with the code of `map_code`. -/
@[noinline] def smallZipCode (m : Float) {n : Nat} (y x : Float^[n]) : Float^[n] :=
  x.zipWith (fun a b => a * 0.5 + b * m) y

/-- The zip by the loop alone (`main` below the floor). -/
@[noinline] def smallZipLoop (m : Float) {n : Nat} (y x : Float^[n]) : Float^[n] :=
  Buffer.tensorZip (fun a b => a * 0.5 + b * m) x (Layout.id h(n)) (Layout.Lemmas.injective_id h(n)) y
    (Layout.id h(n))

/-- `Tensor.softmax` at `Float64`. -/
@[noinline] def smallSoftmax {n : Nat} (x : Float^[n + 1]) : Float^[n + 1] := x.softmax

/-- The rows of `small` at `n + 1` entries: one line per row, `small <row> <n> <ns>`. -/
def smallRows (reps n : Nat) : IO Unit := do
  let m ← pure (0.25 : Float)
  let x : Float^[n + 1] := mk id (n + 1) 1
  let y : Float^[n + 1] := mk id (n + 1) 2
  let row (nm : String) (t : Float) : IO Unit := IO.println s!"small {nm} {n + 1} {t}"
  row "map-instance" (← timeMap reps x (smallMapNone m))
  row "map-code" (← timeMap reps x (smallMapCode m))
  row "map-loop" (← timeMap reps x (smallMapLoop m))
  row "zip-instance" (← timeMap reps x (smallZipNone m y))
  row "zip-code" (← timeMap reps x (smallZipCode m y))
  row "zip-loop" (← timeMap reps x (smallZipLoop m y))
  row "softmax" (← timeMap reps x smallSoftmax)

end NumLean.Benchmarks.Host.JitBench

open NumLean.Benchmarks.Host.JitBench in
def main (args : List String) : IO Unit := do
  if (← IO.getEnv "NUMLEAN_JIT_BENCH_CHILD").isSome then
    child
    return
  let mode := args.head?.getD ""
  let reps := ((if mode == "run" || mode == "reduce" || mode == "parts" || mode == "model" then args.tail.head? else args.head?).bind
    String.toNat?).getD 5
  if mode == "small" then
    let reps := (args.tail.head?.bind String.toNat?).getD 15
    for n in [3, 15] do smallRows reps n
    return
  if mode == "large" then
    let reps := (args.tail.head?.bind String.toNat?).getD 5
    IO.println "| row | n | concrete | generic | ratio | first |\n|---|---|---|---|---|---|"
    largeRows 6 reps ((args.tail.tail.head?.bind String.toNat?).getD 1000000)
    return
  if mode == "run" then
    IO.println "| row | n | concrete | generic | generic | ratio | budget | bits |\n|---|---|---|---|---|---|---|---|"
    runRows 1 1
    for n in [1, 16, 1000, 1000000] do runRows reps n
    return
  if mode == "parts" then
    partsRows 1
    partsRows reps
    return
  if mode == "model" then
    IO.println "| row | n | concrete | classes / specialised | model | ratio | budget | bits |\n|---|---|---|---|---|---|---|---|"
    modelRows 1 1
    for n in [1, 16, 1000] do modelRows reps n
    return
  if mode == "reduce" then
    IO.println "| row | n | concrete | generic | generic | ratio | budget | bits |\n|---|---|---|---|---|---|---|---|"
    for n in [999, 999999] do reduceRows reps n
    return
  IO.println "Budget: generic within 10 ns of concrete at n = 1, within 1.1x at n >= 1000 (OUT otherwise).\n"
  IO.println "| row | n | concrete | generic, annotated | generic | ratio | budget | bits |"
  IO.println "|---|---|---|---|---|---|---|---|"
  -- warm the JIT (the first launch of each kernel compiles or loads it; timed apart, below)
  rows64 1 1 false
  rows64 1 5000 false
  for n in [1, 16, 1000, 1000000] do
    rows64 reps n
  rows32 reps 1000
  firstLaunches
