/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean
public meta import NumLean
public import Tests.Kernel.Host.JitCore
public meta import Tests.Kernel.Host.JitCore

/-!
# The host scalars without the JIT

A program whose machine cannot compile at run time runs what it ran before the JIT. Three ways the JIT is
unavailable, each in a child process (the environment is read when the process starts):

* `off`: `NUMLEAN_JIT=off`;
* `nocc`: `NUMLEAN_CC` a path that does not exist, the cache empty;
* `badcc`: `NUMLEAN_CC=false` (a compiler that fails on every text), the cache empty.

In each, at `Float64` and `Float32` on `10^6` entries (above the floor of the tuning keys `map`/`zip`, and above
`semanticsSmall`, where the interpreter stops a launch) and on `50000` (between them, where the interpreter would
run silently): `Tensor.map` and `Tensor.zipWith` of code generic in the model (the instances' `tensorMap`/`tensorZip`,
`Host.Jit.mapB`/`zipB`), the host `Tensor.softmax` on `Float32^[10^6]`, and a `Tensor.ofFnK` at the concrete
scalar with `@[jit_precompile Float64]` (compiled with its module). Each runs (no stop), its bits are those of the loop of its function, and it is not
the interpreter: after one call that is not timed (the first call resolves the kernel once: with a failing compiler
that is a process started and failed: must-fix 2 of `review-jit-platform.md`), the least of three timings is below
half the time the interpreter takes for as many entries (the interpreter is two orders slower than the loop),
measured in the same process (a generic `Tensor.ofFnK` at a
model without the certificate, `noCertModel`: the interpreter), so the bound moves with the load of the
machine. Nothing is compiled (`Host.Jit.count`). The time of the loop is printed beside it.

Run: `NUMLEAN_TEST_GROUP=KernelLang.Host.JitOff.run .lake/build/bin/tests`. The group starts the three children
itself (`NUMLEAN_TEST_JITOFF_CHILD`), with the cache in fresh directories; nothing is needed in the environment of
the parent.
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.JitOff

open NumLean.KernelLang NumLean NumLean.Tensor
open NumLean.Tests.KernelLang.Host.JitCore (vecF bits64 bits32 same counts since timed)

section Generic

variable {R Rs : Type} [RealModelOps R Rs]

/-- A map, generic in the scalar. -/
def mapG {n : Nat} (x : R^[n]) : R^[n] := x.map fun v => v * v + v

/-- A zip, generic in the scalar. -/
def zipG {n : Nat} (x y : R^[n]) : R^[n] := Tensor.zipWith (fun a b => a * b + a) x y

end Generic

/-- The test vector at `Float32`, from one test vector at `Float64` (`JitCore.vecF32` builds that vector at every
entry, which is quadratic at the sizes here). -/
@[noinline] def vec32 {n : Nat} (seed : Nat) : Float32^[n] :=
  let x : Float^[n] := vecF seed
  Tensor.ofFn fun i => x[i].toFloat32

/-- A `Tensor.ofFnK` at `Float64`, its kernel compiled with this module. -/
@[noinline, jit_precompile Float64] def ofC {n : Nat} (x : Float^[n]) : Float^[n] := Tensor.ofFnK fun i => x[i] * x[i] + x[i]

set_option linter.numlean.jitSites false in
/-- `x * x - 3 / 8`, a generic `Tensor.ofFnK` without the attribute, whose kernel no module of the program compiles (one with
an equal text would serve it): at `noCertModel` its launch is the interpreter (the
default `KernelOps`, silent up to `semanticsSmall` work items), which is what the bound of the times is measured
with. -/
def sqPlain {R Rs : Type} [RealModelOps R Rs] {n : Nat} (x : R^[n]) : R^[n] :=
  Tensor.ofFnK fun i => x[i] * x[i] - 0.375

/-- NumLean's model of `Float` without the certificate of the host scalar (`HasHostScalar` with its default, `none`): its launches
through `KernelOps` are the interpreter's. -/
@[instance_reducible] def noCertModel : RealModelOps Float (Buffer Float) :=
  { (inferInstance : RealModelOps Float (Buffer Float)) with
    toHasHostScalar := {}, toTensorKernelOps := instTensorKernelOpsBuffer }

/-- The time of the interpreter for one entry (µs): the least of five calls on `4000` entries (after one call not
timed; below the work at which the semantics stop, `semanticsSmall`). -/
def interpPerEntry : IO Float := do
  let x : Float^[4000] := vecF 4
  let _ ← timed fun _ => @sqPlain Float (Buffer Float) noCertModel 4000 x
  let mut best : Float := 1e30
  for _ in [0:5] do
    let (_, t) ← timed fun _ => @sqPlain Float (Buffer Float) noCertModel 4000 x
    if t < best then best := t
  pure (best / 4000)

/-- The value of `f ()` and the least of three timings of it (µs): a sample that the load of the machine stalled
does not decide. -/
def bestOf3 {α : Type} (f : Unit → α) : IO (α × Float) := do
  let (v, t1) ← timed f
  let (_, t2) ← timed f
  let (_, t3) ← timed f
  pure (v, min t1 (min t2 t3))

/-- Fails unless `t` (the time of the operation on `n` entries, µs) is below half of the interpreter's time for
`n` entries (`per` µs an entry); `ref` the time of the loop, printed. -/
def notInterp (what : String) (per : Float) (n : Nat) (t ref : Float) : IO Unit := do
  let bound := per * n.toFloat / 2
  IO.println s!"jit off: {what}: {t} us, the loop {ref} us, bound {bound} us"
  unless t ≤ bound do
    throw <| IO.userError s!"jit off: {what} took {t} us, the interpreter would take {per * n.toFloat} us: not the loop"

/-- The cases at `n` entries (`per`: the time of the interpreter for one entry). Each operation is called once before
it is timed. -/
def casesAt (per : Float) (n : Nat) : IO Unit := do
  let x : Float^[n] := vecF 1
  let y : Float^[n] := vecF 2
  let x32 : Float32^[n] := vec32 1
  let y32 : Float32^[n] := vec32 2
  -- the references, by Lean's loops, timed
  let (rm64, tm64) ← timed fun _ => (Tensor.ofFn fun i => x[i] * x[i] + x[i] : Float^[n])
  let (rz64, tz64) ← timed fun _ => (Tensor.ofFn fun i => x[i] * y[i] + x[i] : Float^[n])
  let (rm32, tm32) ← timed fun _ => (Tensor.ofFn fun i => x32[i] * x32[i] + x32[i] : Float32^[n])
  let (rz32, tz32) ← timed fun _ => (Tensor.ofFn fun i => x32[i] * y32[i] + x32[i] : Float32^[n])
  let _ ← timed fun _ => mapG x
  let (m64, t) ← bestOf3 fun _ => mapG x
  same s!"map 64 n={n}" (bits64 m64) (bits64 rm64)
  notInterp s!"map 64 n={n}" per n t tm64
  let _ ← timed fun _ => zipG x y
  let (z64, t) ← bestOf3 fun _ => zipG x y
  same s!"zip 64 n={n}" (bits64 z64) (bits64 rz64)
  notInterp s!"zip 64 n={n}" per n t tz64
  let _ ← timed fun _ => mapG x32
  let (m32, t) ← bestOf3 fun _ => mapG x32
  same s!"map 32 n={n}" (bits32 m32) (bits32 rm32)
  notInterp s!"map 32 n={n}" per n t tm32
  let _ ← timed fun _ => zipG x32 y32
  let (z32, t) ← bestOf3 fun _ => zipG x32 y32
  same s!"zip 32 n={n}" (bits32 z32) (bits32 rz32)
  notInterp s!"zip 32 n={n}" per n t tz32
  let _ ← timed fun _ => ofC x
  let (o64, t) ← bestOf3 fun _ => ofC x
  same s!"ofFnK 64 n={n}" (bits64 o64) (bits64 rm64)
  notInterp s!"ofFnK 64 n={n}" per n t tm64

/-- The host `Tensor.softmax` on `Float32^[10^6]`, against its loop (`per`: the interpreter, one entry). -/
def caseSoftmax (per : Float) : IO Unit := do
  let x : Float32^[999999 + 1] := vec32 3
  let m := x.maxEntry
  let s := x.sumExpSub m
  let (r, tr) ← timed fun _ => (Tensor.ofFn fun i => ROps.exp (x[i] - m) / s : Float32^[999999 + 1])
  let _ ← timed fun _ => x.softmax
  let (v, t) ← bestOf3 fun _ => x.softmax
  same "softmax 32" (bits32 v) (bits32 r)
  notInterp "softmax 32" per 1000000 t tr

/-- **An unannotated generic `Tensor.ofFnK` at a host float** (`sqPlain` at NumLean's model of `Float64`: its typed
call site into the JIT) without the JIT: the interpreter, silently, on `1000` entries, with the bits of the loop
(review 2, must-fix 2: it stopped at every size). The same at `Float32`. -/
def caseUnannotated : IO Unit := do
  let x : Float^[1000] := vecF 5
  same "unannotated ofFnK 64 n=1000" (bits64 (sqPlain x)) (bits64 (Tensor.ofFn fun i => x[i] * x[i] - 0.375 : Float^[1000]))
  let y : Float32^[1000] := vec32 5
  same "unannotated ofFnK 32 n=1000" (bits32 (sqPlain y))
    (bits32 (Tensor.ofFn fun i => y[i] * y[i] - 0.375 : Float32^[1000]))

/-- **The same above `semanticsSmall`** (`70000` entries): the stop of the interpreter as a backend, as on `main`
(the child exits with an error that names `semanticsSmall`). -/
def caseUnannotatedLarge : IO Unit := do
  let x : Float^[70000] := vecF 5
  let v := sqPlain x
  IO.println s!"jit off: unannotated ofFnK n=70000 ran: {v[(0 : Fin 70000)]}"

/-- **A child** (`NUMLEAN_TEST_JITOFF_CHILD`): the cases, nothing compiled. -/
def child (c : String) : IO Unit := do
  if c.endsWith "-large" then caseUnannotatedLarge; return
  let base ← counts
  caseUnannotated
  let per ← interpPerEntry
  IO.println s!"jit off ({c}): the interpreter, {per} us an entry"
  casesAt per 1000000
  casesAt per 50000
  caseSoftmax per
  let (k, l) ← since base
  IO.println s!"jit off ({c}): compiled {k}, loaded {l}"
  unless k + l == 0 do throw <| IO.userError s!"jit off ({c}): compiled {k}, loaded {l}, expected nothing"

/-- Runs the child `c` with the cache in `dir` and the extra environment `env`. -/
def runChild (c : String) (dir : System.FilePath) (env : Array (String × Option String)) : IO Unit := do
  let app ← IO.appPath
  let env := #[("NUMLEAN_TEST_JITOFF_CHILD", some c), ("XDG_CACHE_HOME", some dir.toString),
    ("NUMLEAN_ALLOW_SEMANTICS", none)] ++ env
  let out ← IO.Process.output { cmd := app.toString, env := env }
  IO.eprint out.stderr
  IO.print out.stdout
  unless out.exitCode == 0 do throw <| IO.userError s!"jit off: the child {c} exited with {out.exitCode}"

/-- Runs the child `c`, which must stop the program with a message that names `semanticsSmall`. -/
def runChildStops (c : String) (dir : System.FilePath) (env : Array (String × Option String)) : IO Unit := do
  let app ← IO.appPath
  let env := #[("NUMLEAN_TEST_JITOFF_CHILD", some c), ("XDG_CACHE_HOME", some dir.toString),
    ("NUMLEAN_ALLOW_SEMANTICS", none)] ++ env
  let out ← IO.Process.output { cmd := app.toString, env := env }
  if out.exitCode == 0 then
    IO.print out.stdout
    throw <| IO.userError s!"jit off: the child {c} ran a launch of more than semanticsSmall work items silently"
  unless (out.stderr.splitOn "semanticsSmall").length > 1 do
    IO.eprint out.stderr
    throw <| IO.userError s!"jit off: the child {c} stopped without naming semanticsSmall"
  IO.println s!"jit off ({c}): stopped above semanticsSmall, as on main"

/-- **The group**: the three children, and two that must stop. -/
def run : IO Unit := do
  let base ← IO.FS.createTempDir
  try
    runChild "off" (base / "off") #[("NUMLEAN_JIT", some "off")]
    runChild "nocc" (base / "nocc") #[("NUMLEAN_JIT", none), ("NUMLEAN_CC", some (base / "no-such-cc").toString)]
    runChild "badcc" (base / "badcc") #[("NUMLEAN_JIT", none), ("NUMLEAN_CC", some "false")]
    runChildStops "off-large" (base / "off-large") #[("NUMLEAN_JIT", some "off")]
    runChildStops "nocc-large" (base / "nocc-large")
      #[("NUMLEAN_JIT", none), ("NUMLEAN_CC", some (base / "no-such-cc").toString)]
    IO.println "jit off: done"
  finally
    IO.FS.removeDirAll base

end NumLean.Tests.KernelLang.Host.JitOff
