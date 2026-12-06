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
scalar (its precompiled member). Each runs (no stop), its bits are those of the loop of its function, and its time is
of the order of the loop's (at most `10×` and `2` ms above it; the interpreter is two orders slower). Nothing is
compiled (`Host.Jit.count`).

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

/-- A `Tensor.ofFnK` at `Float64`: the precompiled member of its call site. -/
@[noinline] def ofC {n : Nat} (x : Float^[n]) : Float^[n] := Tensor.ofFnK fun i => x[i] * x[i] + x[i]

/-- Fails unless `t` (the time of the operation, µs) is of the order of `ref` (the time of the loop, µs). -/
def orderOf (what : String) (t ref : Float) : IO Unit := do
  IO.println s!"jit off: {what}: {t} us, the loop {ref} us"
  unless t ≤ 10 * ref + 2000 do
    throw <| IO.userError s!"jit off: {what} took {t} us, the loop {ref} us: not the loop"

/-- The cases at `n` entries. -/
def casesAt (n : Nat) : IO Unit := do
  let x : Float^[n] := vecF 1
  let y : Float^[n] := vecF 2
  let x32 : Float32^[n] := vec32 1
  let y32 : Float32^[n] := vec32 2
  -- the references, by Lean's loops, timed
  let (rm64, tm64) ← timed fun _ => (Tensor.ofFn fun i => x[i] * x[i] + x[i] : Float^[n])
  let (rz64, tz64) ← timed fun _ => (Tensor.ofFn fun i => x[i] * y[i] + x[i] : Float^[n])
  let (rm32, tm32) ← timed fun _ => (Tensor.ofFn fun i => x32[i] * x32[i] + x32[i] : Float32^[n])
  let (rz32, tz32) ← timed fun _ => (Tensor.ofFn fun i => x32[i] * y32[i] + x32[i] : Float32^[n])
  let (m64, t) ← timed fun _ => mapG x
  same s!"map 64 n={n}" (bits64 m64) (bits64 rm64)
  orderOf s!"map 64 n={n}" t tm64
  let (z64, t) ← timed fun _ => zipG x y
  same s!"zip 64 n={n}" (bits64 z64) (bits64 rz64)
  orderOf s!"zip 64 n={n}" t tz64
  let (m32, t) ← timed fun _ => mapG x32
  same s!"map 32 n={n}" (bits32 m32) (bits32 rm32)
  orderOf s!"map 32 n={n}" t tm32
  let (z32, t) ← timed fun _ => zipG x32 y32
  same s!"zip 32 n={n}" (bits32 z32) (bits32 rz32)
  orderOf s!"zip 32 n={n}" t tz32
  let (o64, t) ← timed fun _ => ofC x
  same s!"ofFnK 64 n={n}" (bits64 o64) (bits64 rm64)
  orderOf s!"ofFnK 64 n={n}" t tm64

/-- The host `Tensor.softmax` on `Float32^[10^6]`, against its loop. -/
def caseSoftmax : IO Unit := do
  let x : Float32^[999999 + 1] := vec32 3
  let m := x.maxEntry
  let s := x.sumExpSub m
  let (r, tr) ← timed fun _ => (Tensor.ofFn fun i => ROps.exp (x[i] - m) / s : Float32^[999999 + 1])
  let (v, t) ← timed fun _ => x.softmax
  same "softmax 32" (bits32 v) (bits32 r)
  orderOf "softmax 32" t tr

/-- **A child** (`NUMLEAN_TEST_JITOFF_CHILD`): the cases, nothing compiled. -/
def child (c : String) : IO Unit := do
  let base ← counts
  casesAt 1000000
  casesAt 50000
  caseSoftmax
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

/-- **The group**: the three children. -/
def run : IO Unit := do
  let base ← IO.FS.createTempDir
  try
    runChild "off" (base / "off") #[("NUMLEAN_JIT", some "off")]
    runChild "nocc" (base / "nocc") #[("NUMLEAN_JIT", none), ("NUMLEAN_CC", some (base / "no-such-cc").toString)]
    runChild "badcc" (base / "badcc") #[("NUMLEAN_JIT", none), ("NUMLEAN_CC", some "false")]
    IO.println "jit off: done"
  finally
    IO.FS.removeDirAll base

end NumLean.Tests.KernelLang.Host.JitOff
