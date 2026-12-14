/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Tests.Kernel.Host.Launch
public import Tests.Kernel.Codegen.Floor

/-!
# A launch without compiled code stops the program, unless `NUMLEAN_ALLOW_SEMANTICS=1`

Every fall-back of a launch to the reference semantics (`runSemantics`, `NumLean/Kernel/Run/Semantics.lean`) is
tested **in a child process** (this test program, `NUMLEAN_TEST_STOP_CASE=<case>`), once without and once with the
opt-in:

* without it the child exits with code `1`, prints nothing of a result, and its standard error names the launch and
  the reason of the case;
* with `NUMLEAN_ALLOW_SEMANTICS=1` it exits with `0`, prints the line of the opt-in on standard error and the
  result, which is the reference semantics (`Kernel.evalTensorAt`, evaluated directly in the parent: a direct
  evaluation of the semantics is no launch and is not gated).

The cases, one per reason of `Host.Plan.whySemantics` and per site:

* `wide`: `axpyS` with an offset of `10 ^ 30` (no machine integer holds the integers of the launch);
* `store`: `spmv` with a buffer of integers stored in 64 bits (the host code reads `int` as 32 bits);
* `grid`: `outerK` on a grid of three axes (the host code serves two);
* `member`: the member `5` of the family `axpyFam`, whose members `0 … 3` are compiled (`Host.Family.slow`, what
  `Family.run` calls for a member without code);
* `pre`: `tileK16` (`Tests/Kernel/Codegen/Floor.lean`, a call of `floorIn`) launched by `runAt`, which takes no
  proof of `Kernel.CallsPre` (the reason names the launches that do);
* `overflow`: `prodK` with the offset `2 ^ 40 * 0 * 2 ^ 40`, through the host instance: every integer of the launch is
  small, the test in C multiplies the factors in another order and meets `2 ^ 80`, and the reason says so (only the stop, as `defaultLarge`);
* `defaultLarge`: `tensorScal` of `tensorRingOpsByLanes` at `Float64` with the default `KernelOps` named (the
  interpreter, `instKernelOpsDefault`; the instance found at `Float64` is the host's, which runs the kernel compiled
  by the JIT), over `2 ^ 17` entries: more than `semanticsSmall` work items (only
  the stop: with the opt-in the interpreter takes minutes here);
* `defaultSmall`: the same over `1000` entries: the interpreter runs silently, without the opt-in.

Not tested here: `Host.launch` / `Host.launchInPlace` without code (no kernel of the tests is launched through the
registry without compiled code; the reason is a constant string).
-/

@[expose] public section

namespace NumLean.Tests.KernelLang.Host.SemanticsStop

open NumLean.KernelLang NumLean NumLean.Tensor NumLean.Tests.KernelLang.Codegen
open NumLean.Tests.KernelLang.Examples NumLean.Tests.KernelLang.Host
open NumLean.Tests.KernelLang.Codegen.Floor (tileK tileK16 tileIns)

/-- A digest of the bits of a tensor. -/
def digest {m : Nat} (t : Float64^[m]) : UInt64 :=
  (List.finRange m).foldl (fun h i => mixHash h t[i].toBits) 7

/-- The operands of a case, and the launch (`run`) and the reference (`ref`) on them. -/
structure Case where
  /-- The name, the value of `NUMLEAN_TEST_STOP_CASE`. -/
  name : String
  /-- A part of the message of the stop: the reason of this case. -/
  why : String
  /-- The digest of the launch. -/
  run : Unit → UInt64
  /-- The digest of the reference semantics, evaluated directly (`none`: not compared). -/
  ref : Option (Unit → UInt64)
  /-- Whether the run with the opt-in is tested (the same `runSemantics` for every case; not for a case whose
  interpretation takes minutes). -/
  optIn : Bool := true

/-- `axpyS` and its operands with the offset `xo`. -/
def axpySArgs (xo : Int) : Env Float64 axpyS.toKernel.sig.params × Ins Float64 axpyS.toKernel.sig.bufs :=
  ((0.5, (xo, ((1 : Int), ((0 : Int), ((1 : Int), ()))))), (↑(vec 13 (g p64 4)), ↑(vec 12 (g p64 5)), ()))

/-- The operands of `spmv` with the row pointers stored in 64 bits. -/
def spmvIns : Ins Float64 spmv.toKernel.sig.bufs :=
  let rp64 : Tensor Int64 (Fin 6) := Tensor.ofFn fun i => Int64.ofNat #[0, 2, 3, 3, 6, 7][i.val]!
  let cl32 : Tensor Int32 (Fin 7) := Tensor.ofFn fun i => Int32.ofNat #[0, 3, 1, 0, 2, 4, 4][i.val]!
  (AnyBuf.ofInt64 rp64, AnyBuf.ofInt32 cl32, ↑(vec 7 (g p64 14)), ↑(vec 5 (g p64 15)), ())

/-- The operands of `outerK`. -/
def outerIns : Ins Float64 outerK.toKernel.sig.bufs := (↑(vec 6 (g p64 17)), ↑(vec 4 (g p64 18)), ())

/-- The member `5` of `axpyFam`: its parameters (every offset and stride `0`) and operands. -/
def famParams : Env Float64 (axpyFam 5).toKernel.sig.params := (0.5, Env.ints (fun _ => 0) _)

/-- The operands of the member `5`. -/
def famIns : Ins Float64 (axpyFam 5).toKernel.sig.bufs := (↑(vec 4 (g p64 40)), ↑(vec 4 (g p64 41)), ())

/-- A load at an offset that is a product of three parameters. -/
def prodK : ElemKernel .real := kernel% (p q r : int) [x] => return x[gid + p * r * q]

/-- `tensorScal` of `n` entries (one work item per entry) by the kernels of the library with the default
`KernelOps` (the interpreter). -/
def defaultScal (n : Nat) : UInt64 :=
  -- the interpreter by name: the instance that `Float64` finds is the host's (`Host.Jit.instKernelOpsHost`), whose
  -- compiled code runs the kernel compiled by the JIT and does not stop
  letI : KernelOps Float64 := instKernelOpsDefault
  let ops : TensorRingOps (Buffer Float64) Float64 := tensorRingOpsByLanes
  let row : Layout h(n) h(n) := Layout.id h(n)
  digest (ops.tensorScal 0.5 (vec n (g p64 3)) row (Layout.Lemmas.injective_id h(n)))

-- A case is a closed term: extracted, it would be computed when the program starts, not when the case runs.
set_option compiler.extract_closed false in
/-- The cases. -/
def cases : List Case :=
  [ { name := "wide", why := "not below 2^63"
      run := fun _ => let (p, i) := axpySArgs (10 ^ 30); digest (axpyS.host64.runAt p i [4] 0 (vec 13 (g p64 4)))
      ref := some fun _ => let (p, i) := axpySArgs (10 ^ 30)
        digest (axpyS.toKernel.evalTensorAt p i [4] 0 (vec 13 (g p64 4))) },
    { name := "store", why := "the input buffer 0 is integers not stored as the compiled code reads them"
      run := fun _ => digest (spmv.host64.runAt () spmvIns [5] 0 (vec 5 fun _ => 0))
      ref := some fun _ => digest (spmv.toKernel.evalTensorAt () spmvIns [5] 0 (vec 5 fun _ => 0)) },
    { name := "grid", why := "the grid of the launch has 3 axes and the compiled code serves 2"
      run := fun _ => digest (outerK.host64.runAt () outerIns [2, 3, 4] 0 (vec 24 fun _ => 0))
      ref := some fun _ => digest (outerK.toKernel.evalTensorAt () outerIns [2, 3, 4] 0 (vec 24 fun _ => 0)) },
    { name := "member", why := "the family has no compiled code for the member 5"
      run := fun _ => digest (Host.Family.slow (fun r => (axpyFam r).toKernel) 5 famParams famIns [1, 1, 1, 1, 1]
        (vec 4 (g p64 40)))
      ref := some fun _ => digest ((axpyFam 5).toKernel.evalTensor famParams famIns [1, 1, 1, 1, 1]
        (vec 4 (g p64 40))) },
    { name := "pre", why := "the kernel calls primitives with preconditions (floorIn), whose calls the test of a " ++
        "launch does not check: launch it with a proof of `Kernel.CallsPre` (`runAtPre`"
      run := fun _ => digest (tileK16.host64.runAt ((0.25 : Float64), ()) (tileIns 64) [64] 0 (vec 64 fun _ => 0))
      ref := some fun _ => digest ((tileK 16).toKernel.evalTensorAt ((0.25 : Float64), ()) (tileIns 64) [64] 0
        (vec 64 fun _ => 0)) },
    { name := "overflow", why := "does not fit 64 bits"
      run := fun _ => digest (prodK.runFlat ((2 ^ 40 : Int), ((2 ^ 40 : Int), ((0 : Int), ()))) (↑(vec (2 ^ 17) (g p64 3)), ()) [2 ^ 17])
      ref := none
      optIn := false },
    { name := "defaultLarge", why := "more than 65536 (`semanticsSmall`)"
      run := fun _ => defaultScal (2 ^ 17)
      ref := none
      -- the interpreter takes about four minutes over these `2 ^ 17` work items: what the stop is for
      optIn := false } ]

set_option compiler.extract_closed false in
/-- **The child**: runs the case of `NUMLEAN_TEST_STOP_CASE` and prints its digest. -/
def child (c : String) : IO Unit := do
  if c == "defaultSmall" then
    IO.println s!"value: {defaultScal 1000}"
  else match cases.find? (·.name == c) with
    | some k => IO.println s!"value: {k.run ()}"
    | none => throw <| IO.userError s!"no stop case {c}"

/-- Runs the case `c` in a child process, with or without the opt-in. -/
def spawn (c : String) (allow : Bool) : IO IO.Process.Output := do
  let app ← IO.appPath
  let env := #[("NUMLEAN_TEST_STOP_CASE", some c),
    ("NUMLEAN_ALLOW_SEMANTICS", if allow then some "1" else none)]
  IO.Process.output { cmd := app.toString, env := env }

/-- Whether `sub` occurs in `s`. -/
def has (s sub : String) : Bool := (s.splitOn sub).length > 1

/-- **The test** (see the module documentation). -/
def run : IO Unit := do
  let fail (m : String) : IO Unit := throw <| IO.userError s!"SemanticsStop: {m}"
  for k in cases do
    let o ← spawn k.name false
    unless o.exitCode == 1 do fail s!"{k.name}: without the opt-in the exit code is {o.exitCode}, not 1"
    if has o.stdout "value:" then fail s!"{k.name}: without the opt-in a result was printed"
    unless has o.stderr "has no compiled code for this launch" && has o.stderr k.why &&
        has o.stderr "NUMLEAN_ALLOW_SEMANTICS=1" do
      fail s!"{k.name}: the message does not give the reason `{k.why}` and the opt-in:\n{o.stderr}"
    unless k.optIn do continue
    let o ← spawn k.name true
    unless o.exitCode == 0 do fail s!"{k.name}: with the opt-in the exit code is {o.exitCode}:\n{o.stderr}"
    unless has o.stderr "running the reference semantics" do fail s!"{k.name}: with the opt-in no line on stderr"
    if let some ref := k.ref then
      unless has o.stdout s!"value: {ref ()}" do
        fail s!"{k.name}: with the opt-in the result is not the semantics:\n{o.stdout}"
    else unless has o.stdout "value:" do fail s!"{k.name}: with the opt-in no result"
  let o ← spawn "defaultSmall" false
  unless o.exitCode == 0 && has o.stdout "value:" && !has o.stderr "NumLean:" do
    fail s!"defaultSmall: the interpreter at a small size did not run silently (exit {o.exitCode}):\n{o.stderr}"
  IO.println s!"SemanticsStop: {cases.length} fall-backs stop the program with their reason, run the semantics with NUMLEAN_ALLOW_SEMANTICS=1; a small launch of the interpreter runs silently"

end NumLean.Tests.KernelLang.Host.SemanticsStop
