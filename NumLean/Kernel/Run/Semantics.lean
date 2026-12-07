/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Init.System.IO

/-!
# The reference semantics at run time: a stop, or an opt-in

A launch of a kernel that has no compiled code for its numbers (the integers of the launch may not fit 64 bits, a
buffer of integers is not stored as the compiled code reads it, the grid has more axes than the code serves, the
member of a family is not compiled, the kernel calls a primitive that no backend prints, …) can still compute its
value: the reference semantics of the kernel language (`Kernel.evalTensor`, the interpreter). That value is the
logical value of the launch, so running it is sound, but it is slower than compiled code by orders of magnitude,
and a program that falls back to it silently looks hung. So **a fall-back stops the program**, with a message that
names the launch, the reason and the opt-in, unless the opt-in is given:

* `runSemantics what why f`: logically `f ()`, the semantics. At run time (`runSemanticsImpl`): with the
  environment variable `NUMLEAN_ALLOW_SEMANTICS=1`, prints a line on standard error and computes `f ()`;
  without it, prints `semanticsStop what why` on standard error and **exits the process with code 1**.
* `runSemanticsLarge work what why f`: the same for the backend that is the interpreter itself (the default
  `KernelOps` instance, `instKernelOpsDefault`, `Kernel/Run/Launch.lean`): a launch of at most `semanticsSmall` work
  items runs the semantics silently (tests, `#eval` of small examples, a kernel run on the host without a backend);
  a larger one is a fall-back as above.

What is not gated: the size dispatch of the host (`Host.Choice`, `Host/Dispatch.lean`), which runs NumLean's own
generic loops below a tuned size (fast compiled Lean code, not the interpreter), and the compiled kernels' own
choices between texts.

**Soundness.** The logical value of `runSemantics what why f` is `f ()`, and the code either returns `f ()` or
returns nothing (the process ends before it returns). An evaluation that does not return proves nothing: a proof
by `native_decide` or a `#guard` whose evaluation stops makes the process that elaborates it exit, and the module
does not build. The environment variable is not a value of the logic (no definition's value depends on it): it
only decides whether `f ()` is computed. So no two modules can see two values of anything through it, unlike a
constant read from the environment when a program starts (`Kernel/TuningFiles.lean`).

**Interpreter contexts.** The elaborator of Lean (`#eval`, `#guard`, `native_decide`) runs the same code: a
fall-back there ends the process of `lean` with the message (the module fails to build; in an editor the file's
worker stops and shows the message). Give the opt-in to `lake build` (`NUMLEAN_ALLOW_SEMANTICS=1 lake build`, or to
the editor's environment) to evaluate such terms anyway.

The trusted part is `runSemanticsImpl` (an `implemented_by`, `scripts/trusted_sites.txt`).
-/

@[expose] public section

namespace NumLean.KernelLang

/-- **The environment variable of the opt-in**: `NUMLEAN_ALLOW_SEMANTICS=1` runs the semantics where a launch has
no compiled code, instead of stopping the program. -/
def allowSemanticsVar : String := "NUMLEAN_ALLOW_SEMANTICS"

/-- **Whether the opt-in is given**: `NUMLEAN_ALLOW_SEMANTICS` is `1`. Read at every fall-back (a fall-back is
slow anyway), so that nothing about it is a constant of the program. -/
def semanticsAllowed : BaseIO Bool := do
  return (← IO.getEnv allowSemanticsVar) == some "1"

/-- **The message of a stop**: what launch, why it has no compiled code, and the opt-in. -/
def semanticsStop (what why : String) : String :=
  s!"NumLean: {what} has no compiled code for this launch: {why}.\n" ++
  "NumLean: running the reference semantics of the kernel language instead (its interpreter) would compute the " ++
  "same value, many times slower; the program stops. To run it anyway (sound, slow), set " ++
  s!"{allowSemanticsVar}=1 (docs/design/overview.md, \"Fall-backs to the semantics\")."

/-- The line printed when the opt-in runs the semantics. -/
def semanticsRunMessage (what why : String) : String :=
  s!"NumLean: {what} has no compiled code for this launch ({why}): running the reference semantics, which is " ++
  s!"slow ({allowSemanticsVar}=1)"

/-- Prints the stop and ends the process with exit code 1 (`IO.Process.exit` does not return). What the program
printed before is flushed first: an exit does not flush the buffered standard output. -/
def stopProgram {α : Type} (msg : String) : IO α := do
  try (← IO.getStdout).flush catch _ => pure ()
  try IO.eprintln msg catch _ => pure ()
  IO.Process.exit 1

/-- **The implementation of `runSemantics`** (trusted). Logical definition: `runSemantics what why f = f ()`.
With the opt-in it prints `semanticsRunMessage` and returns `f ()`; without it, it prints `semanticsStop` and ends
the process (`IO.Process.exit 1`), returning nothing; should that return, it computes `f ()`. **Sound because** it
returns `f ()` or nothing: no evaluation observes another value. -/
unsafe def runSemanticsImpl {α : Type} (what : Unit → String) (why : Unit → String) (f : Unit → α) : α :=
  if unsafeBaseIO semanticsAllowed then
    dbgTrace (semanticsRunMessage (what ()) (why ())) f
  else
    -- the value of the stop is used, so that the compiler keeps the call
    match unsafeIO (stopProgram (α := α) (semanticsStop (what ()) (why ()))) with
    | .ok a => a
    | .error _ => f ()

/-- **A launch that runs the reference semantics `f ()`** because it has no compiled code: `what` names the launch
(the kernel, the operation), `why` the reason. Logically `f ()`; at run time a stop of the program unless the opt-in
`NUMLEAN_ALLOW_SEMANTICS=1` is given (see the module documentation). Not inlined: the code of a launch that runs
compiled code does not contain the interpreter. -/
@[noinline, implemented_by runSemanticsImpl]
def runSemantics {α : Type} (what : Unit → String) (why : Unit → String) (f : Unit → α) : α := f ()

/-- **The size up to which the interpreter runs silently** as a backend of its own (`runSemanticsLarge`): `2 ^ 16`
work items, a fraction of a second of the interpreter for the kernels of the library. -/
def semanticsSmall : Nat := 2 ^ 16

/-- **A launch by the interpreter as a backend** (the default `KernelOps` instance): `f ()`, silently when the
launch has at most `semanticsSmall` work items (`work`), otherwise `runSemantics`. Logically `f ()`. -/
@[inline] def runSemanticsLarge {α : Type} (work : Nat) (what : Unit → String) (why : Unit → String)
    (f : Unit → α) : α :=
  if work ≤ semanticsSmall then f () else runSemantics what why f

end NumLean.KernelLang
