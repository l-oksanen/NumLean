module

public import Tests.Kernel.Host.AxpySelfGer

/-!
# The test program of `axpySelfD` and `gerD`

`Tests/Kernel/Host/run.sh Tests.Kernel.Host.AxpySelfGerRun` builds and runs it: the tests of
`Tests/Kernel/Host/AxpySelfGer.lean` (the compiled `Host.Ops.axpySelfD` and `Host.Ops.gerD` against the
interpreter, bit for bit, and their updates in place). The tests are compiled: a kernel compiled with
`@[kernel_extern]` cannot run in the interpreter.
-/

public section

/-- The tests of `axpySelfD` and `gerD`. -/
def main : IO Unit := do
  NumLean.Tests.KernelLang.Host.runSelfGer
  unsafe NumLean.Tests.KernelLang.Host.runSelfInPlace
