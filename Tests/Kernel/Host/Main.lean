module

public import Tests.Kernel.Host.AxpySelfGer
public import Tests.Kernel.Host.GemmTile
public import Tests.Kernel.Host.GemvMatRun
public import Tests.Kernel.Host.Launch
public import Tests.Kernel.Host.OpsRun
public import Tests.Kernel.Host.ReduceChunk
public import Tests.Kernel.Host.RingRun

/-!
# The test program of the host backend

`Tests/Kernel/Host/run.sh` builds and runs it. The tests are compiled: a kernel compiled with `@[kernel_extern]`
cannot run in the interpreter. When `Tests.lean` calls the `run` functions from its `main`, this file is not
needed.
-/

public section

/-- Every test of the host backend. -/
def main : IO Unit := do
  NumLean.Tests.KernelLang.Host.run
  NumLean.Tests.KernelLang.Host.runOps
  NumLean.Tests.KernelLang.Host.runRing
  NumLean.Tests.KernelLang.Host.runGemmTile
  NumLean.Tests.KernelLang.Host.runChunk
  NumLean.Tests.KernelLang.Host.runSelfGer
  NumLean.Tests.KernelLang.Host.runGemvMat
  unsafe NumLean.Tests.KernelLang.Host.runInPlace
  unsafe NumLean.Tests.KernelLang.Host.runSelfInPlace
