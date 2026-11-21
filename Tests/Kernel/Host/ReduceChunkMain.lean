module

public import Tests.Kernel.Host.ReduceChunk

/-!
# The test program of the reductions in the order of the host

`Tests/Kernel/Host/run.sh Tests.Kernel.Host.ReduceChunkMain` builds and runs it. The tests are compiled: a kernel
compiled with `@[kernel_extern]` cannot run in the interpreter. When `Tests/Kernel/Host/Main.lean` (or
`Tests.lean`) calls `runChunk`, this file is not needed.
-/

public section

/-- The tests of the reductions in the order of the host. -/
def main : IO Unit := NumLean.Tests.KernelLang.Host.runChunk
