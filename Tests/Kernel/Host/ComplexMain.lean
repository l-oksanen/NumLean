module

public import Tests.Kernel.Host.ComplexRun

/-!
# The test program of the compiled complex kernels

`Tests/Kernel/Host/run.sh Tests.Kernel.Host.ComplexMain` builds and runs it. The tests are compiled: a kernel
compiled with `@[kernel_extern]` cannot run in the interpreter.
-/

public section

/-- Every test of the compiled complex kernels. -/
def main : IO Unit := do
  NumLean.Tests.KernelLang.Host.runComplex
  NumLean.Tests.KernelLang.Host.runComplexAuto
  unsafe NumLean.Tests.KernelLang.Host.runComplexInPlace
