module

public import Tests.Kernel.Host.Map

/-!
# The test program of the compiled kernels of element-wise maps

`Tests/Kernel/Host/run.sh Tests.Kernel.Host.MapRun` builds and runs it: the tests of `Tests/Kernel/Host/Map.lean`.
They are also run by the `main` of `Tests.lean`.
-/

public section

/-- The tests of the compiled kernels of element-wise maps. -/
def main : IO Unit := NumLean.Tests.KernelLang.Host.MapK.run
