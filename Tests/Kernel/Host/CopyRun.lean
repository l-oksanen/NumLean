module

public import Tests.Kernel.Host.Copy

/-!
# The test program of `copySlice` of the host

`Tests/Kernel/Host/run.sh Tests.Kernel.Host.CopyRun` builds and runs it: the tests of `Tests/Kernel/Host/Copy.lean`.
They are also run by the `main` of `Tests.lean`.
-/

public section

/-- The tests of `copySlice` of the host. -/
def main : IO Unit := NumLean.Tests.KernelLang.Host.Copy.run
