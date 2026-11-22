module

public import Tests.Kernel.Host.ScatterAdd

/-!
# The test program of the ordered scatter-add

`Tests/Kernel/Host/run.sh Tests.Kernel.Host.ScatterAddRun` builds and runs it: the tests of
`Tests/Kernel/Host/ScatterAdd.lean` (the compiled ordered scatter-add against NumLean's loop, bit for bit). They
are also run by the `main` of `Tests.lean`.
-/

public section

/-- The tests of the ordered scatter-add. -/
def main : IO Unit := NumLean.Tests.KernelLang.Host.ScatterAdd.run
