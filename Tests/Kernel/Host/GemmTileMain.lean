module

public import Tests.Kernel.Host.GemmTile

/-!
# The test program of the matrix product by tiles on the host

`Tests/Kernel/Host/run.sh Tests.Kernel.Host.GemmTileMain` builds and runs it. When `Tests/Kernel/Host/Main.lean`
calls `NumLean.Tests.KernelLang.Host.runGemmTile`, this file is not needed.
-/

public section

/-- The tests of the matrix product by tiles on the host. -/
def main : IO Unit := NumLean.Tests.KernelLang.Host.runGemmTile
