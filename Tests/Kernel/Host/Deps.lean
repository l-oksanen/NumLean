import Lean

/-!
# The modules an executable is linked from

`lake env lean --run Tests/Kernel/Host/Deps.lean M` prints the module `M` and every module it imports, directly
or not, one per line. `Tests/Kernel/Host/run.sh` links the test program of the host backend from their object
files. Not a module of the library and not imported by anything.
-/

open Lean

/-- Print the import closure of the module given as the argument. -/
def main (args : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let root := args.head!.toName
  let env ← importModules #[{ module := root }] {} (loadExts := false)
  for m in env.header.moduleNames do
    IO.println m
