module

public meta import Lean.Compiler.IR.CompilerM

/-! Meta helpers for the STensor IR checks: read the final IR of a declaration and assert that it
mentions, or does not mention, given needles. Used from `run_meta` in the style of
`Tests/ScalarCompareCompiler.lean`. -/

namespace NumLean.Tests.STensorIR

open Lean

/-- `s` contains `needle` as a substring. -/
public meta def containsStr (s needle : String) : Bool :=
  (s.splitOn needle).length > 1

/-- The final IR text of the declaration `decl`; fails if it has none. -/
public meta def irOf (decl : Name) : CoreM String := do
  let some d := IR.findEnvDecl (← getEnv) decl
    | throwError "no IR for {decl}"
  return toString (format d)

/-- The IR of `decl` together with the IR of every IR declaration of the current module whose name
contains the name of `decl`: the `_spec`, `_redArg` and `_lam_` copies the compiler emits, and the
`_boxed` wrappers if `boxed` is true. Fails if `decl` itself has no IR. -/
public meta def irOfFamily (decl : Name) (boxed := true) : CoreM String := do
  let env ← getEnv
  let main ← irOf decl
  let key := decl.toString
  let copies := (IR.getDecls env).reverse.filter fun d =>
    d.name != decl && containsStr d.name.toString key &&
      (boxed || !d.name.toString.endsWith "._boxed")
  return copies.foldl (init := main) fun acc d => acc ++ "\n" ++ toString (format d)

/-- Throws unless the IR of `decl` (its family if `family`, without `_boxed` wrappers unless
`boxed`) contains every needle. -/
public meta def assertIRHas (decl : Name) (needles : List String) (family := false)
    (boxed := true) : CoreM Unit := do
  let ir ← if family then irOfFamily decl boxed else irOf decl
  for s in needles do
    unless containsStr ir s do throwError "IR of {decl} lacks `{s}`:\n{ir}"

/-- Throws if the IR of `decl` (its family if `family`, without `_boxed` wrappers unless `boxed`)
contains one of the needles. -/
public meta def assertIRLacks (decl : Name) (needles : List String) (family := false)
    (boxed := true) : CoreM Unit := do
  let ir ← if family then irOfFamily decl boxed else irOf decl
  for s in needles do
    if containsStr ir s then throwError "IR of {decl} mentions `{s}`:\n{ir}"

end NumLean.Tests.STensorIR
