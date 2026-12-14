/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public meta import Lean

/-!
# Which declarations launch kernels, and `@[jit_unfold]`

`@[jit_precompile …]` (`Kernel/Host/Jit/Precompile.lean`) compiles the kernels that a declaration launches. It reads the
definition of the declaration and looks through the constants tagged

```lean
@[jit_unfold] def myRun (k : ElemKernel .real) … := … k.run …
```

down to the fields of `KernelOps`. The launches of NumLean (`Kernel.run`, `ElemKernel.run`, `Tensor.ofFnK`, …) and the
operations of `Kernel/Ops/` are tagged. On a method of a class (`KernelElem.run`) the tag says that the method of the
instance is looked through. A recursive definition is refused: its launches could not be read.

**Which declarations launch** is recorded for every module that imports this one (`launches`): the definitions that mention a
field of `KernelOps`, or a constant that launches, and are not precompiled themselves (`precompiled`). The record is made when the
module is written, from the definitions and not from the compiled code, so it needs no attribute, and a module of another
package can ask it. Types, proofs and instances in a definition are not read. An importing module sees the launches of a
helper also where it does not see the body.

What is not recorded: a launch behind the method of a class that is not tagged (the instance is recorded, not its use), and
one in a function known at run time only.
-/

public meta section

namespace NumLean.KernelLang.JitUnfold

open Lean

/-- The fields of `KernelOps` that launch a kernel. -/
def launchFields : List Name :=
  [`NumLean.KernelLang.KernelOps.launch, `NumLean.KernelLang.KernelOps.launchNew,
    `NumLean.KernelLang.KernelOps.launchPre, `NumLean.KernelLang.KernelOps.launchNewPre]

/-- The constants tagged `@[jit_unfold]`, and the call sites that `compile_ofFn` declares. -/
initialize unfoldExt : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun es => es.foldl (fun s e => e.foldl (·.insert ·) s) {} }

/-- The declarations whose kernels are compiled with a module, and the scalars for which they are. -/
initialize precompiledExt : SimplePersistentEnvExtension (Name × List Name) (NameMap (List Name)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, ss) => m.insert n (ss ++ (m.find? n).getD [])
    addImportedFn := fun es => es.foldl (fun m e => e.foldl (fun m (n, ss) => m.insert n (ss ++ (m.find? n).getD [])) m) {} }

/-- The constant `n` is looked through. -/
def isUnfolded (env : Environment) (n : Name) : Bool := (unfoldExt.getState env).contains n

/-- The scalars for which the kernels of `n` are compiled with a module. -/
def precompiled? (env : Environment) (n : Name) : Option (List Name) := (precompiledExt.getState env).find? n

/-- The state of a search: the answers for the constants of the module, and the terms that were read. -/
structure Search where
  /-- The answer by constant; `false` while the constant is read. -/
  known : NameMap Bool := {}
  /-- The terms read. -/
  seen : Std.HashSet Lean.Expr := {}

/-- Some constant that `e` applies satisfies `p`. Types of binders, proofs by a theorem and instances are not read. -/
partial def anyConst (env : Environment) (p : Name → StateM Search Bool) (e : Lean.Expr) : StateM Search Bool := do
  match e with
  | .lam _ _ b _ | .mdata _ b | .proj _ _ b => anyConst env p b
  | .letE _ _ v b _ => return (← anyConst env p v) || (← anyConst env p b)
  | .const n _ => p n
  | .app .. => do
    if (← get).seen.contains e then return false
    modify fun s => { s with seen := s.seen.insert e }
    let f := e.getAppFn
    if let .const n _ := f then
      if (env.findAsync? n).any (·.kind matches .thm) || Meta.isInstanceCore env n then return false
    if ← anyConst env p f then return true
    e.getAppArgs.anyM fun a => do
      if let .const n _ := a.getAppFn then
        if Meta.isInstanceCore env n then return false
      anyConst env p a
  | _ => return false

/-- The terms of the definition `n` that the search reads: its value, and that of the compiled code of a `partial` one. -/
def values (env : Environment) (n : Name) : List Lean.Expr :=
  let value (n : Name) : List Lean.Expr := match env.find? n with
    | some (.defnInfo d) => [d.value]
    | some (.opaqueInfo d) => [d.value]
    | _ => []
  value n ++ value (Compiler.mkUnsafeRecName n)

/-- The constant `n` is a method of a class that is looked through: which instance it calls is not known here. -/
def isMethod (env : Environment) (n : Name) : Bool := isUnfolded env n && env.isProjectionFn n

/-- The constant `n` launches kernels that are not precompiled; `imported` are those of the other modules. -/
partial def launchesM (env : Environment) (imported : NameSet) (n : Name) : StateM Search Bool := do
  if launchFields.contains n || isMethod env n then return true
  if (precompiled? env n).isSome then return false
  if (env.getModuleIdxFor? n).isSome then return imported.contains n
  if let some b := (← get).known.find? n then return b
  let seen := (← get).seen
  modify fun s => { s with known := s.known.insert n false }
  let b ← (values env n).anyM fun v => do
    -- most definitions mention no constant that launches, which is quicker to see than where they mention one
    unless ← v.getUsedConstants.anyM (launchesM env imported) do return false
    modify fun s => { s with seen := {} }
    anyConst env (launchesM env imported) v
  modify fun s => { s with known := s.known.insert n b, seen }
  return b

/-- **The constants that launch kernels which no module compiled**: every module writes its own, the state holds those of
the imports. -/
initialize launchExt : PersistentEnvExtension Name Name NameSet ←
  registerPersistentEnvExtension {
    mkInitial := pure {}
    addImportedFn := fun es => pure <| es.foldl (fun s e => e.foldl (·.insert ·) s) {}
    addEntryFn := fun s _ => s
    exportEntriesFnEx := fun env imported => .uniform <| StateT.run' (s := {}) (m := Id) do
      let names := env.constants.foldStage2 (fun (ns : Array Name) n c =>
        if c matches .defnInfo _ | .opaqueInfo _ then ns.push n else ns) #[]
      names.filterM (launchesM env imported) }

/-- **The constant `n` launches kernels that no module compiled.** -/
def launches (env : Environment) (n : Name) : Bool :=
  StateT.run' (s := {}) (m := Id) <| launchesM env (launchExt.getState env) n

/-- The definition `n` of this module launches such kernels itself: in its own text, in a function local to it, or through a
constant that is looked through. A call of another declaration that launches does not count. -/
def launchesItself (env : Environment) (n : Name) : Bool :=
  StateT.run' (s := {}) (m := Id) <| own n
where
  /-- The search through the constants local to `n`. -/
  own (m : Name) : StateM Search Bool := do
    let imported := launchExt.getState env
    let s ← get
    let mut found := false
    for v in values env m do
      set ({} : Search)
      found := found || (← anyConst env (through imported m) v)
    set s
    return found
  /-- A constant that `n` mentions. -/
  through (imported : NameSet) (m c : Name) : StateM Search Bool := do
    if c == m || c == Compiler.mkUnsafeRecName m then return false
    unless launchFields.contains c || isUnfolded env c || n.isPrefixOf c do return false
    launchesM env imported c

/-- **Fail when the definition of `n` cannot be read** for its launches: a recursive one (Lean keeps it as a recursor), one
without a body, or, for a constant of this module, one whose body its module does not expose. -/
def checkReadable (n : Name) : CoreM Unit := do
  let env ← getEnv
  if (← Meta.isRecursiveDefinition n) || env.contains (Compiler.mkUnsafeRecName n) then
    throwError "`{.ofConstName n}` is recursive, and its launches are not collected: make one step a definition of its own, \
      and give it the attribute"
  if env.isProjectionFn n then return
  let some c := env.find? n | throwError "unknown constant `{n}`"
  unless c.hasValue do throwError "`{.ofConstName n}` has no definition to read its launches from"

initialize registerBuiltinAttribute {
  name := `jit_unfold
  descr := "a helper that `@[jit_precompile]` looks through to find the launches of kernels"
  applicationTime := .afterTypeChecking
  add := fun n stx kind => do
    Attribute.Builtin.ensureNoArgs stx
    unless kind == .global do throwError "`@[jit_unfold]` is a global attribute"
    checkReadable n
    let env := (← getEnv).setExporting true
    unless env.isProjectionFn n || (env.find? (privateToUserName n)).all (·.hasValue) do
      throwError "the module does not expose the body of `{.ofConstName n}`, so no other module could look through it: add `@[expose]`"
    modifyEnv (unfoldExt.addEntry · n) }

end NumLean.KernelLang.JitUnfold
