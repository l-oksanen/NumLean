/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public meta import Lean
public import NumLean.Kernel.Host.Jit.Launch
public meta import NumLean.Kernel.Host.Jit.Launch

/-!
# `@[jit_precompile …]`: the scalars at which the call sites of generic code are compiled with the package

`@[jit_precompile Float32, Float64 (d := 2, 3)]` on a declaration that is generic in the scalar: the `Tensor.ofFnK`
call sites of its body (and only those: a `Tensor.map` or `Tensor.zipWith` of generic code is the method of the
scalar's `TensorKernelOps`, which this attribute does not touch; at the host scalars its kernel is compiled by the
JIT at its first launch above the floor of the tuning keys `map`/`zip`) are compiled with the package at the
scalars listed (`@[kernel_extern]`), and at the values listed of the natural numbers named (a kernel that depends
on `d`); at the others their typed launches go to the JIT (`@[kernel_extern (jit := …)]`, `Kernel/Host/Jit/`). The attribute is applied before the body is elaborated (`applicationTime :=
.beforeElaboration`) and records the annotation under the name of the declaration (`annotations`); on a
declaration that exists already it is an error (it could have no effect). The call sites read the annotation of
the declaration being elaborated, or of a declaration whose name is a prefix of its name (`where` functions,
`let rec`): `annotation`.

**The linter** `linter.numlean.jitSites`: a warning at a call site of generic code that launches the kernel
language without precompiled code (`lint`). Off by default; on inside NumLean (the `leanOptions` of the library in
`lakefile.lean`), where every such call site is annotated or justified by a `set_option … false in`.

`addImplementedBy` declares the logical value of a call site and its compiled value (`implemented_by`), over the
free variables they mention. There are no theorems.
-/

public meta section

namespace NumLean.KernelLang.Host.Jit

open Lean Meta Elab Term

register_option linter.numlean.jitSites : Bool := {
  defValue := false
  descr := "warn at the call sites of code generic in the scalar that launch the kernel language without code \
    precompiled at the host scalars (`@[jit_precompile Float32, Float64]`)"
}

/-- **The annotations `@[jit_precompile …]`** by declaration: the scalars (`"Float32 Float64"`) and the dimensions
(`"d=2,3;e=1"`). -/
initialize annotations : SimplePersistentEnvExtension (Name × String × String) (NameMap (String × String)) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun m (n, a) => m.insert n a
    addImportedFn := fun _ => {} }

/-- The annotation of the declaration being elaborated: `@[jit_precompile …]` on it or on a declaration whose
name is a prefix of its name (a `where` function, a `let rec`); empty strings without one. -/
def annotation : TermElabM (String × String) := do
  let m := annotations.getState (← getEnv)
  let rec up (n : Name) : Option (String × String) :=
    match m.find? n with
    | some a => some a
    | none => match n with
      | .str p _ => up p
      | .num p _ => up p
      | .anonymous => none
  return ((← getDeclName?).bind (fun d => up (privateToUserName d))).getD ("", "")

/-- The precisions of the annotation, as the tags of `@[kernel_extern]` (`"32"`, `"64"`). -/
def scalarTags : TermElabM (List String) := do
  let s := (← annotation).1
  return (s.splitOn " ").filterMap fun w =>
    match w.trimAscii.toString with
    | "Float64" | "Float" => some "64"
    | "Float32" => some "32"
    | _ => none

/-- The values of the dimension `x` in the annotation. -/
def dimValues (x : Name) : TermElabM (List Nat) := do
  let s := (← annotation).2
  for part in s.splitOn ";" do
    match part.splitOn "=" with
    | [n, vs] =>
      if n.trimAscii.toString == x.toString then
        return (vs.splitOn ",").filterMap fun v => v.trimAscii.toString.toNat?
    | _ => pure ()
  return []

/-- **Warn at a call site without precompiled code**, when the linter `linter.numlean.jitSites` is on. -/
def lint (what : String) : TermElabM Unit := do
  if linter.numlean.jitSites.get (← getOptions) then
    let decl := match ← getDeclName? with
      | some d => m!" in `{privateToUserName d}`"
      | none => m!""
    logWarning m!"{what}{decl} launches the kernel language at a scalar that is a variable without code \
      precompiled at the host scalars: at `Float32` and `Float64` its first launch compiles it (the JIT). \
      Precompile it with `@[jit_precompile Float32, Float64]` on the declaration, or justify it with \
      `set_option linter.numlean.jitSites false in`"

/-- `@[jit_precompile Float32, Float64 (d := 2, 3)]`: see the module documentation. -/
syntax (name := jitPrecompileAttr) "jit_precompile " ident,+ (" (" ident " := " num,+ ")")* : attr

initialize registerBuiltinAttribute {
  name := `jitPrecompileAttr
  descr := "compile the call sites of the declaration with the package at these scalars and dimensions"
  applicationTime := .beforeElaboration
  add := fun decl stx _ => do
    if (← getEnv).contains decl then
      throwError "`@[jit_precompile]` on `{privateToUserName decl}`, which is elaborated already: the attribute is read while the \
        body is elaborated, so it must be written on the declaration itself"
    match stx with
    | `(attr| jit_precompile $ss,* $[($xs := $vss,*)]*) =>
      for s in ss.getElems do
        unless [`Float32, `Float64, `Float].contains s.getId do
          throwErrorAt s "`@[jit_precompile]`: the host scalars are `Float32` and `Float64`, not `{s.getId}`"
      let scalars := " ".intercalate (ss.getElems.map (·.getId.toString)).toList
      let dims := ";".intercalate ((xs.zip vss).map fun (x, vs) =>
        s!"{x.getId}=" ++ ",".intercalate (vs.getElems.map fun v => toString v.getNat).toList).toList
      modifyEnv fun env => annotations.addEntry env (privateToUserName decl, scalars, dims)
    | _ => throwUnsupportedSyntax
}

/-- `unsafeCast e : T`. -/
def castTo (T e : Lean.Expr) : MetaM Lean.Expr := mkAppOptM ``unsafeCast #[none, T, e]

/-- **The definitions `logic` (safe, with `implemented_by logic.impl`) and `logic.impl` (unsafe)** of the values
`logicV` and `implV` over the free variables they mention, and the application of `logic` to them. -/
def addImplementedBy (logic : Name) (logicV implV : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← inferType logicV
  let pair ← mkAppOptM ``PProd.mk #[ty, ty, logicV, implV]
  let pairTy ← mkAppM ``PProd #[ty, ty]
  let r ← Closure.mkValueTypeClosure pairTy pair (zetaDelta := true)
  let (lv, iv, t) ← lambdaTelescope r.value fun xs v => do
    let args := v.getAppArgs
    let a := args[args.size - 2]!
    let b := args[args.size - 1]!
    pure (← mkLambdaFVars xs a, ← mkLambdaFVars xs b, ← mkForallFVars xs (← inferType a))
  let implN := logic ++ `impl
  let implVal : DefinitionVal :=
    { name := implN, levelParams := r.levelParams.toList, type := t, value := iv
      hints := ReducibilityHints.«opaque», safety := DefinitionSafety.«unsafe» }
  withExporting do
    addDecl (Declaration.defnDecl implVal)
    compileDecls #[implN]
    let logicVal : DefinitionVal :=
      { name := logic, levelParams := r.levelParams.toList, type := t, value := lv
        hints := .regular 0, safety := .safe }
    addDecl (Declaration.defnDecl logicVal)
    match Compiler.implementedByAttr.setParam (← getEnv) logic implN with
    | .ok env => setEnv env
    | .error msg => throwError "jit: {msg}"
    compileDecls #[logic]
  return mkAppN (Lean.mkConst logic (r.levelArgs.toList)) r.exprArgs

end NumLean.KernelLang.Host.Jit
