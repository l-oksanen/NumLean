/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Benchmarks.Kernel.Host.LaunchProto.Launch
public meta import Benchmarks.Kernel.Host.LaunchProto.Launch
public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr

/-!
# The entry of a kernel compiled with a module, and registered when the module is initialised

Prototype (`docs/design/kernel-launch.md`). `registerEntry base k p t` adds to the module the two pieces of the text
`Entry.text k p t` (`LaunchProto/Text.lean`) as inline `extern`s, each in an exported function, and a
constant whose evaluation puts the address of the entry into the table of the JIT (`Host.Jit.add`) under that text. The launch
does not change: it looks its text up in the table (`resolveEntry`) and finds the address.

**Trusted**, next to what the JIT trusts: the functions of the module are the functions of the text. The pieces are the
same strings; what differs is the prelude (`lean.h` and the functions of the C library in the place of the pointers
of `Host.Jit.prelude`) and the name of the function of the body, which is unique to the declaration.

**Everything that has or takes an address is `unsafe`**: the functions of the module, the address of the entry, and
the registration. Nothing that safe code can call fills the table.

**Native code only.** The registration is an `unsafe` constant without arguments (`base.registered : UInt8`), not an
`[init]` declaration. The initializer of a compiled module evaluates such a constant; the interpreter evaluates it when
it is used, and nothing uses it. So a module without native code (always in the editor, and under `lake env lean`) registers
nothing and runs nothing: asking the interpreter for the address of a C function would end the process.

**The launches of a declaration** (`launch_precompile … in decl`): the declaration at a scalar, the listed values of its
parameters and variables for the rest, read through the constants tagged by `launch_constants` down to the fields of
`KernelOps`; the kernel of each launch must then be closed. The definitions are read, not the compiled code: what
`@[csimp]` and `implemented_by` put in their place launches an equal kernel, whose text is the same.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto

open NumLean.KernelLang NumLean.KernelLang.Host

/-- **Register the entry at the address `b` for the text `txt` at the target `t`.** The value has no meaning: a module
has an `unsafe` constant defined as a call of it, whose evaluation when the module is initialised is the registration.
`unsafe` as `Host.Jit.add`: safe code could otherwise put any address into the table under the text of a kernel. -/
@[noinline, never_extract] unsafe def registerText (key t txt : String) (b : USize) : UInt8 :=
  unsafeBaseIO (do Jit.add (Jit.tableKey key t) txt b; pure 1)

end NumLean.Benchmarks.Host.LaunchProto

public meta section

namespace NumLean.Benchmarks.Host.LaunchProto

open Lean Meta Elab Command
open NumLean.KernelLang NumLean.KernelLang.Host NumLean.KernelLang.Host.Attr

/-- The texts a module registered, so that no module compiles a text that an import has. -/
initialize registered : SimplePersistentEnvExtension String (Std.HashSet String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s k => s.insert k
    addImportedFn := fun es => es.foldl (fun s e => e.foldl (·.insert ·) s) {} }

register_option launchProto.time : Bool := { defValue := false, descr := "report the time of every registration" }

/-- `Attr.addExtern`, as an `unsafe` constant: C that reads and writes at the addresses it is given. -/
def addUnsafeExtern (name : Name) (type value : Lean.Expr) (text doc : String) : MetaM Unit := do
  addDecl (.opaqueDecl { name, levelParams := [], type, value, isUnsafe := true, all := [name] })
  addDocStringCore name doc
  setEnv (← ofExcept (externAttr.setParam (← getEnv) name { entries := [.inline `c text] }))
  compileDecls #[name]

/-- `Attr.addBodyWrapper`, as an `unsafe` definition: `raw` as the C function `sym` of the module. -/
def addUnsafeFunction (name raw : Name) (type : Lean.Expr) (sym doc : String) : MetaM Unit := do
  let value ← forallTelescope type fun xs _ => mkLambdaFVars xs (mkAppN (Lean.mkConst raw) xs)
  addDecl (.defnDecl (mkDefinitionValEx name [] type value .opaque .unsafe [name]))
  addDocStringCore name doc
  setEnv (← ofExcept (Compiler.setInlineAttribute (← getEnv) name .noinline))
  setEnv (← ofExcept (exportAttr.setParam (← getEnv) name (Name.mkSimple sym)))
  compileDecls #[name]

/-- **Add the entry of `k` at `p` for the target `t` to the module**, under the name `base`, and its registration.
Nothing when the module or an import registered the text. Returns whether it was added. -/
def registerEntry (base : Name) (k : Lean.Expr) (p : PrecInfo) (t : String := "") : MetaM Bool := do
  let bodyN := base ++ `body
  let entryN := base ++ `entry
  let bodySym := "numlean_mb_" ++ bodyN.mangle ""
  let entrySym := "numlean_me_" ++ entryN.mangle ""
  let t0 ← IO.monoNanosNow
  let [txt, bodyC, entryC, issues] ← evalAs (List String)
      (mkApp4 (Lean.mkConst ``Entry.pieces) k (Lean.mkConst p.prec) (toExpr t) (toExpr bodySym))
    | throwError "entry_precompile: internal error"
  unless issues.isEmpty do throwError "entry_precompile: {k}: {issues}"
  let t1 ← IO.monoNanosNow
  let key := Jit.hashText txt
  let tk := Jit.tableKey key t
  if (registered.getState (← getEnv)).contains tk then return false
  let us := Lean.mkConst ``USize
  let words (r : Lean.Expr) : Lean.Expr := mkForall `a .default us (mkForall `b .default us (mkForall `c .default us r))
  let bodyTy := words (Lean.mkConst ``UInt8)
  let lam (b : Lean.Expr) : Lean.Expr := mkLambda `a .default us (mkLambda `b .default us (mkLambda `c .default us b))
  let zero8 := lam (toExpr (0 : UInt8))
  let zeroS := lam (toExpr (0 : USize))
  withExporting do
    let pragma (n : Name) (s : String) : MetaM Unit := do
      addExtern (n ++ `raw) bodyTy zero8 s "A pragma of the C compiler."
      addWrapper n (n ++ `raw) bodyTy "A pragma of the C compiler."
    unless t.isEmpty do pragma (base ++ `push) (pushTarget t)
    addUnsafeExtern (bodyN ++ `raw) bodyTy zero8 bodyC "The text of the body of a kernel."
    addUnsafeFunction bodyN (bodyN ++ `raw) bodyTy bodySym "The body of a kernel."
    unless t.isEmpty do pragma (base ++ `pop) popTarget
    addUnsafeExtern (entryN ++ `raw) (words us) zeroS entryC "The text of the entry of a kernel."
    addUnsafeFunction entryN (entryN ++ `raw) (words us) entrySym "The entry of a kernel."
    let unitTo := mkForall `u .default (Lean.mkConst ``Unit) us
    addUnsafeExtern (base ++ `addr) unitTo (mkLambda `u .default (Lean.mkConst ``Unit) (toExpr (0 : USize)))
      s!"(\{ extern size_t {entrySym}(size_t, size_t, size_t); (size_t)&{entrySym}; })" "The address of the entry."
    let regV := mkAppN (Lean.mkConst ``registerText)
      #[toExpr key, toExpr t, toExpr txt, mkApp (Lean.mkConst (base ++ `addr)) (Lean.mkConst ``Unit.unit)]
    let regN := base ++ `registered
    addAndCompile (.defnDecl (mkDefinitionValEx regN [] (Lean.mkConst ``UInt8) regV .opaque .unsafe [regN]))
  modifyEnv fun env => registered.addEntry env tk
  let t2 ← IO.monoNanosNow
  if launchProto.time.get (← getOptions) then
    logInfo m!"`{base}` at {p.real} {t}: the text {(t1 - t0) / 1000} µs, the declarations {(t2 - t1) / 1000} µs, {txt.length} bytes"
  return true

/-- The precision of a scalar name. -/
def precOfName (s : Syntax) : MetaM PrecInfo :=
  match s.getId with
  | `Float32 => pure ⟨``KernelLang.Prec.f32, ``Float32, "32"⟩
  | `Float64 | `Float => pure ⟨``KernelLang.Prec.f64, ``Float64, "64"⟩
  | n => throwErrorAt s "the host scalars are `Float32` and `Float64`, not `{n}`"

/-- `entry_precompile k₁, … at Float64, … (target "avx2,fma")?`: the entries of closed kernels. -/
syntax (name := entryPrecompile) "entry_precompile " term,+ " at " ident,+ (" target " str)? : command

elab_rules : command
  | `(entry_precompile $ks,* at $ss,* $[target $t]?) => liftTermElabM do
    for kS in ks.getElems do
      let e ← Term.elabTermEnsuringType kS (some (Lean.mkConst ``Kernel))
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← instantiateMVars e
      for s in ss.getElems do
        let p ← precOfName s
        let n := (registered.getEntries (← getEnv)).length
        let base := (← getCurrNamespace) ++ Name.mkSimple s!"entry_{n + 1}"
        unless ← registerEntry base e p ((t.map (·.getString)).getD "") do
          logInfo m!"{e} at {p.real}: registered before"

/-! ### The launches of a declaration -/

/-- The constants that the collection unfolds: those whose definition is a launch. -/
initialize launchConsts : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s n => s.insert n
    addImportedFn := fun es => es.foldl (fun s e => e.foldl (·.insert ·) s) {} }

/-- Fail when `n` is recursive: the collector does not read its definition, and would miss its launches. -/
def checkNotRecursive (n : Name) : CoreM Unit := do
  if ← isRecursiveDefinition n then
    throwError "`{n}` is recursive, and its launches are not collected: make one step a definition of its own, and give it the attribute"

/-- `launch_constants c₁ c₂ …`: the collection of launches unfolds these constants. -/
elab "launch_constants " cs:ident+ : command => liftCoreM do
  for c in cs do
    let n ← realizeGlobalConstNoOverloadWithInfo c
    checkNotRecursive n
    modifyEnv fun env => launchConsts.addEntry env n

/-- The fields of `KernelOps` that launch a kernel. -/
def launchFields : List Name := [``KernelOps.launch, ``KernelOps.launchNew, ``KernelOps.launchPre, ``KernelOps.launchNewPre]

/-- The position of the kernel among the arguments of a field of `KernelOps`: after the instance. -/
def kernelArg : MetaM Nat := do
  return (← getConstInfo ``KernelOps.launch).type.getForallBinderNames.idxOf `k

/-- **The kernels that `e` launches**: `e` is read through the tagged constants (`launchConsts`), which are unfolded,
down to the fields of `KernelOps`. A launch inside a constant that is not tagged is not seen, and nothing says so. -/
partial def collectLaunches (pos : Nat) (tags : NameSet) (e : Lean.Expr) : StateRefT (Array Lean.Expr × ExprSet) MetaM Unit := do
  if (← get).2.contains e then return
  modify fun (ks, seen) => (ks, seen.insert e)
  match e with
  | .lam n t b bi => withLocalDecl n bi t fun x => collectLaunches pos tags (b.instantiate1 x)
  | .forallE .. | .sort .. | .lit .. | .fvar .. | .mvar .. | .bvar .. => return
  | .letE _ _ v b _ => do collectLaunches pos tags (b.instantiate1 v)
  | .mdata _ b => collectLaunches pos tags b
  | .proj _ _ b => collectLaunches pos tags b
  | .const .. | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs
    if f.isLambda then
      collectLaunches pos tags e.headBeta
    else
      if let .const n us := f then
        if launchFields.contains n && pos < args.size then
          modify fun (ks, seen) => (ks.push args[pos]!, seen)
          -- the other arguments launch too: an input tensor may be the result of a launch
          for a in args.eraseIdx! pos do visit a
          return
        if tags.contains n then
          -- a method of a class (`KernelElem.run`): the method of the instance
          if (← getProjectionFnInfo? n).isSome then
            if let some e' ← withTransparency .instances (unfoldDefinition? e) then
              collectLaunches pos tags e'
              return
          if let some ci := (← getEnv).find? n then
            if let some v := ci.value? then
              collectLaunches pos tags ((v.instantiateLevelParams ci.levelParams us).beta args)
              return
      else collectLaunches pos tags f
      for a in args do visit a
where
  /-- An argument; types, instances and proofs launch nothing. -/
  visit (a : Lean.Expr) : StateRefT (Array Lean.Expr × ExprSet) MetaM Unit := do
    let ty ← inferType a
    unless ty.isSort || (← isProp ty) || (← isClass? ty).isSome do collectLaunches pos tags a

/-- The run-time numbers of an open kernel term: its maximal open subterms of type `Nat`, and the open variables
outside them. -/
partial def openParts (e : Lean.Expr) : StateRefT (Array Lean.Expr × Array Lean.Expr) MetaM Unit := do
  if !e.hasFVar then return
  if e.isFVar || e.isApp then
    let ty ← whnfR (← inferType e)
    if ty.isConstOf ``Nat then
      unless (← get).1.contains e do modify fun (a, b) => (a.push e, b)
      return
  if e.isFVar then modify fun (a, b) => (a, b.push e); return
  if e.isApp then
    for a in e.getAppArgs do
      unless (← isProof a) do openParts a

/-- The kernel term as a closed term of type `Kernel`: a family of per-element or store kernels by its `toKernel`. -/
def asKernel (e : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnfR (← inferType e)
  if ty.isAppOf ``ElemKernel then mkAppM ``ElemKernel.toKernel #[e]
  else if ty.isAppOf ``StoreKernel then mkAppM ``StoreKernel.toKernel #[e]
  else return e

/-- Run `x` on the declaration `n` applied to the scalar `R` (the type argument of its first class), the listed values
`vals` of its parameters, the instances found at them, and variables for the rest. -/
partial def withApplied {α : Type} (n : Name) (R : Lean.Expr) (vals : List (Name × Lean.Expr)) (x : Lean.Expr → MetaM α) :
    MetaM α := do
  let ci ← getConstInfo n
  let us ← ci.levelParams.mapM fun _ => mkFreshLevelMVar
  let (ms, bis, _) ← forallMetaTelescope (ci.type.instantiateLevelParams ci.levelParams us)
  let names := ci.type.getForallBinderNames.toArray
  -- the scalar: the first argument of the first instance of a class with one
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit then
      let args := (← instantiateMVars (← inferType m)).getAppArgs
      if let some a := args.find? (·.isMVar) then
        if (← whnf (← inferType a)) == mkSort 1 then
          let _ ← isDefEq a R
          break
  for (x, v) in vals do
    match names.idxOf? x with
    | some i =>
      unless ← isDefEq (← inferType ms[i]!) (← inferType v) do
        throwError "`{x}` of `{n}` has the type{indentExpr (← inferType ms[i]!)}\nand the value{indentExpr v}\nhas not"
      unless ← isDefEq ms[i]! v do throwError "`{x} := {v}` does not fit `{n}`"
    | none => throwError "`{n}` has no parameter `{x}`; its parameters are {names.toList}"
  for (m, bi) in ms.zip bis do
    if bi.isInstImplicit then
      let ty ← instantiateMVars (← inferType m)
      let some inst ← synthInstance? ty | throwError "no instance of{indentExpr ty}\nfor `{n}`"
      let _ ← isDefEq m inst
  let rec go (i : Nat) : MetaM α := do
    if h : i < ms.size then
      let m ← instantiateMVars ms[i]
      if m.isMVar then
        withLocalDecl (names.getD i `x) (bis.getD i .default) (← instantiateMVars (← inferType m)) fun v => do
          m.mvarId!.assign v
          go (i + 1)
      else go (i + 1)
    else x (← instantiateMVars (mkAppN (mkConst n us) ms))
  go 0

/-- **The closed kernels of the declaration `n`** at the scalar `R` with the values `vals`, the run-time numbers of a
kernel replaced by the values `holes`: the kernel itself for a family of kernels, else the kernels it launches. -/
def kernelsOf (n : Name) (R : Lean.Expr) (vals : List (Name × Lean.Expr)) (holes : List Nat) : MetaM (Array Lean.Expr) :=
  withApplied n R vals fun e => do
    let ty ← whnfR (← inferType e)
    let isFamily := ty.isConstOf ``Kernel || ty.isAppOf ``ElemKernel || ty.isAppOf ``StoreKernel
    let ks ← if isFamily then pure #[e] else do
      checkNotRecursive n
      let some e' ← unfoldDefinition? e | throwError "`{n}` has no definition"
      let ((), ks, _) ← (collectLaunches (← kernelArg) (launchConsts.getState (← getEnv)) e').run (#[], {})
      pure ks
    if ks.isEmpty then
      throwError "`{n}` launches no kernel: no call of a field of `KernelOps` is reached through the constants that are unfolded"
    let mut out := #[]
    for k in ks do
      -- the kernel object that is launched is equal to the kernel (`Kernel.built`)
      let k ← asKernel (← whnfR (← instantiateMVars k))
      if !k.hasFVar then
        unless out.contains k do out := out.push k
      else
        let ((), nats, vars) ← (openParts k).run (#[], #[])
        let listable ← vars.filterM fun x => do
          return !(← whnfR (← inferType x)).isSort && (← getFunInfo e.getAppFn).getArity != 0 && e.getAppArgs.contains x
        if !vars.isEmpty && listable.size == vars.size && isFamily then
          let hint := ", ".intercalate (← vars.toList.mapM fun p => do return s!"({(← p.fvarId!.getUserName)} := …)")
          throwError "`{n}` is a family of kernels with the open parameters {vars.toList}: list the values to compile, {hint}"
        unless vars.isEmpty do
          throwError "`{n}` launches the kernel{indentExpr k}\nwhich depends on {vars.toList}: no code for it can be compiled with a module"
        let params := nats.filter (·.isFVar)
        unless params.isEmpty do
          let hint := ", ".intercalate (← params.toList.mapM fun p => do return s!"({(← p.fvarId!.getUserName)} := …)")
          throwError "`{n}` launches the kernel{indentExpr k}\nwhich depends on {params.toList}: list the values to compile, {hint}"
        if holes.isEmpty then
          throwError "`{n}` launches the kernel{indentExpr k}\nwhich depends on the run-time number{indentExpr nats[0]!}\nlist the values to compile, (_ := …), or give the attribute to the family of the kernel"
        if nats.size > 1 then throwError "`{n}`: the kernel{indentExpr k}\ndepends on {nats.size} run-time numbers: give the attribute to its family"
        for v in holes do
          let k' := k.replace fun t => if t == nats[0]! then some (mkNatLit v) else none
          if k'.hasFVar then throwError "`{n}`: internal error: the kernel stays open{indentExpr k'}"
          unless out.contains k' do out := out.push k'
    return out

/-- All choices of one value per parameter. -/
def choices {α β : Type} : List (α × List β) → List (List (α × β))
  | [] => [[]]
  | (x, vs) :: r => vs.flatMap fun v => (choices r).map ((x, v) :: ·)

/-- A list of values of a parameter, `_` for the run-time number of a kernel. -/
syntax launchVals := " (" (ident <|> hole) " := " term,+ ")"

/-- **`launch_precompile Float64, Float32 (d := 2, 3) (_ := 1, 2) in decl`**: the entries of the kernels that `decl`
launches, at the scalars, for every choice of the listed values. The prototype of
`attribute [jit_precompile …] decl`. -/
syntax (name := launchPrecompile) "launch_precompile " ident,+ launchVals* " in " ident : command

elab_rules : command
  | `(launch_precompile $ss,* $[$vs:launchVals]* in $d) => liftTermElabM do
    let n ← realizeGlobalConstNoOverloadWithInfo d
    let ci ← getConstInfo n
    let t0 ← IO.monoNanosNow
    let mut lists : List (Name × List Lean.Expr) := []
    let mut holes : List Nat := []
    for v in vs do
      match v with
      | `(launchVals| ($x:ident := $ts,*)) =>
        let es ← ts.getElems.toList.mapM fun t => do
          -- the type of the parameter, when it depends on no other
          let ty ← forallTelescope ci.type fun xs _ => do
            match ← xs.findM? fun y => return (← y.fvarId!.getUserName) == x.getId with
            | some y => let ty ← inferType y; return if ty.hasFVar then none else some ty
            | none => throwErrorAt x "`{n}` has no parameter `{x.getId}`"
          let e ← Term.elabTermEnsuringType t ty
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars e
        lists := lists ++ [(x.getId, es)]
      | `(launchVals| ($_:hole := $ts,*)) =>
        holes := ← ts.getElems.toList.mapM fun t => match t.raw.isNatLit? with
          | some v => pure v
          | none => throwErrorAt t "a run-time number of a kernel: numbers only"
      | _ => throwUnsupportedSyntax
    let mut count : Nat := 0
    let mut before : Nat := 0
    let mut collect : Nat := 0
    for s in ss.getElems do
      let p ← precOfName s
      for vals in choices lists do
        let t ← IO.monoNanosNow
        let ks ← kernelsOf n (Lean.mkConst p.real) vals holes
        collect := collect + ((← IO.monoNanosNow) - t)
        for k in ks do
          let i := (registered.getEntries (← getEnv)).length
          let base := (← getCurrNamespace) ++ n.componentsRev.headD `decl ++ Name.mkSimple s!"entry_{i + 1}"
          if ← registerEntry base k p then count := count + 1 else before := before + 1
    let t1 ← IO.monoNanosNow
    if launchProto.time.get (← getOptions) then
      logInfo m!"`{n}`: {count} kernels added, {before} registered before; {(t1 - t0) / 1000} µs, of which the collection {collect / 1000} µs"

end NumLean.Benchmarks.Host.LaunchProto
