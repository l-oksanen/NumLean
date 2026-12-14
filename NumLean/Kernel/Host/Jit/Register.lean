/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Host.Extern.Attr
public meta import NumLean.Kernel.Host.Extern.Attr

/-!
# Kernels compiled with a module, and registered when it is initialised

```lean
kernel_precompile k₁, k₂ at Float64, Float32                 -- closed kernels, for the default target
kernel_precompile k₁ at Float64 (target "avx2,fma")          -- and for wider vectors
```

compiles the text of a kernel (`Host.Jit.text k p t`) with the module, and puts the entry into the table of the JIT
(`Host.Jit.add`) under that text when the module is initialised. A launch does not change: it looks the text of its
kernel up in the table before the disk and the compiler (`Host.Jit.findEntry`), under every target that the CPU runs, the
widest first, also with `NUMLEAN_JIT=off`. The targets are those of `Host.Jit.targets`; any other is refused. So a
program whose kernels are registered needs no compiler where it runs. `Host.Jit.registerEntry` is the same for a kernel term and one precision, for a command that finds the kernels of a
declaration.

**What a module gets**, under a name `base`: the two pieces of the text as inline `extern`s, each in an exported function
of a name of its own (`base.body`, `base.entry`), the address of the entry (`base.addr`), and the constant
`base.registered`, whose evaluation is the registration.

**Trusted**, next to what the JIT trusts: the functions of the module are the functions of the text. The pieces are the
same strings (`Host.bodyText`, `Host.Jit.entryPiece`) compiled with the flags of the package in the place of
`Host.Jit.flags` (the guards of the text refuse the flags that change its arithmetic); what differs is the prelude
(`lean.h` in the place of `Host.Jit.prelude`) and the name of the function of the body. The elementary functions are called
through the same pointers of the process as in a library of the JIT (`Host.Jit.withProcessFns`), so that the C compiler cannot
compute one of a constant itself, with other bits (`Tests/Kernel/Host/JitRegister.lean`, `caseElementary`).

**Everything that has or takes an address is `unsafe`**: the functions of the module, the address, and the
registration. No safe declaration can fill the table (`Tests/Kernel/Host/JitAttacks.lean`): an address under the text of
a kernel that is not its code would run in every launch of that kernel, and neither the kernel of Lean nor
`#print axioms` would show it.

**Native code only.** The registration is an `unsafe` constant without arguments, not an `[init]` declaration. The
initializer of a compiled module evaluates such a constant; the interpreter evaluates it when it is used, and nothing
uses it. So a module without native code (in the editor, and under `lake env lean`) registers nothing and runs nothing:
asking the interpreter for the address of a C function would end the process. Its launches are resolved as without the
registration.

**Equal texts.** A text that the module or an import registered is not compiled again (`registered`). Two modules that
do not import each other may both compile it; the first one initialised serves the launches.
-/

@[expose] public section

namespace NumLean.KernelLang.Host.Jit

/-- **Register the entry at the address `entry` for the text `txt`**, of the hash `key`, at the target `t`. The value has
no meaning: a module has an `unsafe` constant defined as a call of it, whose evaluation when the module is initialised is
the registration. `unsafe` as `Host.Jit.add`: the address must be that of the entry of the text. -/
@[noinline, never_extract] unsafe def registerText (key t txt : String) (entry : USize) : UInt8 :=
  unsafeBaseIO (do add (tableKey key t) txt entry; pure 1)

/-- **The body `c` with its elementary functions called as the JIT calls them**: through the pointers that the process gives
(`numlean_jit_fn`, `c/numlean_jit.c`, the table that `loadChecked` hands to a library), which are locals of the names that the
prelude of the text has. The C compiler does not know what they point to. With the built-ins themselves it computes a call with
a constant argument, and not as the C library does: clang rounds the `cos` of double precision for `__builtin_cosf(0.85f)`,
which is not `cosf(0.85f)`. The macros are spelled with the digraph `%:` of `#`, the placeholder of an inline `extern`. -/
def withProcessFns (c : String) : String :=
  let used := (fnNames.zipIdx.drop 1).filter fun ((b, _, _), _) => (c.splitOn (b ++ "(")).length > 1
  if used.isEmpty then c else
  "({\nextern void* numlean_jit_fn(size_t);\n" ++
  String.join (used.map fun ((b, v, ty), i) =>
    s!"{ptrDecl ty v} = ({ty})numlean_jit_fn({i});\n%:define {b}(...) {v}(__VA_ARGS__)\n") ++
  c ++ ";\n" ++ String.join (used.map fun ((b, _, _), _) => s!"%:undef {b}\n") ++ "})"

/-- What a module that compiles the text of `k` at `p` for `t` needs, each piece made once: the text, its body
(`withProcessFns`), its entry for a body of the C name `sym`, and the reasons why the kernel has no text (empty: it has one). -/
@[noinline] def pieces (k : Kernel) (p : Prec) (t sym : String) : List String :=
  let body := bodyText k p .i64
  let pl := Plan.of k
  [textOf body (entryPiece k pl p bodyName) t, withProcessFns body, entryPiece k pl p sym, "; ".intercalate (textIssues k)]

end NumLean.KernelLang.Host.Jit

public meta section

namespace NumLean.KernelLang.Host.Jit

open Lean Meta Elab Command
open NumLean.KernelLang.Host.Attr

/-- The keys of the texts that the modules registered (`tableKey`). -/
initialize registered : SimplePersistentEnvExtension String (Std.HashSet String) ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun s k => s.insert k
    addImportedFn := fun es => es.foldl (fun s e => e.foldl (·.insert ·) s) {} }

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

/-- **Compile the closed kernel `k` at `p` for the target `t` with the module**, under the name `base`, and register it
(see the module documentation). Nothing when the module or an import registered the text. Returns whether it was
added. -/
def registerEntry (base : Name) (k : Lean.Expr) (p : PrecInfo) (t : String := "") : MetaM Bool := do
  if k.hasFVar || k.hasMVar then throwError "kernel_precompile: the kernel is not closed:{indentExpr k}"
  unless targets.contains t do
    let known := ", ".intercalate ((targets.filter fun t => !t.isEmpty).map fun t => s!"`{t}`")
    throwError "kernel_precompile: no launch looks for the target `{t}`; the targets are {known}, and the default one without `(target …)`"
  let bodyN := base ++ `body
  let entryN := base ++ `entry
  let bodySym := "numlean_jb_" ++ bodyN.mangle ""
  let entrySym := "numlean_je_" ++ entryN.mangle ""
  let [txt, bodyC, entryC, issues] ← evalAs (List String)
      (mkApp4 (Lean.mkConst ``pieces) k (Lean.mkConst p.prec) (toExpr t) (toExpr bodySym))
    | throwError "kernel_precompile: internal error"
  unless issues.isEmpty do throwError "kernel_precompile: the kernel{indentExpr k}\nhas no C: {issues}"
  let key := hashText txt
  let tk := tableKey key t
  if (registered.getState (← getEnv)).contains tk then return false
  let us := Lean.mkConst ``USize
  let words (r : Lean.Expr) : Lean.Expr := mkForall `a .default us (mkForall `b .default us (mkForall `c .default us r))
  let lam (b : Lean.Expr) : Lean.Expr := mkLambda `a .default us (mkLambda `b .default us (mkLambda `c .default us b))
  let bodyTy := words (Lean.mkConst ``UInt8)
  withExporting do
    let pragma (n : Name) (s : String) : MetaM Unit := do
      addExtern (n ++ `raw) bodyTy (lam (toExpr (0 : UInt8))) s "A pragma of the C compiler."
      addWrapper n (n ++ `raw) bodyTy "A pragma of the C compiler."
    unless t.isEmpty do pragma (base ++ `push) (pushTarget t)
    addUnsafeExtern (bodyN ++ `raw) bodyTy (lam (toExpr (0 : UInt8))) bodyC "The text of the body of a kernel."
    addUnsafeFunction bodyN (bodyN ++ `raw) bodyTy bodySym "The body of a kernel."
    unless t.isEmpty do pragma (base ++ `pop) popTarget
    addUnsafeExtern (entryN ++ `raw) (words us) (lam (toExpr (0 : USize))) entryC "The text of the entry of a kernel."
    addUnsafeFunction entryN (entryN ++ `raw) (words us) entrySym "The entry of a kernel."
    let unit := Lean.mkConst ``Unit
    addUnsafeExtern (base ++ `addr) (mkForall `u .default unit us) (mkLambda `u .default unit (toExpr (0 : USize)))
      s!"(\{ extern size_t {entrySym}(size_t, size_t, size_t); (size_t)&{entrySym}; })" "The address of the entry."
    let regV := mkAppN (Lean.mkConst ``registerText)
      #[toExpr key, toExpr t, toExpr txt, mkApp (Lean.mkConst (base ++ `addr)) (Lean.mkConst ``Unit.unit)]
    let regN := base ++ `registered
    addAndCompile (.defnDecl (mkDefinitionValEx regN [] (Lean.mkConst ``UInt8) regV .opaque .unsafe [regN]))
    addDocStringCore regN "The registration of the entry of a kernel (`Host.Jit.registerText`)."
  modifyEnv fun env => registered.addEntry env tk
  return true

/-- The precision of the name of a host scalar. -/
def precInfoOf (s : Syntax) : MetaM PrecInfo :=
  match s.getId with
  | `Float32 => pure ⟨``Prec.f32, ``Float32, "32"⟩
  | `Float64 | `Float => pure ⟨``Prec.f64, ``Float64, "64"⟩
  | n => throwErrorAt s "kernel_precompile: the host scalars are `Float32` and `Float64`, not `{n}`"

/-- A kernel term as a term of type `Kernel`: a per-element or a store kernel by its `toKernel`. -/
def asKernel (e : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnfR (← inferType e)
  if ty.isConstOf ``Kernel then return e
  else if ty.isAppOf ``ElemKernel then mkAppM ``ElemKernel.toKernel #[e]
  else if ty.isAppOf ``StoreKernel then mkAppM ``StoreKernel.toKernel #[e]
  else throwError "kernel_precompile: not a kernel:{indentExpr e}"

/-- **`kernel_precompile k₁, … at Float64, … (target "avx2,fma")`**: compile the closed kernels (a `Kernel`, an
`ElemKernel` or a `StoreKernel`) with the module at the host scalars, for the default target or the given one, and
register them when the module is initialised: their launches need no compiler where the program runs. -/
syntax (name := kernelPrecompile) "kernel_precompile " term,+ " at " ident,+ (" (" &"target" str ")")? : command

elab_rules : command
  | `(kernel_precompile $ks,* at $ss,* $[(target $t)]?) => liftTermElabM do
    for kS in ks.getElems do
      let e ← Term.elabTerm kS none
      Term.synthesizeSyntheticMVarsNoPostponing
      let e ← asKernel (← instantiateMVars e)
      for s in ss.getElems do
        let p ← precInfoOf s
        -- a name of the module: the namespace may be that of another module
        let n := (registered.getEntries (← getEnv)).length
        let base := (← getCurrNamespace) ++ (← getMainModule) ++ Name.mkSimple s!"jitEntry_{n + 1}"
        unless ← registerEntry base e p ((t.map (·.getString)).getD "") do
          logInfo m!"kernel_precompile: `{kS}` at {p.real} is registered already"

end NumLean.KernelLang.Host.Jit
