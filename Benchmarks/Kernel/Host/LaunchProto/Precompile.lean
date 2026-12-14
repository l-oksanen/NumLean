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
`Entry.text k p t` (`LaunchProto/Text.lean`) as inline `extern`s, each in an exported function, and an `[init]`
declaration that puts the address of the entry into the table of the JIT (`Host.Jit.add`) under that text. The launch
does not change: it looks its text up in the table (`resolveEntry`) and finds the address.

**Trusted**, next to what the JIT trusts: the functions of the module are the functions of the text. The pieces are the
same strings; what differs is the prelude (`lean.h` and the functions of the C library in the place of the pointers
of `Host.Jit.prelude`) and the name of the function of the body, which is unique to the declaration.

**Native code only.** Lean runs the `[init]` declarations of an imported module that has no native code with the
interpreter (always in the editor), where the address of an exported function does not exist and asking for it ends
the process. `registerNative` first looks at the closure of a function of the module: a native one has no captured
argument, the one of the interpreter has.
-/

@[expose] public section

namespace NumLean.Benchmarks.Host.LaunchProto

open NumLean.KernelLang NumLean.KernelLang.Host

/-- The closure is that of a native function (and not of the interpreter). -/
@[extern c inline "((uint8_t)(!lean_is_scalar(#1) && lean_is_closure(#1) && lean_closure_num_fixed(#1) == 0))"]
opaque isNativeRaw (f : @& (USize → USize → USize → UInt8)) : Bool

/-- `Host.Jit.add`. -/
@[noinline] unsafe def addTextImpl (key txt : String) (b : USize) : BaseIO Unit := Jit.add key txt b

/-- Put an address into the table of the JIT under its text. -/
@[implemented_by addTextImpl] opaque addText (key txt : String) (b : USize) : BaseIO Unit

/-- **Register the entry `addr ()` for the text `txt` at the target `t`**, when the module has native code (`body` is a
function of the module). -/
@[noinline] def registerNative (key t txt : String) (body : USize → USize → USize → UInt8) (addr : Unit → USize) :
    BaseIO Unit :=
  if isNativeRaw body then addText (Jit.tableKey key t) txt (addr ()) else pure ()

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

/-- `setParam` of an attribute, as an action. -/
def ofEnv (r : Except String Environment) : CoreM Unit := do setEnv (← ofExcept r)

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
    addExtern (bodyN ++ `raw) bodyTy zero8 bodyC "The text of the body of a kernel."
    addBodyWrapper bodyN (bodyN ++ `raw) bodyTy bodySym "The body of a kernel."
    unless t.isEmpty do pragma (base ++ `pop) popTarget
    addExtern (entryN ++ `raw) (words us) zeroS entryC "The text of the entry of a kernel."
    addBodyWrapper entryN (entryN ++ `raw) (words us) entrySym "The entry of a kernel."
    let unitTo := mkForall `u .default (Lean.mkConst ``Unit) us
    addExtern (base ++ `addr) unitTo (mkLambda `u .default (Lean.mkConst ``Unit) (toExpr (0 : USize)))
      s!"(\{ extern size_t {entrySym}(size_t, size_t, size_t); (size_t)&{entrySym}; })" "The address of the entry."
    let regV := mkAppN (Lean.mkConst ``registerNative) #[toExpr key, toExpr t, toExpr txt, Lean.mkConst bodyN, Lean.mkConst (base ++ `addr)]
    let regV ← mkAppOptM ``BaseIO.toIO #[Lean.mkConst ``Unit, regV]
    let regN := base ++ `register
    let regTy := mkApp (Lean.mkConst ``IO) (Lean.mkConst ``Unit)
    addDecl (.defnDecl (mkDefinitionValEx regN [] regTy regV .opaque .safe [regN]))
    ofEnv (regularInitAttr.setParam (← getEnv) regN .anonymous)
    compileDecls #[regN]
  modifyEnv fun env => registered.addEntry env tk
  let t2 ← IO.monoNanosNow
  if launchProto.time.get (← getOptions) then
    logInfo m!"{k} at {p.real} {t}: the text {(t1 - t0) / 1000} µs, the declarations {(t2 - t1) / 1000} µs, {txt.length} bytes"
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

end NumLean.Benchmarks.Host.LaunchProto
