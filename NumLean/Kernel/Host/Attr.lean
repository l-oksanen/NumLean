module

public import Lean
public meta import Lean
public import NumLean.Kernel.Host.Family
public meta import NumLean.Kernel.Host.Family
public import NumLean.Kernel.Host.TestText
public meta import NumLean.Kernel.Host.TestText
public import NumLean.Kernel.Host.Text
public meta import NumLean.Kernel.Host.Text
public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float64.Storage

/-!
# The attribute `@[kernel_extern]`: a kernel compiled to C on the host

```lean
@[kernel_extern] def gemmRegStd : Kernel := gemmReg 16 16 2 2 4 4      -- or: attribute [kernel_extern] gemmRegStd
@[kernel_extern (members := 6)] def axpyN (r : Nat) : StoreKernel := …  -- a family: the members 0, …, 6
@[kernel_extern (wide := "avx512f")] def gemmRegStd : Kernel := …      -- and a second build for wider vectors
```

**The attribute generates everything from the kernel constant**; the user writes no signature. The tagged
constant `X` is a kernel (`Kernel`, `StoreKernel` or `ElemKernel τ`; a front type is compiled through its
`toKernel`), or a function from `Nat` to one (a family, with `members := n`). The handler evaluates the kernel
when the constant is compiled, prints its C (`Host.externText`, around `Kernel.toHostC`) and declares:

* `X.host32 : Host.Code K Float32` and `X.host64 : Host.Code K Float64`, `K` being `X` or `X.toKernel`: **what a
  user calls** (`Host.Code.run`, `runInPlace`, `runAll`, …, `Host/Family.lean`; the front types in
  `Host/Front.lean`). For a family: `X.host32 : Host.Family (fun r => K r) Float32`, likewise `X.host64`
  (`Host.Family.run`, …): a table of the members `0, …, n`; another member runs the semantics.

and, per kernel (`B` is `X`, or `X.m<i>` for the member `i` of a family):

* `B.kernel : Kernel`: the kernel; `B.plan : Unit → Host.Plan`: its plan, computed at its first launch;
* `B.lit : Host.Plan`: the plan as a literal, computed by the handler (`Host.planText`), and
  `B.litOK : Unit → Bool`: whether it is the plan, compared once at the first launch;
* per precision `<p>`: `B.test<p>`, **the test of a launch to the output `0` as straight-line code**
  (`Host.testText`, `Host/TestText.lean`), and the theorem `B.test<p>_eq`: it is `Host.Plan.test` of `B.lit`.
  The proof is reflexivity, checked by the kernel of Lean when the attribute is given: a text that were not the
  test is an error there;
* per precision `<p>` (32, 64) and integer width `<w>` (32, 64): `B.c<p>i<w>.raw`, an `extern` whose inline C is
  the text of the kernel; `B.c<p>i<w>`, the one function that contains it; `B.call<p>i<w> : Host.Call B.kernel R`,
  the arguments read from a launch (`Host/Args.lean`; an `int` or `real` parameter by projections of the tuple of
  the parameters) and the call;
* `B.compiled<p> : Host.Compiled R`.

With `wide := "t"` also `B.c<p>i<w>w`, a second function with the same text, compiled for the target `t` of the
C compiler (between `B.c<p>i<w>w.push` and `B.c<p>i<w>w.pop`, `Host.pushTarget`), its call `B.call<p>i<w>w`, and
`B.cpu`, whether the CPU that runs has the target; a launch then runs the second build on such a CPU. The package
is compiled without `-march=native`: this is how a kernel gets wider vectors.

**Errors**, where the attribute is given: the constant is not a kernel or a family; the code generator does not
print the kernel (`Host.textIssues`); the kernel has no bound of its integers (`Kernel.bound`: its launches could
never run the C).

**What is trusted** is stated once, at `Host.Compiled.store` (`Host/Compiled.lean`). The attribute adds no
`implemented_by` and no axiom: the declarations it generates are ordinary definitions and `extern` constants,
and the value of `Host.Compiled` it builds is the one that statement is about.

**How to use it.** The module that gives the attribute needs the kernel at elaboration time, so it imports the
modules of the kernel with `public meta import` next to `public import` (and `NumLean.Kernel.Host.Attr`
likewise). A function compiled this way cannot run in the interpreter (`#eval` fails with "could not find native
implementation"): it runs in a compiled executable.
-/

public meta section

namespace NumLean.KernelLang.Host.Attr

open Lean Meta Elab

/-- The value of a closed term of type `String`, by the interpreter. Code of the elaborator: it runs when a
module is compiled, never in a program. It implements `evalString`, an action without a logical definition
(`opaque`); `evalExpr` checks that the term has the type `String` before it is run, which is what makes reading
the result as a `String` sound. -/
unsafe def evalStringImpl (e : Lean.Expr) : MetaM String := evalExpr String (mkConst ``String) e

/-- The value of a closed term of type `String`. -/
@[implemented_by evalStringImpl]
opaque evalString (e : Lean.Expr) : MetaM String

/-- The value of a closed term of type `Bool`, by the interpreter: as `evalStringImpl`, for `evalBool`
(`evalExpr` checks that the term has the type `Bool`). -/
unsafe def evalBoolImpl (e : Lean.Expr) : MetaM Bool := evalExpr Bool (mkConst ``Bool) e

/-- The value of a closed term of type `Bool`. -/
@[implemented_by evalBoolImpl]
opaque evalBool (e : Lean.Expr) : MetaM Bool

/-- The value of a closed term of type `List String`, by the interpreter: as `evalStringImpl`, for `evalStrings`
(`evalExpr` checks that the term has the type `List String`). -/
unsafe def evalStringsImpl (e : Lean.Expr) : MetaM (List String) :=
  evalExpr (List String) (mkApp (mkConst ``List [Level.zero]) (mkConst ``String)) e

/-- The value of a closed term of type `List String`. -/
@[implemented_by evalStringsImpl]
opaque evalStrings (e : Lean.Expr) : MetaM (List String)

/-- The value of a closed term of type `List Host.Arg`, by the interpreter: as `evalStringImpl`, for `evalArgs`
(`evalExpr` checks that the term has the type `List Host.Arg`). -/
unsafe def evalArgsImpl (e : Lean.Expr) : MetaM (List Host.Arg) :=
  evalExpr (List Host.Arg) (mkApp (mkConst ``List [Level.zero]) (mkConst ``Host.Arg)) e

/-- The value of a closed term of type `List Host.Arg`. -/
@[implemented_by evalArgsImpl]
opaque evalArgs (e : Lean.Expr) : MetaM (List Host.Arg)

/-- The options of the attribute. -/
structure Opts where
  /-- A family: the members `0, …, n` are compiled. -/
  members : Option Nat := none
  /-- The target of the second build. -/
  wide : Option String := none

/-- Lean's own error for an environment update that failed. -/
def ofExceptEnv (r : Except String Environment) : CoreM Unit :=
  match r with
  | .ok env => setEnv env
  | .error msg => throwError "kernel_extern: {msg}"

/-- Add the definition `name`, with its docstring, and compile it. -/
def addDef (name : Name) (type value : Lean.Expr) (doc : String) (noinline : Bool := false) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then
    throwError "kernel_extern: internal error: `{name}` has a metavariable{indentExpr value}"
  addDecl (.defnDecl (mkDefinitionValEx name [] type value .abbrev .safe [name]))
  addDocStringCore name doc
  if noinline then ofExceptEnv (Compiler.setInlineAttribute (← getEnv) name .noinline)
  compileDecls #[name]

/-- Add the constant `name` whose compiled code is the inline C `text`; `value` is its logical value. -/
def addExtern (name : Name) (type value : Lean.Expr) (text doc : String) : MetaM Unit := do
  let ov : OpaqueVal := { name := name, levelParams := [], type := type, value := value, isUnsafe := false, all := [name] }
  addDecl (.opaqueDecl ov)
  addDocStringCore name doc
  ofExceptEnv (externAttr.setParam (← getEnv) name { entries := [.inline `c text] })
  compileDecls #[name]

/-- Elaborate a term at a type. -/
def elabAt (stx : Syntax) (ty : Lean.Expr) : TermElabM Lean.Expr := do
  let e ← Term.elabTermEnsuringType stx (some ty)
  Term.synthesizeSyntheticMVarsNoPostponing
  instantiateMVars e

/-- Run `x` without the limit on the depth of the recursion that suits a term a person writes: the test of a
launch is written by a function (`Host.testText`), and a sequence of some hundred `let`s is as deep for the
elaborator and for the compiler as it is long. -/
def deep {α : Type} (x : TermElabM α) : TermElabM α :=
  withTheReader Core.Context (fun c => { c with maxRecDepth := 65536 }) x

/-- Parse the text of a Lean term and elaborate it at a type. -/
def elabText (what text : String) (ty : Lean.Expr) : TermElabM Lean.Expr := do
  match Parser.runParserCategory (← getEnv) `term text with
  | .ok stx => elabAt stx ty
  | .error msg => throwError "kernel_extern: internal error: {what} is not a term: {msg}\n{text}"

/-- The parameter `i` of a launch, read by projections of the tuple `params` (no walk along the types of the
parameters at run time), when its type is `int` or `real`: the 64-bit integer of an `int`, the scalar of a
`real`. `none` for a parameter of another type, which `Host.paramInt` and `Host.paramReal` read. -/
def projParam? (params R : Lean.Expr) (i : Nat) (int : Bool) : MetaM (Option Lean.Expr) := do
  try
    let mut e := params
    for _ in [0:i] do
      e ← mkAppM ``Prod.snd #[e]
    e ← mkAppM ``Prod.fst #[e]
    let ty ← whnfD (← inferType e)
    if int then
      if ty.isConstOf ``Int then return some (mkApp (mkConst ``Int64.ofInt) e) else return none
    else
      if ← isDefEq ty R then return some e else return none
  catch _ => return none

/-- A precision: its constructor of `Prec`, its scalar type, and its tag in the names. -/
structure PrecInfo where
  /-- The constructor of `Prec`. -/
  prec : Name
  /-- The scalar type. -/
  real : Name
  /-- `32` or `64`, in the names of the declarations. -/
  tag : String

/-- The two precisions. -/
def precs : List PrecInfo := [⟨``Prec.f32, ``Float32, "32"⟩, ⟨``Prec.f64, ``Float64, "64"⟩]

/-- The two integer widths: the constructor of `IntW` and the tag in the names. -/
def widths : List (Name × String) := [(``IntW.i32, "32"), (``IntW.i64, "64")]

/-- The function `name` of the type `ty` that calls `raw` on its arguments: the one compiled function that
contains the text of the inline `extern` `raw`. -/
def addWrapper (name raw : Name) (ty : Lean.Expr) (doc : String) : MetaM Unit := do
  let value ← forallTelescope ty fun xs _ => mkLambdaFVars xs (mkAppN (mkConst raw) xs)
  addDef name ty value doc (noinline := true)

/-- **The declarations of one kernel** `kTerm`, under the name `base` (see the module documentation). Returns
the constants `base.compiled32` and `base.compiled64`. -/
def addMember (base : Name) (kTerm : Lean.Expr) (opts : Opts) : TermElabM (List Name) := do
  -- the errors first: nothing is declared for a kernel that cannot be compiled
  let issues ← evalStrings (mkApp (mkConst ``Host.textIssues) kTerm)
  unless issues.isEmpty do
    throwError "kernel_extern: `{base}` cannot be compiled to C on the host. It has: {"; ".intercalate issues}."
  unless ← evalBool (← mkAppM ``Option.isSome #[mkApp (mkConst ``Kernel.bound) kTerm]) do
    throwError "kernel_extern: the integers of `{base}` have no bound (`Kernel.bound` is `none`: see `Machine/Bound.lean` for what the analysis does not bound), so no launch of it could run the C."
  let kernelName := base ++ `kernel
  addDef kernelName (mkConst ``Kernel) kTerm s!"The kernel that `@[kernel_extern]` compiled as `{base}`."
  let K := mkConst kernelName
  let args ← evalArgs (mkApp (mkConst ``Host.args) K)
  -- the plan, computed at the first launch
  let planName := base ++ `plan
  let planTy := mkForall `u .default (mkConst ``Unit) (mkConst ``Host.Plan)
  let planVal := mkLambda `u .default (mkConst ``Unit) (mkApp (mkConst ``Host.Plan.of) K)
  addDef planName planTy planVal s!"The plan of the kernel `{kernelName}` (`Host.Plan.of`), computed at its first launch."
  -- the plan as a literal, and whether the literal is the plan (compared at the first launch)
  let planE := mkApp (mkConst ``Host.Plan.of) K
  let litName := base ++ `lit
  let litVal ← elabText s!"the plan of `{base}`" (← evalString (mkApp (mkConst ``Host.planText) planE))
    (mkConst ``Host.Plan)
  addDef litName (mkConst ``Host.Plan) litVal
    s!"The plan of the kernel `{kernelName}` as a literal, computed when the kernel was compiled."
  let okName := base ++ `litOK
  let okTy := mkForall `u .default (mkConst ``Unit) (mkConst ``Bool)
  let same := mkApp2 (mkConst ``Host.Plan.same) (mkConst litName) planE
  addDef okName okTy (mkLambda `u .default (mkConst ``Unit) same)
    s!"The literal `{litName}` is the plan of the kernel `{kernelName}`: compared once, at the first launch."
    (noinline := true)
  -- reflexivity, by the kernel of Lean (the elaborator is not asked: it would evaluate the comparison)
  let okEqName := base ++ `litOK_eq
  let okLhs := mkApp (mkConst okName) (mkConst ``Unit.unit)
  addDecl (.thmDecl { name := okEqName, levelParams := [], type := ← mkEq okLhs same, value := ← mkEqRefl okLhs })
  addDocStringCore okEqName s!"`{okName}` is the comparison of `{litName}` with the plan of `{kernelName}`."
  let testText ← evalString (mkApp2 (mkConst ``Host.testText) planE (toExpr (toString kernelName)))
  -- whether the CPU that runs has the target of the second build
  let cpuName := base ++ `cpu
  if let some t := opts.wide then
    let ty := mkForall `u .default (mkConst ``Unit) (mkConst ``Bool)
    addExtern cpuName ty (mkLambda `u .default (mkConst ``Unit) (mkConst ``Bool.false)) (Host.cpuSupports t)
      s!"The CPU that runs has the target `{t}`. Logically an unspecified constant."
  let usize := mkConst ``USize
  let mut out : List Name := []
  for pi in precs do
    let R := mkConst pi.real
    let callTy ← instantiateMVars (← mkAppOptM ``Host.Call #[K, R, none, none, none, none, none])
    let Rs := callTy.getAppArgs[2]!
    let bufOf (n : Name) : TermElabM Lean.Expr := do
      let t ← Term.elabType (← `(NumLean.Buffer $(mkCIdent n)))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars t
    let mut calls : Array Name := #[]
    let mut wcalls : Array Name := #[]
    for (wn, wtag) in widths do
      let text ← evalString (mkApp3 (mkConst ``Host.externText) K (mkConst pi.prec) (mkConst wn))
      unless Host.holes text == Host.headArgs + args.length do
        throwError "kernel_extern: internal error: the text of `{base}` has not one placeholder per argument"
      let argTys ← args.toArray.mapM fun (a : Host.Arg) => do
        match a with
        | .bufReal _ => pure (markBorrowed Rs)
        | .bufI32 _ => return markBorrowed (← bufOf ``Int32)
        | .bufU32 _ => return markBorrowed (← bufOf ``UInt32)
        | .bufU64 _ => return markBorrowed (← bufOf ``UInt64)
        | .size _ | .dim _ _ | .groups | .gdim _ => pure usize
        | .real _ _ => pure R
        | .int _ _ => pure (mkConst ``Int64)
        | .u32 _ => pure (mkConst ``UInt32)
        | .u64 _ => pure (mkConst ``UInt64)
        | .bool _ => pure (mkConst ``UInt8)
      let insTy ← forallTelescopeReducing callTy fun xs _ => inferType xs[6]!
      let allTys := #[Rs, usize, usize, usize, mkConst ``UInt8, insTy] ++ argTys
      let cty := allTys.foldr (fun t acc => mkForall `a .default t acc) Rs
      -- logically: the output as it was given
      let n := allTys.size
      let cval := allTys.foldr (fun t acc => mkLambda `a .default t acc) (.bvar (n - 1))
      let cName := base ++ Name.mkSimple s!"c{pi.tag}i{wtag}"
      let rawName := cName ++ `raw
      addExtern rawName cty cval text
        (s!"The C of the kernel `{kernelName}` at `{pi.real}` with {wtag}-bit integers (`Host.externText`), as an " ++
          "inline `extern`. Logically an unspecified function; what is assumed of it is stated at `Host.Compiled.store`.")
      addWrapper cName rawName cty s!"The compiled function that contains the C of `{rawName}`."
      -- the call: the arguments of the `extern` read from a launch
      let mkCall (callName fn : Name) : TermElabM Unit := do
        let value ← forallTelescopeReducing callTy fun xs _ => do
          let osize := xs[1]!
          let which := xs[2]!
          let inp := xs[3]!
          let params := xs[5]!
          let ins := xs[6]!
          let gdims := xs[7]!
          let sig := mkApp (mkConst ``Kernel.sig) K
          let ts := mkApp (mkConst ``Sig.params) sig
          let Γ := mkApp (mkConst ``Sig.bufs) sig
          let dflt ← mkAppOptM ``Inhabited.default #[Rs, none]
          let toU (e : Lean.Expr) : Lean.Expr := mkApp (mkConst ``Nat.toUSize) e
          let argTerms ← args.toArray.mapM fun (a : Host.Arg) => do
            match a with
            | .bufReal i =>
              mkAppM ``Host.bufReal #[dflt, Γ, ins, mkNatLit i, mkApp2 (mkConst ``Nat.beq) inp (mkNatLit i)]
            | .bufI32 i => mkAppM ``Host.bufI32 #[Γ, ins, mkNatLit i]
            | .bufU32 i => mkAppM ``Host.bufU32 #[Γ, ins, mkNatLit i]
            | .bufU64 i => mkAppM ``Host.bufU64 #[Γ, ins, mkNatLit i]
            | .size i => mkAppM ``Host.bufSize #[Γ, ins, mkNatLit i]
            | .dim i a => mkAppM ``Host.bufDim #[Γ, ins, mkNatLit i, mkNatLit a]
            | .groups => pure (toU (mkApp (mkConst ``axesSize) gdims))
            | .gdim a => return toU (← mkAppM ``List.getD #[gdims, mkNatLit a, mkNatLit 1])
            | .real i c =>
              match ← projParam? params R i false with
              | some e => pure e
              | none => mkAppM ``Host.paramReal #[ts, params, mkNatLit i, mkNatLit c]
            | .int i c =>
              match ← projParam? params R i true with
              | some e => pure e
              | none => mkAppM ``Host.paramInt #[ts, params, mkNatLit i, mkNatLit c]
            | .u32 i => mkAppM ``Host.paramU32 #[ts, params, mkNatLit i]
            | .u64 i => mkAppM ``Host.paramU64 #[ts, params, mkNatLit i]
            | .bool i => mkAppM ``Host.paramBool #[ts, params, mkNatLit i]
          -- the arguments first, then the call, which takes the tuple of the inputs and releases it: an update
          -- in place then holds its buffer alone
          let rec bind (i : Nat) (acc : Array Lean.Expr) : MetaM Lean.Expr := do
            if h : i < argTerms.size then
              withLetDecl (Name.mkSimple s!"a{i}") (← inferType argTerms[i]) argTerms[i] fun x => do
                mkLetFVars #[x] (← bind (i + 1) (acc.push x)) (generalizeNondepLet := false)
            else
              pure (mkAppN (mkConst fn) (#[xs[0]!, toU osize, toU which, toU inp, xs[4]!, ins] ++ acc))
          mkLambdaFVars xs (← bind 0 #[])
        addDef callName callTy value
          s!"The call of `{fn}` on the arguments of a launch of `{kernelName}` (`Host.Call`)."
      let callName := base ++ Name.mkSimple s!"call{pi.tag}i{wtag}"
      mkCall callName cName
      calls := calls.push callName
      -- the second build: the same text in a function compiled for the target
      if let some t := opts.wide then
        let wName := base ++ Name.mkSimple s!"c{pi.tag}i{wtag}w"
        let hty := mkForall `u .default (mkConst ``Unit) (mkConst ``UInt8)
        let hval := mkLambda `u .default (mkConst ``Unit) (mkConst ``UInt8.ofNat |> (mkApp · (mkNatLit 1)))
        addExtern (wName ++ `push ++ `raw) hty hval (Host.pushTarget t)
          s!"The C compiler compiles the functions after this one for the target `{t}` (`Host.pushTarget`)."
        addWrapper (wName ++ `push) (wName ++ `push ++ `raw) hty
          s!"The compiled function before `{wName}`: it switches the target `{t}` on. Never called."
        addWrapper wName rawName cty s!"The compiled function that contains the C of `{rawName}`, compiled for the target `{t}`."
        addExtern (wName ++ `pop ++ `raw) hty hval Host.popTarget
          s!"The C compiler compiles the functions after this one for the target of the package again (`Host.popTarget`)."
        addWrapper (wName ++ `pop) (wName ++ `pop ++ `raw) hty
          s!"The compiled function after `{wName}`: it switches the target `{t}` off. Never called."
        let wcallName := base ++ Name.mkSimple s!"call{pi.tag}i{wtag}w"
        mkCall wcallName wName
        wcalls := wcalls.push wcallName
    -- the test of a launch to the output `0` as straight-line code, and the check that it is the test of the
    -- literal: reflexivity, by the kernel of Lean
    let testName := base ++ Name.mkSimple s!"test{pi.tag}"
    let testTy ← forallTelescopeReducing callTy fun xs _ => do
      mkForallFVars #[xs[5]!, xs[6]!] (← mkArrow (← mkAppM ``List #[mkConst ``Nat])
        (← mkArrow (mkConst ``Nat) (mkConst ``Host.Verdict)))
    let testEqName := base ++ Name.mkSimple s!"test{pi.tag}_eq"
    deep do
      let testVal ← elabText s!"the test of `{base}`" testText testTy
      addDef testName testTy testVal
        (s!"The test of a launch of the kernel `{kernelName}` at `{pi.real}` to its output `0`, as straight-line " ++
          "code (`Host.testText`).")
      let (eqTy, eqVal) ← forallBoundedTelescope testTy (some 4) fun xs _ => do
        let lhs := mkAppN (mkConst testName) xs
        let rhs ← mkAppM ``Host.Plan.test #[mkConst litName, K, xs[0]!, xs[1]!, xs[2]!, mkNatLit 0, xs[3]!]
        let eq ← mkEq lhs rhs
        return (← mkForallFVars xs eq, ← mkLambdaFVars xs (← mkEqRefl lhs))
      try
        addDecl (.thmDecl { name := testEqName, levelParams := [], type := eqTy, value := eqVal })
      catch e =>
        throwError "kernel_extern: internal error: the straight-line test of `{base}` is not the test of its plan (`Host.testText` against `Host.Plan.test`): {e.toMessageData}"
    addDocStringCore testEqName
      s!"The straight-line test `{testName}` is `Host.Plan.test` of the literal `{litName}`: by reflexivity."
    -- the compiled kernel
    let compiledName := base ++ Name.mkSimple s!"compiled{pi.tag}"
    let compiledTy ← instantiateMVars (← mkAppOptM ``Host.Compiled #[R, none, none, none, none, none])
    let wideStx ← match opts.wide with
      | some _ =>
        `(some { supported := $(mkCIdent cpuName) (), call32 := $(mkCIdent wcalls[0]!), call64 := $(mkCIdent wcalls[1]!) })
      | none => `(none)
    let stx ← `({ k := $(mkCIdent kernelName), plan := $(mkCIdent planName), plan_eq := rfl,
                  lit := $(mkCIdent litName), litOK := $(mkCIdent okName), litOK_eq := $(mkCIdent okEqName),
                  test0 := $(mkCIdent testName), test0_eq := $(mkCIdent testEqName),
                  call32 := $(mkCIdent calls[0]!), call64 := $(mkCIdent calls[1]!), wide := $wideStx })
    let value ← elabAt stx compiledTy
    addDef compiledName compiledTy value
      s!"The kernel `{kernelName}` with its compiled code at `{pi.real}` (`Host.Compiled`), made by `@[kernel_extern]`."
    out := out ++ [compiledName]
  return out

/-- The kernel of a term of the type `ty`: itself, or its `toKernel`. -/
def toKernel (e ty : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnfR ty
  if ty.isConstOf ``Kernel then pure e
  else if ty.isConstOf ``StoreKernel then pure (mkApp (mkConst ``StoreKernel.toKernel) e)
  else if ty.isAppOf ``ElemKernel then mkAppM ``ElemKernel.toKernel #[e]
  else throwError "kernel_extern: expected a `Kernel`, a `StoreKernel` or an `ElemKernel`, got a value of type{indentExpr ty}"

/-- The handler of `@[kernel_extern]` on `declName`. -/
def addKernelExtern (declName : Name) (opts : Opts) : TermElabM Unit := do
  let info ← getConstInfo declName
  unless info.levelParams.isEmpty do
    throwError "kernel_extern: `{declName}` has universe parameters"
  let X := mkConst declName
  let ty ← whnfR info.type
  match ty with
  | .forallE _ dom body _ =>
    let some n := opts.members
      | throwError "kernel_extern: `{declName}` is a function. For a family of kernels indexed by a natural number, give the largest member to compile: `@[kernel_extern (members := n)]`."
    unless (← whnfR dom).isConstOf ``Nat && !body.hasLooseBVars do
      throwError "kernel_extern: a family of kernels is a function of one natural number, and `{declName}` has the type{indentExpr info.type}"
    let fam ← withLocalDeclD `r (mkConst ``Nat) fun r => do mkLambdaFVars #[r] (← toKernel (mkApp X r) body)
    let mut tables : Array (TSyntax `term) := #[← `(Host.Family.nil), ← `(Host.Family.nil)]
    for j in [0:n + 1] do
      let i := n - j
      let kTerm ← toKernel (mkApp X (mkNatLit i)) body
      let cs ← addMember (declName ++ Name.mkSimple s!"m{i}") kTerm opts
      tables := (tables.zip cs.toArray).map fun (t, c) => Unhygienic.run
        `(Host.Family.cons $(quote i) ⟨$(mkCIdent c), rfl⟩ $t)
    for (pi, t) in precs.zip tables.toList do
      let hostTy ← instantiateMVars (← mkAppOptM ``Host.Family #[fam, mkConst pi.real, none, none, none, none, none])
      let value ← elabAt t hostTy
      addDef (declName ++ Name.mkSimple s!"host{pi.tag}") hostTy value
        s!"The family of kernels `{declName}` with the compiled code of its members 0 to {n} at `{pi.real}` (`Host.Family`), made by `@[kernel_extern]`."
  | _ =>
    if opts.members.isSome then
      throwError "kernel_extern: `members` is for a family of kernels, a function of a natural number, and `{declName}` has the type{indentExpr info.type}"
    let kTerm ← toKernel X ty
    let cs ← addMember declName kTerm opts
    for (pi, c) in precs.zip cs do
      let hostTy ← instantiateMVars (← mkAppOptM ``Host.Code #[kTerm, mkConst pi.real, none, none, none, none, none])
      let value ← elabAt (← `(⟨$(mkCIdent c), rfl⟩)) hostTy
      addDef (declName ++ Name.mkSimple s!"host{pi.tag}") hostTy value
        s!"The compiled code of the kernel `{declName}` at `{pi.real}` (`Host.Code`), made by `@[kernel_extern]`."

end NumLean.KernelLang.Host.Attr

/-- `@[kernel_extern]`: compile the kernel to C on the host and declare its compiled code, `X.host32` and
`X.host64` (`NumLean/Kernel/Host/Attr.lean`). `(members := n)`: the constant is a family of kernels indexed by a
natural number, and its members `0, …, n` are compiled. `(wide := "t")`: a second build of the same C for the
target `t` of the C compiler (`"avx512f"`), used when the CPU that runs has it. -/
syntax (name := kernelExtern) "kernel_extern" (atomic(" (" &"members") " := " num ")")? (atomic(" (" &"wide") " := " str ")")? : attr

namespace NumLean.KernelLang.Host.Attr

open Lean Meta Elab

initialize registerBuiltinAttribute {
  name := `kernelExtern
  descr := "compile a kernel to C on the host and declare its compiled code"
  applicationTime := .afterCompilation
  add := fun declName stx kind => do
    unless kind == .global do throwError "kernel_extern: the attribute is global"
    let opts : Opts ← match stx with
      | `(attr| kernel_extern $[(members := $n)]? $[(wide := $t)]?) =>
        pure { members := n.map (·.getNat), wide := t.map (·.getString) }
      | _ => throwUnsupportedSyntax
    ((addKernelExtern declName opts).run' {} {}).run' {} {}
}

end NumLean.KernelLang.Host.Attr
