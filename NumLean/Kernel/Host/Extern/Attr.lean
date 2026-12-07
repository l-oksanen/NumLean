/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean
public meta import Lean
public import NumLean.Kernel.Host.CompiledLemmas
public meta import NumLean.Kernel.Host.CompiledLemmas
public import NumLean.Kernel.Host.Compiled.Code
public meta import NumLean.Kernel.Host.Compiled.Code
public import NumLean.Kernel.Host.Compiled.Registry
public meta import NumLean.Kernel.Host.Compiled.Registry
public import NumLean.Kernel.Host.Extern.TestText
public meta import NumLean.Kernel.Host.Extern.TestText
public import NumLean.Kernel.Host.Extern.Text
public meta import NumLean.Kernel.Host.Extern.Text
public import NumLean.Kernel.Host.Jit.Launch
public meta import NumLean.Kernel.Host.Jit.Launch
public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Scalar.Float32.Storage
public import NumLean.Scalar.Float64.Storage

/-!
# The attribute `@[kernel_extern]`: a kernel compiled to C on the host

```lean
@[kernel_extern] def gemmEntryA : ElemKernel .real := …                -- or: attribute [kernel_extern] gemmEntryA
@[kernel_extern (members := 6)] def gerN (r : Nat) : StoreKernel := …  -- a family: the members 0, …, 6
@[kernel_extern (wide := "avx512f")] def scalS : StoreKernel := …       -- and a second build for wider vectors
```

**The attribute generates everything from the kernel constant**; the user writes no signature. The tagged
constant `X` is a kernel (`Kernel`, `StoreKernel` or `ElemKernel τ`; the last two are compiled through their
`toKernel`), or a function from `Nat` to one (a family, with `members := n`). The handler evaluates the kernel
when the constant is compiled, prints its C (`Host.externText`, around `Kernel.toHostC`) and declares:

* `X.host32 : Host.Code K Float32` and `X.host64 : Host.Code K Float64`, `K` being `X` or `X.toKernel`: **what a
  user calls** (`Host.Code.run`, `runInPlace`, `runAt`, `Host/Compiled/Code.lean`; store kernels and per-element kernels in
  `Host/Compiled/Kernels.lean`). For a family: `X.host32 : Host.Family (fun r => K r) Float32`, likewise `X.host64`
  (`Host.Family.run`, …): a table of the members `0, …, n`; another member runs the semantics.
* **the entries of the registry** (`Host/Compiled/Registry.lean`): `instance X.hasCode32 : Host.HasCode K Float32 :=
  ⟨some X.host32⟩`, likewise `X.hasCode64`; for a family `instance X.hasFamilyCode32 : Host.HasFamilyCode
  (fun r => K r) Float32 := ⟨X.host32⟩` (`fun r => X r` is `X`), likewise `X.hasFamilyCode64`. A launch that takes
  the registry (`Host.launch`, the maps of `Tensor.map` at `Float32`/`Float64`) finds the code by instance search.

**What a user calls** is `X.host32`, `X.host64` (above), the launches on the operands `B.launch<p>`,
`B.launchIn<p>` (below, for a kernel with a plain signature) and, with `wide`, `B.cpu`. **Everything else that the
attribute declares is an internal step of these**: the kernel, the plan and its literal, the tests of a launch,
the calls of the C, the compiled value. Per kernel (`B` is `X`, or `X.m<i>` for the member `i` of a family):

* `B.kernel : Kernel`: the kernel; `B.plan : Unit → Host.Plan`: its plan, computed at its first launch;
* `B.hasPre_eq : B.kernel.hasPre = b` (reflexivity, checked by the kernel of Lean): whether the kernel calls a
  primitive with a precondition. When it does not, `Kernel.Lemmas.callsPre_of_hasPre _ B.hasPre_eq` is the launch
  obligation of the launches that take one (`runAtIn`); when it does and every such call is on a load of a real
  input buffer (`Kernel.preLoads`), `B.callsPre_of_loads`: the obligation from one hypothesis per call, "every
  read of the buffer satisfies the precondition", spelled out;
* `B.lit : Host.Plan`: the plan as a literal, computed by the handler (`Host.planText`), and
  `B.litOK : Unit → Bool`: whether it is the plan, compared once at the first launch;
* per precision `<p>`: `B.test<p>`, **the test of a launch to the output `0` as straight-line code**
  (`Host.testText`, `Host/Extern/TestText.lean`; its last argument is the flag `proved` of `Host.Plan.test`), and the
  theorem `B.test<p>_eq`: it is `Host.Plan.test` of `B.lit`.
  The proof is reflexivity, checked by the kernel of Lean when the attribute is given: a text that were not the
  test is an error there;
* per precision `<p>` (32, 64) and integer width `<w>` (32, 64): `B.c<p>i<w>.raw`, an `extern` whose inline C is
  the text of the kernel; `B.c<p>i<w>`, the one function that contains it; `B.call<p>i<w> : Host.Call B.kernel R`,
  the arguments read from a launch (`Host/Extern/Args.lean`; an `int` or `real` parameter by projections of the tuple of
  the parameters) and the call;
* `B.cert<p> : Unit → Host.Cert …`: the certificate that the calls are compiled code, an `extern` whose C is a
  scalar (`Host.Cert` has no value in safe Lean);
* `B.compiled<p> : Host.Compiled R`.

**Launches on the operands themselves** (what a user calls, and their internal steps). For a kernel whose
parameters are all `real` or `int`, whose buffers are all buffers of reals and whose launch grid has at most three
axes (`Host.plainSig`), also, per precision:

* `B.launch<p> p0 … x0 … g0 … init` and `B.launchIn<p> p0 … x0 … g0 …`: **the launch and the update in place
  (on the first buffer) on scalars, integers, tensors `R^[n]` and the extents of the grid**, with the theorems
  `B.launch<p>_eq`, `B.launchIn<p>_eq`: each is the reference semantics of the kernel on the tuples of those
  operands (`Kernel.evalTensorAt B.kernel (p0, …, ()) (AnyBuf.ofTensor x0, …, ()) [g0, …] 0 …`). They are
  `Host.Compiled.runOnOperands` (`Host/Compiled.lean`) and are inlined: the caller's code is the straight-line test and
  one call of `B.callV<p>` (`B.callVIn<p>`), and builds no tuple, list or closure
  (`Tests/Kernel/Host/DirectIR.lean`, `CallerIR.lean`). They run the C with 64-bit integers;
* `B.testP<p>`, the straight-line test on the operands (`Host.testTextP`), with `B.testP<p>_eq` (it is
  `Host.Plan.test` of the literal on the tuples of the operands: reflexivity, checked by the kernel of Lean);
* `B.callP<p>i<w>`, `B.callP<p>i<w>w`: the call of each text on the operands, with `B.callP<p>i<w>_eq` (it is
  `Host.Compiled.callAt` of the compiled kernel on the tuples: the same arguments by definition, up to
  `Host.Release`, the argument that says what the C releases, of which any two values are equal);
  `B.callPIn<p>i<w>`, `B.callPIn<p>i<w>w`: the same for the update in place, without the tensor of the first
  buffer (its storage is the output buffer), with `B.callPIn<p>i<w>_eq` for every such tensor;
* `B.callV<p>`, `B.callVIn<p>`: **the call of the C for a verdict** (`Host.Compiled.plain` of the four calls), a
  function of its own (not inlined) whose arguments are the verdict, the output buffer (owned) and the operands
  (the tensors borrowed; for the update in place without the tensor of the first buffer, so that the caller
  that hands the output buffer over holds it alone). A launch calls it with every argument: no function is a
  value, so a launch inlined into code that branches before it (where the compiler shares the code after the
  branches) builds no closure and boxes no scalar (`Tests/Kernel/Host/CallerIR.lean`);
* `B.testCold<p>`, `B.slowP<p>` (the test that interprets the plan and the launch that runs the semantics, in
  functions of their own), `B.noBuf<p>` (an empty storage, built once).

The class `Host.Direct` (`Host/Ops/Direct.lean`) collects the launches that the operations of the library use.

With `wide := "t"` also `B.c<p>i<w>w`, a second function with the same text, compiled for the target `t` of the
C compiler (between `B.c<p>i<w>w.push` and `B.c<p>i<w>w.pop`, `Host.pushTarget`), its call `B.call<p>i<w>w`, and
`B.cpu`, whether the CPU that runs has the target (`B.cpu.raw`, the question in C, asked once, in a function of
its own); a launch then runs the second build on such a CPU. The package
is compiled without `-march=native`: this is how a kernel gets wider vectors.

With `parallel := true` (a kernel whose launches are independent, `Kernel.Independent`) the C of every text is
the driver `Host.driverText`, whose `extern` takes the team word as its last argument (`Host.Call`), and per text
also `B.c<p>i<w>.body.raw`, the inline `extern` of the groups of a range (`Host.bodyText`), and
`B.c<p>i<w>.body : USize → USize → USize → UInt8`, the function that contains it, not inlined and exported as the C
function `Host.Attr.bodySymbol` of its name (`@[export]`): the driver passes its address to the pool of threads
(`Host/Extern/Par.lean`). With `wide`, the second build has a body of its own (`B.c<p>i<w>w.body`, between the two
target switches) and a driver of its own (`B.c<p>i<w>w.raw`). The launches on the operands (`B.launch<p>`, …) pass
the team word `1`; `Host.Compiled.run` and `runInPlace` pass the word their caller decides.

**Errors**, where the attribute is given: the constant is not a kernel or a family; the code generator does not
print the kernel (`Host.textIssues`); the kernel has no bound of its integers (`Kernel.bound`: its launches could
never run the C); the definition of the kernel reaches run-time code whose compiled value is not its logical value
(an `implemented_by` or `extern` constant outside Lean's own library, `Host.Attr.runtimeHazards`): the handler
computes the kernel with the interpreter, which runs that code, so the C would be printed for another kernel than
the one the certificate names.

**What is trusted** is stated once, at `Host.Compiled.trustedCall` (`Host/Compiled.lean`). The attribute adds no
`implemented_by` and no axiom: the declarations it generates are ordinary definitions and `extern` constants,
and the value of `Host.Compiled` it builds is the one that statement is about.

**How to use it.** The module that gives the attribute needs the kernel at elaboration time, so it imports the
modules of the kernel with `public meta import` next to `public import` (and `NumLean.Kernel.Host.Extern.Attr`
likewise). The C of a kernel exists only in the C of the module that gives the attribute, so a function compiled
this way runs in compiled code: in an executable, and **under the interpreter of Lean** (`#eval`, `#guard`) when
the module is part of a library whose compiled code the interpreter loads, as the library `NumLean` is
(`precompileLibrary` in `lakefile.lean`: a module that imports it, outside of it, runs its compiled code). In a
module of the library itself, or in a module of a library that is not compiled so, `#eval` of it fails with
"could not find native implementation".
-/

public meta section

namespace NumLean.KernelLang.Host.Attr

open Lean Meta Elab

-- `Host.Arg` as a value of Lean (`toTypeExpr` is the constant `Host.Arg`), for `evalAs`.
deriving instance ToExpr for Host.Arg

/-- The value of a closed term of type `α`, by the interpreter. Code of the elaborator: it runs when a module is
compiled, never in a program. It implements `evalAs`, an action without a logical definition (`opaque`);
`evalExpr` checks that the term has the type `toTypeExpr α` before it is run, which is what makes reading the
result as an `α` sound, under the assumption that the `ToExpr α` instance's `toTypeExpr` is the type `α` itself
(as for the instances of `String`, `Bool`, `List` and the derived one of `Host.Arg` that it is used with). -/
unsafe def evalAsImpl (α : Type) [ToExpr α] (e : Lean.Expr) : MetaM α := evalExpr α (toTypeExpr α) e

/-- The value of a closed term of type `α`. -/
@[implemented_by evalAsImpl]
opaque evalAs (α : Type) [ToExpr α] (e : Lean.Expr) : MetaM α

/-- The options of the attribute. -/
structure Opts where
  /-- A family: the members `0, …, n` are compiled. -/
  members : Option Nat := none
  /-- A family: the members below this number are not compiled (`first, …, n` are). Not an option of the attribute's
  syntax: for a caller that launches the small members never (the maps of `map_code`). -/
  first : Nat := 0
  /-- The target of the second build. -/
  wide : Option String := none
  /-- Only the code of one scalar (`"32"` or `"64"`), for a caller that launches at that scalar only
  (`compile_ofFn`); `none`: both. Not an option of the attribute's syntax. -/
  only : Option String := none
  /-- The launches may run the groups on several threads (`Host.driverText`, `Host.bodyText`): the C of the kernel
  is a driver that hands ranges of groups to the pool of threads (`Host/Extern/Par.lean`) and a function of its own per
  text that runs a range. -/
  parallel : Bool := false
  /-- The scalars (`"32"`, `"64"`) whose texts are **typed launches into the JIT** (`Host.Jit.trampText`): the C of
  the kernel is not compiled with the package at these scalars; its launches on the operands (`B.launch<p>`,
  `B.launchIn<p>`, a kernel with a plain signature only) run the body of the call site `B.jitSite`
  (`Host.Jit.Prepared.ofKernel`), which the JIT compiles at the first launch, through the same typed test
  and the same unboxed arguments as a precompiled launch; without a body (`NUMLEAN_JIT=off`, no compiler) they run
  the semantics (`Host.Jit.withBody`). Not an option of the attribute's syntax: for the call sites of code generic
  in the scalar (`compile_ofFn`, `map_code`). -/
  jit : List String := []

/-- Lean's own error for an environment update that failed. -/
def ofExceptEnv (r : Except String Environment) : CoreM Unit :=
  match r with
  | .ok env => setEnv env
  | .error msg => throwError "kernel_extern: {msg}"

/-- Add the definition `name`, with its docstring, and compile it. -/
def addDef (name : Name) (type value : Lean.Expr) (doc : String) (noinline : Bool := false) (inline : Bool := false) :
    MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then
    throwError "kernel_extern: internal error: `{name}` has a metavariable{indentExpr value}"
  addDecl (.defnDecl (mkDefinitionValEx name [] type value .abbrev .safe [name]))
  addDocStringCore name doc
  if noinline then ofExceptEnv (Compiler.setInlineAttribute (← getEnv) name .noinline)
  if inline then ofExceptEnv (Compiler.setInlineAttribute (← getEnv) name .inline)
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

/-- The scalars whose code is compiled: both, or the one of `opts.only`. -/
def precsOf (opts : Opts) : List PrecInfo :=
  match opts.only with
  | some t => precs.filter (·.tag == t)
  | none => precs

/-- The two integer widths: the constructor of `IntW` and the tag in the names. -/
def widths : List (Name × String) := [(``IntW.i32, "32"), (``IntW.i64, "64")]

/-- The function `name` of the type `ty` that calls `raw` on its arguments: the one compiled function that
contains the text of the inline `extern` `raw`. -/
def addWrapper (name raw : Name) (ty : Lean.Expr) (doc : String) : MetaM Unit := do
  let value ← forallTelescope ty fun xs _ => mkLambdaFVars xs (mkAppN (mkConst raw) xs)
  addDef name ty value doc (noinline := true)

/-- **The C name of the body of a parallel kernel** whose Lean name is `n`: `numlean_kb_` and Lean's own mangling of
`n` (`Name.mangle`), which is injective, so two bodies never share a symbol. The driver's text calls the body by this
name; a name that the C of the module does not define is an error when the module's C is compiled. -/
def bodySymbol (n : Name) : String := "numlean_kb_" ++ n.mangle ""

/-- The function `name` of the type `ty` that calls `raw` on its arguments, exported as the C function `sym`
(`@[export]`, set before it is compiled, so that the C of the module defines it under that name), not inlined: the
body of a parallel kernel, which no Lean code calls and whose address the driver takes. -/
def addBodyWrapper (name raw : Name) (ty : Lean.Expr) (sym doc : String) : MetaM Unit := do
  let value ← forallTelescope ty fun xs _ => mkLambdaFVars xs (mkAppN (mkConst raw) xs)
  addDecl (.defnDecl (mkDefinitionValEx name [] ty value .abbrev .safe [name]))
  addDocStringCore name doc
  ofExceptEnv (Compiler.setInlineAttribute (← getEnv) name .noinline)
  ofExceptEnv (exportAttr.setParam (← getEnv) name (Name.mkSimple sym))
  compileDecls #[name]

/-- Elaborate a term, at a type when one is given, with no metavariable left. -/
def elabFull (stx : Syntax) (ty : Option Lean.Expr) : TermElabM Lean.Expr := do
  let e ← Term.elabTerm stx ty
  Term.synthesizeSyntheticMVarsNoPostponing
  let e ← instantiateMVars e
  if e.hasMVar then throwError "kernel_extern: internal error: a metavariable is left in{indentExpr e}"
  pure e

/-- Add the theorem `name`, with its docstring: the kernel of Lean checks the proof. -/
def addThm (name : Name) (type value : Lean.Expr) (doc : String) : MetaM Unit := do
  let type ← instantiateMVars type
  let value ← instantiateMVars value
  if type.hasMVar || value.hasMVar then
    throwError "kernel_extern: internal error: `{name}` has a metavariable{indentExpr type}"
  try
    addDecl (.thmDecl { name := name, levelParams := [], type := type, value := value })
  catch e =>
    throwError "kernel_extern: internal error: the proof of `{name}` is not accepted: {e.toMessageData}"
  addDocStringCore name doc

/-- **The launches of one kernel on its operands themselves** (see the module documentation): for the kernel
`kernelName`, whose `np` parameters are reals and `int`s (`isInt`), whose `nbufs` buffers are tensors of reals over
one axis, and whose launches have a grid of `rank` axes. Declares, at the precision `pi`: the straight-line test
`base.testP<p>` and its equation; per text the call `base.callP<p>i<w>` (`…w` for the second build) and its
equation; the two launches that do not run the C (`base.testCold<p>`, `base.slowP<p>`); the launches
`base.launch<p>`, `base.launchIn<p>` and their equations. -/
def addPlain (base kernelName okName compiledName : Name) (pi : PrecInfo) (R Rs : Lean.Expr)
    (args : List Host.Arg) (nbufs rank : Nat) (isInt : List Bool) (planE : Lean.Expr)
    (cNames wNames : Array Name) (par : Bool) (jitSite : Option Name := none) : TermElabM Unit := do
  let K := mkConst kernelName
  let nat := mkConst ``Nat
  let np := isInt.length
  let tag := pi.tag
  let nm (s : String) : Name := base ++ Name.mkSimple s
  let pDecls : Array (Name × BinderInfo × (Array Lean.Expr → TermElabM Lean.Expr)) :=
    (Array.range np).map fun j =>
      (Name.mkSimple s!"p{j}", BinderInfo.default, fun _ => pure (if isInt.getD j false then mkConst ``Int else R))
  let nDecls : Array (Name × BinderInfo × (Array Lean.Expr → TermElabM Lean.Expr)) :=
    (Array.range nbufs).map fun j => (Name.mkSimple s!"n{j}", BinderInfo.implicit, fun _ => pure nat)
  let gDecls : Array (Name × BinderInfo × (Array Lean.Expr → TermElabM Lean.Expr)) :=
    (Array.range rank).map fun j => (Name.mkSimple s!"g{j}", BinderInfo.default, fun _ => pure nat)
  let tensorTy (n : Lean.Expr) : TermElabM Lean.Expr := do
    let t ← Term.elabType (← `(NumLean.Tensor $(← Term.exprToSyntax R) (Fin $(← Term.exprToSyntax n))))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars t
  -- the test on the operands: its text, elaborated outside the binders
  let testPName := nm s!"testP{tag}"
  let testPText ← evalAs String (mkApp4 (mkConst ``Host.testTextP) planE (toExpr isInt) (toExpr nbufs) (toExpr rank))
  let pTys := (List.range np).map fun j => if isInt.getD j false then mkConst ``Int else R
  let testPTy := pTys.foldr (fun t acc => mkForall `p .default t acc)
    ((List.replicate (nbufs + rank + 1) nat).foldr (fun t acc => mkForall `n .default t acc)
      (mkForall `proved .default (mkConst ``Bool) (mkConst ``Host.Verdict)))
  deep do
    let testPVal ← elabText s!"the test of `{base}` on its operands" testPText testPTy
    addDef testPName testPTy testPVal
      (s!"The test of a launch of the kernel `{kernelName}` at `{pi.real}` to its output `0`, on the operands " ++
        "themselves: the parameters, the numbers of scalars of the buffers, the extents of the grid, the number " ++
        "of scalars of the output (`Host.testTextP`).") (inline := true)
  withLocalDecls pDecls fun ps => withLocalDecls nDecls fun ns => do
  let xDecls : Array (Name × BinderInfo × (Array Lean.Expr → TermElabM Lean.Expr)) :=
    (Array.range nbufs).map fun j => (Name.mkSimple s!"x{j}", BinderInfo.default, fun _ => tensorTy ns[j]!)
  withLocalDecls xDecls fun xs => withLocalDecls gDecls fun gs => do
  let sx (e : Lean.Expr) : TermElabM Term := Term.exprToSyntax e
  let psS ← ps.mapM sx
  let xsS ← xs.mapM sx
  let gsS ← gs.mapM sx
  -- the tuples and the list that specify the launch
  let mut paramsS : Term ← `(())
  for p in psS.reverse do
    paramsS ← `(($p, $paramsS))
  let mut insS : Term ← `(())
  for x in xsS.reverse do
    insS ← `((NumLean.KernelLang.AnyBuf.ofTensor $x, $insS))
  let gdimsS : Term ← `([$gsS,*])
  -- typed with the kernel as the compiled kernel holds it (`c.k`), as the launches of `Host.Compiled` are: the
  -- terms below then agree with the statements of `Host/CompiledLemmas.lean` as they are written, and only the
  -- kernel of Lean unfolds the kernel
  let cE := mkConst compiledName
  let kE ← mkAppM ``Host.Compiled.k #[cE]
  let litE ← mkAppM ``Host.Compiled.lit #[cE]
  let sigE := mkApp (mkConst ``Kernel.sig) kE
  let paramsE ← elabFull paramsS (some (← mkAppM ``Env #[R, mkApp (mkConst ``Sig.params) sigE]))
  let insE ← elabFull insS (some (← mkAppM ``Ins #[R, mkApp (mkConst ``Sig.bufs) sigE]))
  -- the same tuples typed with the kernel constant, for the statements a user reads
  let sigK := mkApp (mkConst ``Kernel.sig) K
  let paramsK ← elabFull paramsS (some (← mkAppM ``Env #[R, mkApp (mkConst ``Sig.params) sigK]))
  let insK ← elabFull insS (some (← mkAppM ``Ins #[R, mkApp (mkConst ``Sig.bufs) sigK]))
  let gdimsE ← elabFull gdimsS (some (← mkAppM ``List #[nat]))
  let all := ps ++ ns ++ xs ++ gs
  -- the equation of the test: reflexivity, by the kernel of Lean
  let testPEqName := nm s!"testP{tag}_eq"
  withLocalDeclD `m nat fun m => withLocalDeclD `proved (mkConst ``Bool) fun pr => do
    let lhs := mkAppN (mkConst testPName) (ps ++ ns ++ gs ++ #[m, pr])
    -- over variables of the types of the tuples, so that the scalar is read from their types also for a kernel
    -- whose parameters and buffers do not mention it
    let envTy ← mkAppM ``Env #[R, mkApp (mkConst ``Sig.params) sigE]
    let insTy ← mkAppM ``Ins #[R, mkApp (mkConst ``Sig.bufs) sigE]
    let rhs ← withLocalDeclD `params envTy fun pf => withLocalDeclD `ins insTy fun inf => do
        let e ← mkAppM ``Host.Plan.test #[litE, kE, pf, inf, gdimsE, mkNatLit 0, m, pr]
        pure (e.replaceFVars #[pf, inf] #[paramsE, insE])
    addThm testPEqName (← mkForallFVars (all ++ #[m, pr]) (← mkEq lhs rhs))
      (← mkLambdaFVars (all ++ #[m, pr]) (← mkEqRefl lhs))
      (s!"The test `{testPName}` on the operands is `Host.Plan.test` of the literal of `{compiledName}` on the launch " ++
        "of those operands: by reflexivity.")
  -- the calls on the operands
  let toU (e : Lean.Expr) : Lean.Expr := mkApp (mkConst ``Nat.toUSize) e
  let ngE ← elabFull (← `(NumLean.KernelLang.axesSize $gdimsS)) (some nat)
  let ngE ← whnfR ngE
  let ngE ← (do
    -- `axesSize [g0, …]` unfolded: a product of the extents
    let rec go (i : Nat) : MetaM Lean.Expr := do
      if i + 1 ≥ rank then pure (gs[i]?.getD (mkNatLit 1))
      else mkAppM ``HMul.hMul #[gs[i]!, ← go (i + 1)]
    if rank = 0 then pure ngE else go 0)
  -- an empty storage, built once: the argument of a buffer that is not passed (the one an update in place stores to)
  let noBufName := nm s!"noBuf{tag}"
  addDef noBufName Rs (← mkAppOptM ``Inhabited.default #[Rs, none])
    s!"An empty storage of `{pi.real}`, built once: what a call on the operands of `{kernelName}` passes for the buffer that an update in place stores to." (noinline := true)
  let zero := mkNatLit 0
  -- the team word of a launch on the operands: `1` (the calling thread); passed to the text of a parallel kernel
  let one := mkNatLit 1
  let teamArg : Array Lean.Expr := if par then #[toU one] else #[]
  let mkCallP (name fn : Name) (which : Name) : TermElabM Name := do
    let eqName := name.appendAfter "_eq"
    withLocalDeclD `out Rs fun out => withLocalDeclD `m nat fun m => withLocalDeclD `inp nat fun inp =>
        withLocalDeclD `flag (mkConst ``UInt8) fun flag => do
      let argEs ← args.toArray.mapM fun (a : Host.Arg) => do
        match a with
        | .bufReal i =>
          let skip ← mkEq (mkApp2 (mkConst ``Nat.beq) inp (mkNatLit i)) (mkConst ``Bool.true)
          mkAppM ``ite #[skip, mkConst noBufName, ← mkAppM ``NumLean.Tensor.data #[xs[i]!]]
        | .size i => pure (toU ns[i]!)
        | .dim i a => pure (toU (if a = 0 then ns[i]! else mkNatLit 1))
        | .groups => pure (toU ngE)
        | .gdim a => pure (toU (gs[a]?.getD (mkNatLit 1)))
        | .real i _ => pure ps[i]!
        | .int i _ => pure (mkApp (mkConst ``Int64.ofInt) ps[i]!)
        | _ => throwError "kernel_extern: internal error: `{base}` has an argument that a launch on the operands cannot give"
      let head := #[out, toU m, toU zero, toU inp, flag]
      let relNone := mkConst ``Host.Release.none
      let body := mkAppN (mkConst fn) (head ++ #[relNone] ++ argEs ++ teamArg)
      let bs := #[out, m, inp, flag] ++ all
      addDef name (← mkForallFVars bs Rs) (← mkLambdaFVars bs body)
        (s!"The call of `{fn}` on the operands of a launch of `{kernelName}` to its output `0`: the output " ++
          "buffer, its number of scalars, the number of the input it is the storage of, the flag, the " ++
          "parameters, the tensors of the buffers, the extents of the grid. No tuple is read.") (inline := true)
      -- its equation: the call that reads the tuples of the same launch, up to what the C releases
      let lhs := mkAppN (mkConst name) bs
      let callAt ← mkAppM ``Host.Compiled.callAt #[cE, mkConst which]
      let rhs := mkAppN callAt #[out, m, zero, inp, flag, paramsE, insE, gdimsE, one]
      let relOf ← mkAppM ``Host.Release.of #[insE]
      let f ← withLocalDeclD `s (mkConst ``Host.Release) fun s =>
        mkLambdaFVars #[s] (mkAppN (mkConst fn) (head ++ #[s] ++ argEs ++ teamArg))
      let prf ← mkCongrArg f (mkApp2 (mkConst ``Host.Lemmas.release_eq) relNone relOf)
      addThm eqName (← mkForallFVars bs (← mkEq lhs rhs)) (← mkLambdaFVars bs prf)
        (s!"The call `{name}` on the operands is the call of that text of `{compiledName}` on the tuples of the same launch " ++
          "(`Host.Compiled.callAt`): the arguments are the same by definition, up to what the C releases (`Host.Lemmas.release_eq`).")
    pure eqName
  let whichNames := #[``Host.Compiled.Which.c32, ``Host.Compiled.Which.c64]
  let wwhichNames := #[``Host.Compiled.Which.w32, ``Host.Compiled.Which.w64]
  let mut cps : Array (Name × Name) := #[]
  for i in [0:2] do
    let name := nm s!"callP{tag}i{widths[i]!.2}"
    let eqn ← mkCallP name cNames[i]! whichNames[i]!
    cps := cps.push (name, eqn)
  let mut wps : Array (Name × Name) := #[]
  for i in [0:2] do
    let name := nm s!"callP{tag}i{widths[i]!.2}w"
    -- without a second build, the text of the package's build: what `Host.Compiled.callAt` gives
    let eqn ← mkCallP name (if wNames.size == 2 then wNames[i]! else cNames[i]!) wwhichNames[i]!
    wps := wps.push (name, eqn)
  -- the four calls of an update in place, without the tensor of the buffer it stores into: that buffer is
  -- the output buffer (an empty storage is passed for it), and its tensor is not an argument, so that the
  -- caller, which hands the output buffer over, holds it alone
  let allIn := if nbufs > 0 then ps ++ ns ++ xs.extract 1 xs.size ++ gs else all
  let mkCallPIn (name fn : Name) (which : Name) : TermElabM (Name × Name) := do
    let eqName := name.appendAfter "_eq"
    withLocalDeclD `out Rs fun out => withLocalDeclD `m nat fun m =>
        withLocalDeclD `flag (mkConst ``UInt8) fun flag => do
      let argEs (gen : Bool) : TermElabM (Array Lean.Expr) := args.toArray.mapM fun (a : Host.Arg) => do
        match a with
        | .bufReal i =>
          if gen then
            let skip ← mkEq (mkApp2 (mkConst ``Nat.beq) zero (mkNatLit i)) (mkConst ``Bool.true)
            mkAppM ``ite #[skip, mkConst noBufName, ← mkAppM ``NumLean.Tensor.data #[xs[i]!]]
          else if i = 0 then pure (mkConst noBufName)
          else mkAppM ``NumLean.Tensor.data #[xs[i]!]
        | .size i => pure (toU ns[i]!)
        | .dim i a => pure (toU (if a = 0 then ns[i]! else mkNatLit 1))
        | .groups => pure (toU ngE)
        | .gdim a => pure (toU (gs[a]?.getD (mkNatLit 1)))
        | .real i _ => pure ps[i]!
        | .int i _ => pure (mkApp (mkConst ``Int64.ofInt) ps[i]!)
        | _ => throwError "kernel_extern: internal error: `{base}` has an argument that a launch on the operands cannot give"
      let head := #[out, toU m, toU zero, toU zero, flag]
      let relNone := mkConst ``Host.Release.none
      let body := mkAppN (mkConst fn) (head ++ #[relNone] ++ (← argEs false) ++ teamArg)
      let bs := #[out, m, flag] ++ allIn
      addDef name (← mkForallFVars bs Rs) (← mkLambdaFVars bs body)
        (s!"The call of `{fn}` on the operands of an update in place of `{kernelName}`: the output buffer (the " ++
          "storage of the first buffer, which is not read through its tensor), its number of scalars, the flag, " ++
          "the parameters, the tensors of the other buffers, the extents of the grid. No tuple is read.")
        (inline := true)
      -- its equation, for every tensor of the first buffer: the call that reads the tuples of the launch
      let full := #[out, m, flag] ++ all
      let lhs := mkAppN (mkConst name) bs
      let callAt ← mkAppM ``Host.Compiled.callAt #[cE, mkConst which]
      let rhs := mkAppN callAt #[out, m, zero, zero, flag, paramsE, insE, gdimsE, one]
      let relOf ← mkAppM ``Host.Release.of #[insE]
      let gen ← argEs true
      let f ← withLocalDeclD `s (mkConst ``Host.Release) fun s =>
        mkLambdaFVars #[s] (mkAppN (mkConst fn) (head ++ #[s] ++ gen ++ teamArg))
      let prf ← mkExpectedTypeHint (← mkCongrArg f (mkApp2 (mkConst ``Host.Lemmas.release_eq) relNone relOf))
        (← mkEq lhs rhs)
      addThm eqName (← mkForallFVars full (← mkEq lhs rhs)) (← mkLambdaFVars full prf)
        (s!"The call `{name}` is the call of that text of `{compiledName}` on the tuples of the update in place " ++
          "(`Host.Compiled.callAt`), whatever the tensor of the first buffer: the arguments are the same by " ++
          "definition, up to what the C releases (`Host.Lemmas.release_eq`).")
    pure (name, eqName)
  let mut cis : Array (Name × Name) := #[]
  if nbufs > 0 then
    for i in [0:2] do
      cis := cis.push (← mkCallPIn (nm s!"callPIn{tag}i{widths[i]!.2}") cNames[i]! whichNames[i]!)
    for i in [0:2] do
      cis := cis.push (← mkCallPIn (nm s!"callPIn{tag}i{widths[i]!.2}w")
        (if wNames.size == 2 then wNames[i]! else cNames[i]!) wwhichNames[i]!)
  -- the call of the C for a verdict: a function of its own, of the verdict, the output buffer and the operands.
  -- The launch calls it with every argument (no function is a value): a launch whose code the compiler shares
  -- between branches (a join point) then passes no closure and boxes no scalar
  let verdict := mkConst ``Host.Verdict
  -- the tensors of the operands are borrowed; the output buffer is owned (the C stores into it without a copy
  -- when the caller holds it alone)
  let borrowAt (first count total : Nat) (e : Lean.Expr) : Lean.Expr := Id.run do
    let rec borrowGo (e : Lean.Expr) (i : Nat) (fuel : Nat) : Lean.Expr :=
      match fuel, e with
      | 0, e => e
      | fuel + 1, .forallE n d b bi =>
        .forallE n (if first ≤ i && i < first + count then markBorrowed d else d) (borrowGo b (i + 1) fuel) bi
      | fuel + 1, .lam n d b bi =>
        .lam n (if first ≤ i && i < first + count then markBorrowed d else d) (borrowGo b (i + 1) fuel) bi
      | _, e => e
    return borrowGo e 0 total
  let mkCallV (name : Name) (ops : Array Lean.Expr) (nx : Nat) (fs : Array Name) (inpLit : Option Nat) :
      TermElabM Unit := do
    withLocalDeclD `v verdict fun v => withLocalDeclD `out Rs fun out => withLocalDeclD `m nat fun m => do
      let fn (n : Name) : TermElabM Lean.Expr :=
        withLocalDeclD `flag (mkConst ``UInt8) fun flag => withLocalDeclD `out Rs fun out =>
          mkLambdaFVars #[flag, out] (mkAppN (mkConst n) ((match inpLit with
            | some i => #[out, m, mkNatLit i, flag]
            | none => #[out, m, flag]) ++ ops))
      let body ← mkAppM ``Host.Compiled.plain #[cE, v, ← fn fs[0]!, ← fn fs[1]!, ← fn fs[2]!, ← fn fs[3]!, out]
      let bs := #[v, out, m] ++ ops
      let first := 3 + ps.size + ns.size
      addDef name (borrowAt first nx bs.size (← mkForallFVars bs Rs)) (borrowAt first nx bs.size (← mkLambdaFVars bs body))
        (s!"The call of the C of `{kernelName}` at `{pi.real}` for a verdict, on the operands of a launch: " ++
          "`Host.Compiled.plain` of the four calls on the operands. A function of its own, called with every " ++
          "argument.") (noinline := true)
  let callVName := nm s!"callV{tag}"
  mkCallV callVName all xs.size #[cps[0]!.1, cps[1]!.1, wps[0]!.1, wps[1]!.1] (some nbufs)
  let callVInName := nm s!"callVIn{tag}"
  if nbufs > 0 then
    mkCallV callVInName allIn (xs.size - 1) (cis.map (·.1)) none
  -- the launches that do not run the C: functions of their own, so that a launch builds no tuple
  let testColdName := nm s!"testCold{tag}"
  withLocalDeclD `m nat fun m => do
    let v ← mkAppM ``Host.Compiled.test #[cE, paramsE, insE, gdimsE, zero, m, mkConst ``Bool.false]
    addDef testColdName (← mkForallFVars (all ++ #[m]) verdict) (← mkLambdaFVars (all ++ #[m]) v)
      (s!"The test of a launch of `{kernelName}` on its operands by `Host.Compiled.test` on the tuples of the " ++
        s!"launch: what `{base}.launch{tag}` asks when the literal of the plan is not the plan.") (noinline := true)
  let slowName := nm s!"slowP{tag}"
  withLocalDecl `m .implicit nat fun m => do
    let tT ← tensorTy m
    withLocalDeclD `init tT fun init => do
      -- a typed launch into the JIT: the interpreter as a backend (`Host.Jit.slowLarge`: silent up to
      -- `semanticsSmall` work items, as on `main`); a precompiled launch: the stop of `Host.Compiled.slowAt`
      let v ← if jitSite.isSome then mkAppM ``Host.Jit.slowLarge #[cE, paramsE, insE, gdimsE, zero, init]
        else mkAppM ``Host.Compiled.slowAt #[cE, paramsE, insE, gdimsE, zero, init, mkConst ``Bool.false]
      addDef slowName (← mkForallFVars (all ++ #[m, init]) tT) (← mkLambdaFVars (all ++ #[m, init]) v)
        (if jitSite.isSome then
          s!"The launch of `{kernelName}` on its operands without compiled code: the interpreter as a backend " ++
            "(`Host.Jit.slowLarge` on the tuples of the launch)."
        else
          s!"The launch of `{kernelName}` on its operands that runs the semantics (`Host.Compiled.slowAt` on the " ++
            "tuples of the launch).") (noinline := true)
  -- the launches
  let mkLaunch (name : Name) (inPlace : Bool) (mE initE : Lean.Expr) (binders : Array Lean.Expr) (doc : String) :
      TermElabM Unit := do
    let inpLit := if inPlace then 0 else nbufs
    let tT ← tensorTy mE
    let inpE := mkNatLit inpLit
    -- a launch on the operands has no proof of `Kernel.CallsPre`: the test with `proved := false`
    let noProof := mkConst ``Bool.false
    let testPApp := mkAppN (mkConst testPName) (ps ++ ns ++ gs ++ #[mE, noProof])
    let testPEqApp := mkAppN (mkConst testPEqName) (all ++ #[mE, noProof])
    let testColdApp := mkAppN (mkConst testColdName) (all ++ #[mE])
    let okApp := mkApp (mkConst okName) (mkConst ``Unit.unit)
    let t ← mkAppM ``ite #[← mkEq okApp (mkConst ``Bool.true), testPApp, testColdApp]
    let hcold ← mkExpectedTypeHint (← mkEqRefl testColdApp)
      (← mkEq testColdApp (← mkAppM ``Host.Compiled.test #[cE, paramsE, insE, gdimsE, zero, mE, noProof]))
    -- stated for the direct call of `okName`: that this is the field `litOK` of the compiled kernel is for the
    -- kernel of Lean (the elaborator would unfold the comparison of the plans)
    let ht ← mkExpectedTypeHint (← mkAppM ``Host.Compiled.Lemmas.test_plain
        #[cE, paramsE, insE, gdimsE, mE, noProof, testPApp, testPEqApp, testColdApp, hcold])
      (← mkEq t (← mkAppM ``Host.Compiled.test #[cE, paramsE, insE, gdimsE, zero, mE, noProof]))
    -- the four calls and their equations, as functions of the flag and of the output buffer
    -- the update in place calls the texts without the tensor of its first buffer (`callPIn<p>…`, `callVIn<p>`)
    let fn (n : Name) : TermElabM Lean.Expr :=
      withLocalDeclD `flag (mkConst ``UInt8) fun flag => withLocalDeclD `out Rs fun out =>
        mkLambdaFVars #[flag, out] (mkAppN (mkConst n)
          (if inPlace then #[out, mE, flag] ++ allIn else #[out, mE, inpE, flag] ++ all))
    let fnEq (n : Name) : TermElabM Lean.Expr :=
      withLocalDeclD `flag (mkConst ``UInt8) fun flag => withLocalDeclD `out Rs fun out =>
        mkLambdaFVars #[flag, out] (mkAppN (mkConst n)
          (if inPlace then #[out, mE, flag] ++ all else #[out, mE, inpE, flag] ++ all))
    let calls := if inPlace then cis else #[cps[0]!, cps[1]!, wps[0]!, wps[1]!]
    let f32 ← fn calls[0]!.1
    let f64 ← fn calls[1]!.1
    let fw32 ← fn calls[2]!.1
    let fw64 ← fn calls[3]!.1
    let callV := mkConst (if inPlace then callVInName else callVName)
    let vOps := if inPlace then allIn else all
    let run ← withLocalDeclD `v verdict fun v => withLocalDeclD `out Rs fun out => do
      mkLambdaFVars #[v, out] (mkAppN callV (#[v, out, mE] ++ vOps))
    -- `callV<p>` unfolds to `Host.Compiled.plain` of the four calls: the equation of `plain`, at the type of `run`
    let hrun ← withLocalDeclD `v verdict fun v => do
      let prf ← mkAppM ``Host.Compiled.Lemmas.plain_eq
        #[cE, v, mE, zero, inpE, paramsE, insE, gdimsE, f32, f64, fw32, fw64,
          ← fnEq calls[0]!.2, ← fnEq calls[1]!.2, ← fnEq calls[2]!.2, ← fnEq calls[3]!.2]
      let lhs ← withLocalDeclD `out Rs fun out =>
        mkLambdaFVars #[out] (mkAppN callV (#[v, out, mE] ++ vOps))
      let rhs ← withLocalDeclD `out Rs fun out => do
        mkLambdaFVars #[out] (← mkAppM ``Host.Compiled.callOf
          #[cE, v, out, mE, zero, inpE, ← mkAppM ``Host.Verdict.flag #[v], paramsE, insE, gdimsE, mkNatLit 1])
      mkLambdaFVars #[v] (← mkExpectedTypeHint prf (← mkEq lhs rhs))
    let slowAtApp ← mkAppM ``Host.Compiled.slowAt #[cE, paramsE, insE, gdimsE, zero, initE, noProof]
    -- the launch without the C, a function of its own on the operands (no tuple built on the path of the launch):
    -- at a typed launch into the JIT it is `Host.Jit.slowLarge` (the interpreter as a backend), equal to `slowAt`
    let slowApp := mkAppN (mkConst slowName) (all ++ #[mE, initE])
    let hslow ← match jitSite with
      | some _ => do
        mkExpectedTypeHint (← mkAppM ``Host.Jit.Lemmas.slowLarge_eq #[cE, paramsE, insE, gdimsE, zero, initE])
          (← mkEq slowApp slowAtApp)
      | none => mkExpectedTypeHint (← mkEqRefl slowApp) (← mkEq slowApp slowAtApp)
    let slow ← withLocalDeclD `u (mkConst ``Unit) fun u => mkLambdaFVars #[u] slowApp
    let lArgs := #[cE, paramsE, insE, gdimsE, zero, inpE, initE, t, ht, run, hrun, slow, hslow]
    let body ← mkAppM ``Host.Compiled.runOnOperands lArgs
    -- a typed launch into the JIT: the launch when the call site has a body, the semantics otherwise
    let body ← match jitSite with
      | some site => do
        let fast ← withLocalDeclD `u (mkConst ``Unit) fun u => mkLambdaFVars #[u] body
        let hEq ← mkAppM ``Host.Jit.Lemmas.runOnOperands_eq_slow lArgs
        mkAppM ``Host.Jit.withBody #[mkConst site, mkConst pi.prec, fast, slow, hEq]
      | none => pure body
    addDef name (← mkForallFVars binders tT) (← mkLambdaFVars binders body) doc (inline := true)
    -- its equation: the reference
    let lhs := mkAppN (mkConst name) binders
    let rhs ← mkAppM ``Kernel.evalTensorAt #[K, paramsK, insK, gdimsE, zero, initE]
    let prf ← mkAppM ``Host.Compiled.Lemmas.runOnOperands_eq lArgs
    -- `Host.Jit.withBody` is its first value by definition: the same proof, for the kernel of Lean
    let prf ← if jitSite.isSome then mkExpectedTypeHint prf (← mkEq lhs rhs) else pure prf
    addThm (name.appendAfter "_eq") (← mkForallFVars binders (← mkEq lhs rhs))
      (← mkLambdaFVars binders prf)
      s!"The launch `{name}` on the operands is the reference semantics of `{kernelName}` (`Host.Compiled.Lemmas.runOnOperands_eq`)."
  withLocalDecl `m .implicit nat fun m => do
    let tT ← tensorTy m
    withLocalDeclD `init tT fun init =>
      mkLaunch (nm s!"launch{tag}") false m init (all ++ #[m, init])
        (s!"**The launch of the kernel `{kernelName}` at `{pi.real}` on its operands**: the parameters, the " ++
          "tensors of the buffers, the extents of the grid, and the contents `init` of the output `0`, which no " ++
          "input shares. The straight-line test of the launch on these operands, then one call of the C; no " ++
          "tuple, list or closure is built (`Host.Compiled.runOnOperands`). Logically the reference semantics " ++
          s!"(`{base}.launch{tag}_eq`).")
  if nbufs > 0 then
    mkLaunch (nm s!"launchIn{tag}") true ns[0]! xs[0]! all
      (s!"**The update in place of the kernel `{kernelName}` at `{pi.real}` on its operands**: the first buffer " ++
        "is the output `0`, and the C reads and stores into it when the caller holds it alone. As " ++
        s!"`{base}.launch{tag}`. Logically the reference semantics from the contents of that buffer " ++
        s!"(`{base}.launchIn{tag}_eq`); that the launch may store in place is the caller's proof " ++
        "(`Kernel.InPlace`, the hypothesis (4) of `Host.Compiled.trustedCall`).")

/-- **The certificates that `@[kernel_extern]` issued** (`B.cert<p>`, one `extern` per compiled kernel and
precision), in this module and in every module it imports: what `#check_host_certificates` compares the trusted
constants of the type `Host.Cert` with. -/
initialize issuedCerts : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := NameSet.insert
    addImportedFn := fun as => as.foldl (fun s a => a.foldl NameSet.insert s) {} }

/-- `Prod.fst (a, b)` replaced by `a` everywhere (what is left of the argument tuple `(x, ())` of a precondition
after reduction). -/
def cleanFst (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun t => pure <|
    if t.isAppOfArity ``Prod.fst 3 && t.appArg!.isAppOfArity ``Prod.mk 4 then .done t.appArg!.appFn!.appArg!
    else .continue)

/-- **The facts about the launch obligation of one kernel** `K` (the constant `base.kernel`): `base.hasPre_eq`,
whether it calls a primitive with a precondition (`Kernel.hasPre`, by reflexivity: checked by the kernel of Lean),
and, when it does and every such call is on a load of a real input buffer (`Kernel.preLoads`),
`base.callsPre_of_loads`: the launch obligation from one hypothesis per call, "every read of its buffer satisfies
its precondition", spelled out (`Kernel.Lemmas.callsPre_of_preLoads`). -/
def addPreFacts (base kernelName : Name) : TermElabM Unit := do
  let K := mkConst kernelName
  let hasPre ← evalAs Bool (mkApp (mkConst ``Kernel.hasPre) K)
  let hasPreE := toExpr hasPre
  addThm (base ++ `hasPre_eq) (← mkEq (mkApp (mkConst ``Kernel.hasPre) K) hasPreE) (← mkEqRefl hasPreE)
    (s!"Whether the kernel `{kernelName}` calls a primitive with a precondition (`Kernel.hasPre`): " ++
      (if hasPre then "it does, so its launches need a proof of `Kernel.CallsPre` (`runAtPre`, `runPre`, …)."
       else "it does not, so `Kernel.Lemmas.callsPre_of_hasPre` gives the launch obligation."))
  unless hasPre do return
  unless ← evalAs Bool (← mkAppM ``Option.isSome #[mkApp (mkConst ``Kernel.preLoads) K]) do return
  -- the entries, reduced to a list literal
  let pl ← whnf (mkApp (mkConst ``Kernel.preLoads) K)
  unless pl.isAppOfArity ``Option.some 2 do return
  let mut rest ← whnf pl.appArg!
  let mut entries : Array (Lean.Expr × Lean.Expr) := #[]
  while rest.isAppOfArity ``List.cons 3 do
    let e ← whnf rest.appFn!.appArg!
    unless e.isAppOfArity ``PreLoad.mk 3 do return
    entries := entries.push (← whnf e.appFn!.appArg!, e.appArg!)
    rest ← whnf rest.appArg!
  unless rest.isAppOfArity ``List.nil 1 do return
  let thm := ``Kernel.Lemmas.callsPre_of_preLoads
  let thmTy ← inferType (mkConst thm)
  forallBoundedTelescope thmTy (some 4) fun rs _ => do
    let bufsTy ← mkAppM ``Sig.bufs #[mkApp (mkConst ``Kernel.sig) K]
    let plTy ← mkAppM ``PreLoad #[bufsTy]
    let lsE ← mkListLit plTy (entries.toList.map fun (b, pre) => mkApp3 (mkConst ``PreLoad.mk) bufsTy b pre)
    let h ← mkExpectedTypeHint (← mkEqRefl (mkApp (mkConst ``Kernel.preLoads) K))
      (← mkEq (mkApp (mkConst ``Kernel.preLoads) K) (← mkAppM ``Option.some #[lsE]))
    let partial_ := mkAppN (mkConst thm) (rs ++ #[K, lsE, h])
    forallBoundedTelescope (← inferType partial_) (some 3) fun pbg _ => do
      let bufs := pbg[1]!
      -- the hypothesis of an entry, `∀ j, pre (read of its buffer at j)`, reduced
      let hypOf (b pre : Lean.Expr) : TermElabM Lean.Expr :=
        withLocalDeclD `j (mkConst ``Int) fun j => do
          let rd ← mkAppM ``BufView.read #[← mkAppM ``Bufs.get #[b, bufs], j]
          let p ← whnf (mkAppN pre (rs ++ #[rd]))
          let p ← Meta.reduce p (skipTypes := true) (skipProofs := true)
          mkForallFVars #[j] (← cleanFst p)
      let mut hyps : Array Lean.Expr := #[]
      let mut idxOf : Array Nat := #[]
      for (b, pre) in entries do
        let t ← hypOf b pre
        match hyps.findIdx? (· == t) with
        | some i => idxOf := idxOf.push i
        | none => idxOf := idxOf.push hyps.size; hyps := hyps.push t
      let hDecls : Array (Name × BinderInfo × (Array Lean.Expr → TermElabM Lean.Expr)) :=
        hyps.mapIdx fun i t => (Name.mkSimple s!"h{i}", BinderInfo.default, fun _ => pure t)
      withLocalDecls hDecls fun hs => do
        -- `∀ l ∈ ls, ∀ j, l.pre ((bufs.get l.b).read j)`, from the hypotheses, entry by entry
        let motive ← withLocalDeclD `l plTy fun l => do
          withLocalDeclD `j (mkConst ``Int) fun j => do
            let rd ← mkAppM ``BufView.read #[← mkAppM ``Bufs.get #[← mkAppM ``PreLoad.b #[l], bufs], j]
            let body := mkAppN (← mkAppM ``PreLoad.pre #[l]) (rs ++ #[rd])
            mkLambdaFVars #[l] (← mkForallFVars #[j] body)
        let rec build (i : Nat) (es : List Lean.Expr) : TermElabM Lean.Expr := do
          match es with
          | [] => mkAppOptM ``List.forall_mem_nil #[plTy, motive]
          | e :: es =>
            let tl ← build (i + 1) es
            let iff ← mkAppOptM ``List.forall_mem_cons #[plTy, motive, e, ← mkListLit plTy es]
            mkAppM ``Iff.mpr #[iff, ← mkAppM ``And.intro #[hs[idxOf[i]!]!, tl]]
        let hb ← build 0 (entries.toList.map fun (b, pre) => mkApp3 (mkConst ``PreLoad.mk) bufsTy b pre)
        let concl ← inferType (mkAppN partial_ (pbg ++ #[hb]))
        let ty ← mkForallFVars (rs ++ pbg ++ hs) concl
        let val ← mkLambdaFVars (rs ++ pbg ++ hs) (mkAppN partial_ (pbg ++ #[hb]))
        addThm (base ++ `callsPre_of_loads) ty val
          (s!"**The launch obligation of `{kernelName}` from its buffers**: every call of a primitive with a " ++
            "precondition is on a load of a real input buffer, and each hypothesis says that every read of that " ++
            "buffer (its elements and `0`, what a read outside gives) satisfies the precondition of the call " ++
            "(`Kernel.Lemmas.callsPre_of_preLoads`).")

/-- **The declarations of one kernel** `kTerm`, under the name `base` (see the module documentation). Returns
the constants `base.compiled32` and `base.compiled64`. -/
def addMember (base : Name) (kTerm : Lean.Expr) (opts : Opts) : TermElabM (List Name) := do
  -- the errors first: nothing is declared for a kernel that cannot be compiled
  let issues ← evalAs (List String) (mkApp (mkConst ``Host.textIssues) kTerm)
  unless issues.isEmpty do
    throwError "kernel_extern: `{base}` cannot be compiled to C on the host. It has: {"; ".intercalate issues}."
  unless ← evalAs Bool (← mkAppM ``Option.isSome #[mkApp (mkConst ``Kernel.bound) kTerm]) do
    throwError "kernel_extern: the integers of `{base}` have no bound (`Kernel.bound` is `none`: see `Machine/Bound.lean` for what the analysis does not bound), so no launch of it could run the C."
  let kernelName := base ++ `kernel
  addDef kernelName (mkConst ``Kernel) kTerm s!"The kernel that `@[kernel_extern]` compiled as `{base}`."
  -- whether its launches need a proof of the launch obligation, and that proof from its buffers
  deep (addPreFacts base kernelName)
  let K := mkConst kernelName
  let args ← evalAs (List Host.Arg) (mkApp (mkConst ``Host.args) K)
  let plain ← evalAs (List String) (mkApp (mkConst ``Host.plainSig) K)
  -- the plan, computed at the first launch
  let planName := base ++ `plan
  let planTy := mkForall `u .default (mkConst ``Unit) (mkConst ``Host.Plan)
  let planVal := mkLambda `u .default (mkConst ``Unit) (mkApp (mkConst ``Host.Plan.of) K)
  addDef planName planTy planVal s!"The plan of the kernel `{kernelName}` (`Host.Plan.of`), computed at its first launch."
  -- the plan as a literal, and whether the literal is the plan (compared at the first launch)
  let planE := mkApp (mkConst ``Host.Plan.of) K
  let litName := base ++ `lit
  let litVal ← elabText s!"the plan of `{base}`" (← evalAs String (mkApp (mkConst ``Host.planText) planE))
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
  let testText ← evalAs String (mkApp2 (mkConst ``Host.testText) planE (toExpr (toString kernelName)))
  -- whether the CPU that runs has the target of the second build
  let cpuName := base ++ `cpu
  if let some t := opts.wide then
    let ty := mkForall `u .default (mkConst ``Unit) (mkConst ``Bool)
    let rawName := cpuName ++ `raw
    addExtern rawName ty (mkLambda `u .default (mkConst ``Unit) (mkConst ``Bool.false)) (Host.cpuSupports t)
      s!"The CPU that runs has the target `{t}`: the question to the run time of the C compiler. Logically an unspecified constant. It is called through `{cpuName}`."
    addDef cpuName ty
      (mkLambda `u .default (mkConst ``Unit) (mkApp (mkConst rawName) (.bvar 0)))
      s!"The CPU that runs has the target `{t}` (`{rawName}`, in a function of its own, which the interpreter of Lean calls in the compiled code of the module). Logically an unspecified constant."
      (noinline := true)
  let usize := mkConst ``USize
  -- the call site of the typed launches into the JIT (`Host.Jit.Prepared.ofKernel`: the text, its key and the body
  -- computed from the kernel at the first launch)
  let siteName := base ++ `jitSite
  let jitPrecs := (precsOf opts).filter fun pi => opts.jit.contains pi.tag
  unless jitPrecs.isEmpty do
    if plain.isEmpty then
      throwError "kernel_extern: `{base}`: a typed launch into the JIT (`jit`) needs a kernel with a plain signature (`Host.plainSig`)"
    let siteTy := mkApp (mkConst ``Host.Jit.Prepared) K
    let siteVal := mkAppN (mkConst ``Host.Jit.Prepared.ofKernel) #[K, toExpr (toString base)]
    addDef siteName siteTy siteVal
      (s!"The call site of the typed launches into the JIT of `{kernelName}`: the kernel prepared " ++
        "(`Host.Jit.Prepared.ofKernel`), with the cell of its bodies.")
  let mut out : List Name := []
  for pi in precsOf opts do
    let R := mkConst pi.real
    let callTy ← instantiateMVars (← mkAppOptM ``Host.Call #[K, R, none, none, none, none, none])
    let Rs := callTy.getAppArgs[2]!
    let bufOf (n : Name) : TermElabM Lean.Expr := do
      let t ← Term.elabType (← `(NumLean.Buffer $(mkCIdent n)))
      Term.synthesizeSyntheticMVarsNoPostponing
      instantiateMVars t
    let mut calls : Array Name := #[]
    let mut wcalls : Array Name := #[]
    let mut cNames : Array Name := #[]
    let mut wNames : Array Name := #[]
    let jitHere := opts.jit.contains pi.tag
    -- a typed launch into the JIT: the team word as for a parallel kernel, and the cell of the call site
    let par := opts.parallel || jitHere
    for (wn, wtag) in widths do
      let cName := base ++ Name.mkSimple s!"c{pi.tag}i{wtag}"
      -- a parallel kernel: the function of a range of groups (`Host.bodyText`), exported under a C name of its own,
      -- whose address the driver passes to the pool. `bodyFor wrapper` declares it under the name `wrapper.body`
      let bodyTy := mkForall `ctx .default usize (mkForall `lo .default usize (mkForall `hi .default usize
        (mkConst ``UInt8)))
      let bodyRaw := cName ++ `body ++ `raw
      if opts.parallel && !jitHere then
        let btext ← evalAs String (mkApp4 (mkConst ``Host.bodyText) K (mkConst pi.prec) (mkConst wn)
          (toExpr ([] : List (Nat × Bool))))
        unless Host.holes btext == 3 do
          throwError "kernel_extern: internal error: the text of the body of `{base}` has not three placeholders"
        addExtern bodyRaw bodyTy (mkLambda `ctx .default usize (mkLambda `lo .default usize (mkLambda `hi .default
            usize (mkApp (mkConst ``UInt8.ofNat) (mkNatLit 0)))))
          btext (s!"The C of the groups `lo, …, hi - 1` of a launch of the kernel `{kernelName}` at `{pi.real}` with " ++
            s!"{wtag}-bit integers (`Host.bodyText`), as an inline `extern`. Logically `0`: nothing of the logic calls it.")
      let bodyFor (wrapper : Name) : MetaM String := do
        let sym := bodySymbol (wrapper ++ `body)
        addBodyWrapper (wrapper ++ `body) bodyRaw bodyTy sym
          (s!"The compiled function of the groups of a range of a launch of `{kernelName}` (`{bodyRaw}`), " ++
            s!"exported as the C function `{sym}`, whose address the driver `{wrapper}` hands to the pool of threads.")
        pure sym
      let parArgs := if jitHere then 2 else if opts.parallel then 1 else 0
      let textOf (sym : String) : MetaM String :=
        if jitHere then
          evalAs String (mkApp3 (mkConst ``Host.Jit.trampText) K (mkConst pi.prec) (toExpr (toString base)))
        else if opts.parallel then
          evalAs String (mkApp4 (mkConst ``Host.driverText) K (mkConst pi.prec) (mkConst wn) (toExpr sym))
        else evalAs String (mkApp3 (mkConst ``Host.externText) K (mkConst pi.prec) (mkConst wn))
      let sym ← if opts.parallel && !jitHere then bodyFor cName else pure ""
      let text ← textOf sym
      unless Host.holes text == Host.headArgs + args.length + parArgs do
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
      -- a parallel kernel: the team word, after every argument
      let allTys := #[Rs, usize, usize, usize, mkConst ``UInt8, mkConst ``Host.Release] ++ argTys ++
        (if par then #[usize] else #[])
      let cty := allTys.foldr (fun t acc => mkForall `a .default t acc) Rs
      let cval := allTys.foldr (fun t acc => mkLambda `a .default t acc) (.bvar (allTys.size - 1))
      -- a typed launch into the JIT: the raw `extern` also takes the cell of the call site (borrowed)
      let rawTys := allTys ++ (if jitHere then #[markBorrowed (mkConst ``Host.Jit.Cell)] else #[])
      let rty := rawTys.foldr (fun t acc => mkForall `a .default t acc) Rs
      -- logically: the output as it was given
      let n := rawTys.size
      let rval := rawTys.foldr (fun t acc => mkLambda `a .default t acc) (.bvar (n - 1))
      let rawName := cName ++ `raw
      addExtern rawName rty rval text
        (s!"The C of the kernel `{kernelName}` at `{pi.real}` with {wtag}-bit integers (" ++
          (if jitHere then "`Host.Jit.trampText`: a typed launch into the body that the JIT compiled from its text"
           else if opts.parallel then "`Host.driverText`: the driver of a parallel launch" else "`Host.externText`") ++
          "), as an inline `extern`. Logically an unspecified function; what is assumed of it is stated at " ++
          "`Host.Compiled.trustedCall`.")
      if jitHere then
        let value ← forallTelescope cty fun xs _ => do
          mkLambdaFVars xs (mkAppN (mkConst rawName) (xs.push (← mkAppM ``Host.Jit.Prepared.cellOf #[mkConst siteName])))
        addDef cName cty value
          s!"The compiled function that contains the C of `{rawName}`, with the cell of `{siteName}`." (noinline := true)
      else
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
          let team := xs[8]!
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
              pure (mkAppN (mkConst fn) (#[xs[0]!, toU osize, toU which, toU inp, xs[4]!, ← mkAppM ``Host.Release.of #[ins]] ++ acc ++
                (if par then #[toU team] else #[])))
          mkLambdaFVars xs (← bind 0 #[])
        addDef callName callTy value
          s!"The call of `{fn}` on the arguments of a launch of `{kernelName}` (`Host.Call`)."
      let callName := base ++ Name.mkSimple s!"call{pi.tag}i{wtag}"
      mkCall callName cName
      calls := calls.push callName
      cNames := cNames.push cName
      -- the second build: the same text in a function compiled for the target
      if let some t := (if jitHere then none else opts.wide) then
        let wName := base ++ Name.mkSimple s!"c{pi.tag}i{wtag}w"
        let hty := mkForall `u .default (mkConst ``Unit) (mkConst ``UInt8)
        let hval := mkLambda `u .default (mkConst ``Unit) (mkConst ``UInt8.ofNat |> (mkApp · (mkNatLit 1)))
        addExtern (wName ++ `push ++ `raw) hty hval (Host.pushTarget t)
          s!"The C compiler compiles the functions after this one for the target `{t}` (`Host.pushTarget`)."
        addWrapper (wName ++ `push) (wName ++ `push ++ `raw) hty
          s!"The compiled function before `{wName}`: it switches the target `{t}` on. Never called."
        if opts.parallel then
          -- the driver of the second build hands the body of the second build to the pool: a text of its own
          let wsym ← bodyFor wName
          let wraw := wName ++ `raw
          addExtern wraw cty cval (← textOf wsym)
            (s!"The C of the kernel `{kernelName}` at `{pi.real}` with {wtag}-bit integers, the driver of the build " ++
              s!"for the target `{t}` (`Host.driverText`), as an inline `extern`. Logically an unspecified function; " ++
              "what is assumed of it is stated at `Host.Compiled.trustedCall`.")
          addWrapper wName wraw cty s!"The compiled function that contains the C of `{wraw}`, compiled for the target `{t}`."
        else
          addWrapper wName rawName cty s!"The compiled function that contains the C of `{rawName}`, compiled for the target `{t}`."
        addExtern (wName ++ `pop ++ `raw) hty hval Host.popTarget
          s!"The C compiler compiles the functions after this one for the target of the package again (`Host.popTarget`)."
        addWrapper (wName ++ `pop) (wName ++ `pop ++ `raw) hty
          s!"The compiled function after `{wName}`: it switches the target `{t}` off. Never called."
        let wcallName := base ++ Name.mkSimple s!"call{pi.tag}i{wtag}w"
        mkCall wcallName wName
        wcalls := wcalls.push wcallName
        wNames := wNames.push wName
    -- the test of a launch to the output `0` as straight-line code, and the check that it is the test of the
    -- literal: reflexivity, by the kernel of Lean
    let testName := base ++ Name.mkSimple s!"test{pi.tag}"
    let testTy ← forallTelescopeReducing callTy fun xs _ => do
      mkForallFVars #[xs[5]!, xs[6]!] (← mkArrow (← mkAppM ``List #[mkConst ``Nat])
        (← mkArrow (mkConst ``Nat) (← mkArrow (mkConst ``Bool) (mkConst ``Host.Verdict))))
    let testEqName := base ++ Name.mkSimple s!"test{pi.tag}_eq"
    deep do
      let testVal ← elabText s!"the test of `{base}`" testText testTy
      addDef testName testTy testVal
        (s!"The test of a launch of the kernel `{kernelName}` at `{pi.real}` to its output `0`, as straight-line " ++
          "code (`Host.testText`).")
      let (eqTy, eqVal) ← forallBoundedTelescope testTy (some 5) fun xs _ => do
        let lhs := mkAppN (mkConst testName) xs
        let rhs ← mkAppM ``Host.Plan.test #[mkConst litName, K, xs[0]!, xs[1]!, xs[2]!, mkNatLit 0, xs[3]!, xs[4]!]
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
    let compiledTy ← instantiateMVars (← mkAppOptM ``Host.Compiled #[R, none, none, none, none, none, none])
    let wideStx ← match (if jitHere then none else opts.wide) with
      | some _ =>
        `(some { supported := $(mkCIdent cpuName) (), call32 := $(mkCIdent wcalls[0]!), call64 := $(mkCIdent wcalls[1]!) })
      | none => `(none)
    -- the certificate of the calls: an `extern` whose C is a scalar, of the type that no safe code inhabits
    let wideE ← elabAt wideStx (← mkAppOptM ``Option #[← mkAppOptM ``Host.Wide #[K, R, none, none, none, none, none]])
    let certTy ← instantiateMVars (← mkAppOptM ``Host.Cert
      #[K, R, none, none, none, none, none, none, mkConst calls[0]!, mkConst calls[1]!, wideE])
    let certFnTy := mkForall `u .default (mkConst ``Unit) certTy
    let certVal := mkLambda `u .default (mkConst ``Unit)
      (← mkAppOptM ``Classical.choice #[certTy, ← synthInstance (← mkAppM ``Nonempty #[certTy])])
    let certName := base ++ Name.mkSimple s!"cert{pi.tag}"
    addExtern certName certFnTy (← instantiateMVars certVal) "lean_box(0)"
      (s!"The certificate that the calls `{calls[0]!}`, `{calls[1]!}` are the compiled code of `{kernelName}` at " ++
        s!"`{pi.real}` (`Host.Cert`): an `extern`, the only way to have a value of that type.")
    modifyEnv (issuedCerts.addEntry · certName)
    let stx ← `({ k := $(mkCIdent kernelName), plan := $(mkCIdent planName), plan_eq := rfl,
                  lit := $(mkCIdent litName), litOK := $(mkCIdent okName), litOK_eq := $(mkCIdent okEqName),
                  test0 := $(mkCIdent testName), test0_eq := $(mkCIdent testEqName),
                  call32 := $(mkCIdent calls[0]!), call64 := $(mkCIdent calls[1]!), wide := $wideStx,
                  cert := $(mkCIdent certName) (),
                  name := $(Lean.quote (toString kernelName)) })
    let value ← elabAt stx compiledTy
    addDef compiledName compiledTy value
      s!"The kernel `{kernelName}` with its compiled code at `{pi.real}` (`Host.Compiled`), made by `@[kernel_extern]`."
    out := out ++ [compiledName]
    -- the launches on the operands themselves
    match plain with
    | nb :: rk :: tys =>
      addPlain base kernelName okName compiledName pi R Rs args nb.toNat! rk.toNat!
        (tys.map (· == "int")) planE cNames wNames par (if jitHere then some siteName else none)
    | _ => pure ()
  return out

/-- The kernel of a term of the type `ty`: itself, or its `toKernel`. -/
def toKernel (e ty : Lean.Expr) : MetaM Lean.Expr := do
  let ty ← whnfR ty
  if ty.isConstOf ``Kernel then pure e
  else if ty.isAppOf ``StoreKernel then mkAppM ``StoreKernel.toKernel #[e]
  else if ty.isAppOf ``ElemKernel then mkAppM ``ElemKernel.toKernel #[e]
  else throwError "kernel_extern: expected a `Kernel`, a `StoreKernel` or an `ElemKernel`, got a value of type{indentExpr ty}"

/-- **The entry of the registry** (`Host/Compiled/Registry.lean`): the instance `name : cls K R := ⟨val⟩` (`Host.HasCode` of a
kernel, `Host.HasFamilyCode` of a family), reducible, at the default priority. -/
def addRegistryInstance (name cls : Name) (K R val : Lean.Expr) (doc : String) : TermElabM Unit := do
  let ty ← instantiateMVars (← mkAppOptM cls #[K, R, none, none, none, none, none, none])
  let v ← instantiateMVars (← mkAppOptM (cls ++ `mk) #[K, R, none, none, none, none, none, none, val])
  addDef name ty v doc
  setReducibleAttribute name
  addInstance name .global (eval_prio default)

/-- The module of a constant, by the header of the environment (`none` for a constant of the current module). -/
def moduleOf? (env : Environment) (c : Name) : Option Name := do
  let idx ← env.getModuleIdxFor? c
  env.header.moduleNames[idx.toNat]?

/-- **The `ctorIdx` that Lean generates for an inductive type** (`Lean.mkCtorIdx`), recognised by its shape, not
by its name: `T.ctorIdx` of an inductive `T`, whose logical value is `T.casesOn` of the last argument with the
alternative number `i` the literal `i`, and whose run-time body (`implemented_by`) is `T.ctorIdx._impl`, the
tag of the object (`getObjTagNat`) of the last argument. Lean trusts the two to agree. A definition of the same
name that is anything else (a user who turned `genCtorIdx` off, a constant `Hz.ctorIdx` of a namespace that is
no inductive: finding `hazards/bypass/ctor-idx-name` of NumLeanNativeFalse) is not this. -/
def isGeneratedCtorIdx (env : Environment) (c : Name) : Bool := Id.run do
  let .str indName "ctorIdx" := c | return false
  let some (.inductInfo info) := env.find? indName | return false
  let some (.defnInfo v) := env.find? c | return false
  let implName := c ++ `_impl
  unless Compiler.implementedByAttr.getParam? env c == some implName do return false
  let some (.defnInfo impl) := env.find? implName | return false
  let nargs := info.numParams + info.numIndices + 1
  -- strip exactly `nargs` binders
  let rec strip (e : Lean.Expr) : Nat → Option Lean.Expr
    | 0 => some e
    | n + 1 => match e with
      | .lam _ _ b _ => strip b n
      | _ => none
  -- the run-time body: the tag of the last argument
  let some ib := strip impl.value nargs | return false
  unless ib.isAppOfArity ``getObjTagNat 2 && ib.appArg! == .bvar 0 do return false
  -- the logical value: `T.casesOn` of the last argument, the alternative `i` the literal `i`
  let some vb := strip v.value nargs | return false
  unless vb.getAppFn.isConstOf (mkCasesOnName indName) do return false
  let args := vb.getAppArgs
  let nalts := info.ctors.length
  -- params, motive, indices, the major premise, the alternatives
  unless args.size == info.numParams + 1 + info.numIndices + 1 + nalts do return false
  unless args[info.numParams + 1 + info.numIndices]! == .bvar 0 do return false
  let mut i := 0
  for ctor in info.ctors do
    let some (.ctorInfo ci) := env.find? ctor | return false
    let some alt := strip args[args.size - nalts + i]! ci.numFields | return false
    unless alt == .lit (.natVal i) do return false
    i := i + 1
  return true

/-- **The run-time code whose value the logic does not have.** The handler computes the kernel with the
interpreter, which runs the compiled code of every constant it reaches: an `@[implemented_by]` or `@[extern]`
constant runs its run-time body, not its logical definition; an `opaque` constant has no logical value at all,
and one with an initializer (`initialize`, `builtin_initialize`) has the value that the process computed when it
started. The C is printed from the value the interpreter computes and the certificate is issued for the kernel
of the logic, so the two must be the same kernel: a run-time body whose value differs from its logical
definition (`forged/certificate-of-native-kernel` of NumLeanNativeFalse), or a value that another process
computes otherwise (`hazards/bypass/initialize`), would certify C for another kernel. The handler therefore
refuses a kernel whose definition reaches such a constant (`hazardOf?`), except

* the constants of Lean's own library (a module with the root `Init`, `Std` or `Lean`: their `extern`s are the
  trust of Lean itself; a package cannot add a module there, its `Lean.X` would shadow Lean's on the search path);
* the `ctorIdx` that Lean generates for an inductive type, recognised by its shape (`isGeneratedCtorIdx`), not by
  its name;
* the constants of `evalExact`, by their exact names and the module that declares them, not by a namespace.

A definition of another module whose body that module does not expose (`module` without `@[expose]`) appears here
as an axiom: the walk cannot see what it computes, so it is refused too unless it is a proof (`@[expose]` it).

The walk follows the definitions (also of proofs inside them; not theorems) and the `@[csimp]` replacements of
the compiler. It visits every constant once and ends (the environment is finite); it **fails** rather than
answers when it has visited `maxSteps` constants (finding `hazards/bypass/fuel`: a walk that stopped early
answered "nothing found"). -/
def runtimeHazards (roots : Array Name) : MetaM (Except String (Array Name)) := do
  -- the bodies of this module's definitions, exposed or not; another module's that it does not expose are axioms
  let env := (← getEnv).setExporting false
  let csimp := (Compiler.CSimp.ext.getState env).map
  let core (c : Name) : Bool :=
    match moduleOf? env c with
    | some m => [`Init, `Std, `Lean].contains m.getRoot
    | none => false
  let exact (c : Name) : Bool :=
    evalExact.contains c && moduleOf? env c == some evalExactModule
  let mut seen : NameSet := {}
  let mut todo := roots.toList
  let mut out : Array Name := #[]
  let mut steps := 0
  repeat
    match todo with
    | [] => break
    | c :: rest =>
      todo := rest
      if seen.contains c then continue
      seen := seen.insert c
      steps := steps + 1
      if steps > maxSteps then
        return .error s!"the walk visited {maxSteps} constants without reaching its end"
      if core c || exact c || isGeneratedCtorIdx env c then continue
      if hazardOf? env c then
        out := out.push c
        continue
      -- the definition of another module whose body that module does not expose: an axiom here, whose value
      -- the walk cannot see (a theorem is one too, and no code runs it)
      if let some (.axiomInfo v) := env.find? c then
        unless ← isProp v.type do out := out.push c
        continue
      if let some e := csimp.find? c then todo := e.toDeclName :: todo
      match env.find? c with
      | some (.defnInfo v) => todo := v.value.getUsedConstants.toList ++ todo
      | _ => pure ()
  return .ok out
where
  /-- The run-time code of NumLean whose value is its logical value for every argument (not a belief about data
  in memory): the fast literals of the float scalars, which a tree of a map may hold. Exact names, and they must be
  declared by `evalExactModule`. -/
  evalExact : List Name := [``NumLean.FastLiterals.floatOfScientificFast, ``NumLean.FastLiterals.floatOfNatFast,
    ``NumLean.FastLiterals.float32OfScientificFast, ``NumLean.FastLiterals.float32OfNatFast]
  /-- The module of the fast literals. -/
  evalExactModule : Name := `NumLean.Scalar.Internal.FastLiterals
  /-- The number of constants the walk may visit: more than any environment of NumLean and its dependents holds. -/
  maxSteps : Nat := 4000000
  /-- A constant whose compiled value is not (or need not be) its logical value: `@[implemented_by]`,
  `@[extern]`, `opaque` (no logical value; the `opaque` of an `initialize` is computed by the process), a
  constant with an initializer, an `unsafe` definition. (An axiom is checked by the walk itself: a theorem of an
  imported module appears as one, and so does a definition whose module does not expose its body.) -/
  hazardOf? (env : Environment) (c : Name) : Bool :=
    (Compiler.implementedByAttr.getParam? env c).isSome || isExtern env c || hasInitAttr env c ||
      match env.find? c with
      | some (.opaqueInfo _) => true
      | some (.defnInfo v) => v.safety != .safe && v.safety != .partial
      | _ => false

/-- `hostInstancesOK` with the instances given (`some`) where a goal has them, found by instance search otherwise. -/
def hostInstancesOKAt (R : Lean.Expr) (ops arr flat : Option Lean.Expr) : TermElabM Bool := do
  let R' ← whnfR R
  let hs := if R'.isConstOf ``Float then `NumLean.hostScalar64
    else if R'.isConstOf ``Float32 then `NumLean.hostScalar32 else Name.anonymous
  unless (← getEnv).contains hs do return false
  let expected ← whnfR (← inferType (mkConst hs))
  unless expected.getAppNumArgs == 5 do return false
  try
    let actual ← mkAppOptM ``HostScalar #[R, expected.getArg! 1, ops, arr, flat]
    isDefEq actual expected
  catch _ => return false

/-- **The instances at the host scalar `R` in the context are NumLean's**: `R` is `Float64` or `Float32`, and the
instances `ROps R`, `ArrayType (Buffer R) R`, `HasDefaultFlatRepr R (Buffer R)` that instance search finds here
(with the local instances of the context) are definitionally those that the certificate of the scalar is indexed by
(the type of `hostScalar64`, `hostScalar32`, `Storage/HostScalar.lean`). The compiled C computes IEEE arithmetic on
the bytes of the buffers; the logical value of a launch computes with these instances. So `@[kernel_extern]`
certifies a kernel's C only where this holds (a context with `attribute [local instance] myROps`, an `ROps Float`
whose `mul` adds, is refused), and `compile_ofFn`, `map_code` fall back to the launch of the kernel language and to
NumLean's loop otherwise. -/
def hostInstancesOK (R : Lean.Expr) : TermElabM Bool :=
  hostInstancesOKAt R none none none

/-- The handler of `@[kernel_extern]` on `declName`. -/
def addKernelExtern (declName : Name) (opts : Opts) : TermElabM Unit := do
  let info ← getConstInfo declName
  for pi in precsOf opts do
    unless ← hostInstancesOK (mkConst pi.real) do
      throwError "kernel_extern: the instances `ROps {pi.real}`, `ArrayType (Buffer {pi.real}) {pi.real}`, `HasDefaultFlatRepr {pi.real} (Buffer {pi.real})` found here are not NumLean's: the compiled C computes IEEE arithmetic, and a launch is logically the kernel computed with these instances, so the C is not certified for them (`Host.Attr.hostInstancesOK`)."
  unless info.levelParams.isEmpty do
    throwError "kernel_extern: `{declName}` has universe parameters"
  match ← runtimeHazards #[declName] with
  | .error msg =>
    throwError "kernel_extern: the definitions that the kernel `{declName}` reaches could not be checked for run-time code ({msg}): refused (`Host.Attr.runtimeHazards`)."
  | .ok hazards =>
    unless hazards.isEmpty do
      throwError "kernel_extern: the kernel `{declName}` reaches run-time code whose compiled value is not its logical value ({hazards.toList.map (m!"`{·}`")}: `implemented_by`, `extern`, `opaque`, an initializer, or a definition whose module does not expose its body): the C printed from the value that the interpreter computes would be certified for another kernel. Write the kernel without it (`Host.Attr.runtimeHazards`)."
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
      if i < opts.first then continue
      let kTerm ← toKernel (mkApp X (mkNatLit i)) body
      let cs ← addMember (declName ++ Name.mkSimple s!"m{i}") kTerm opts
      tables := (tables.zip cs.toArray).map fun (t, c) => Unhygienic.run
        `(Host.Family.cons $(quote i) ⟨$(mkCIdent c), rfl⟩ $t)
    for (pi, t) in (precsOf opts).zip tables.toList do
      let hostTy ← instantiateMVars (← mkAppOptM ``Host.Family #[fam, mkConst pi.real, none, none, none, none, none, none])
      let value ← elabAt t hostTy
      addDef (declName ++ Name.mkSimple s!"host{pi.tag}") hostTy value
        s!"The family of kernels `{declName}` with the compiled code of its members {opts.first} to {n} at `{pi.real}` (`Host.Family`), made by `@[kernel_extern]`."
      addRegistryInstance (declName ++ Name.mkSimple s!"hasFamilyCode{pi.tag}") ``Host.HasFamilyCode fam.eta
        (mkConst pi.real) (mkConst (declName ++ Name.mkSimple s!"host{pi.tag}"))
        s!"The registry entry of the family `{declName}` at `{pi.real}` (`Host.HasFamilyCode`), made by `@[kernel_extern]`."
  | _ =>
    if opts.members.isSome then
      throwError "kernel_extern: `members` is for a family of kernels, a function of a natural number, and `{declName}` has the type{indentExpr info.type}"
    let kTerm ← toKernel X ty
    let cs ← addMember declName kTerm opts
    for (pi, c) in (precsOf opts).zip cs do
      let hostTy ← instantiateMVars (← mkAppOptM ``Host.Code #[kTerm, mkConst pi.real, none, none, none, none, none, none])
      let value ← elabAt (← `(⟨$(mkCIdent c), rfl⟩)) hostTy
      addDef (declName ++ Name.mkSimple s!"host{pi.tag}") hostTy value
        s!"The compiled code of the kernel `{declName}` at `{pi.real}` (`Host.Code`), made by `@[kernel_extern]`."
      addRegistryInstance (declName ++ Name.mkSimple s!"hasCode{pi.tag}") ``Host.HasCode kTerm (mkConst pi.real)
        (← mkAppM ``Option.some #[mkConst (declName ++ Name.mkSimple s!"host{pi.tag}")])
        s!"The registry entry of the kernel `{declName}` at `{pi.real}` (`Host.HasCode`), made by `@[kernel_extern]`."

end NumLean.KernelLang.Host.Attr

/-- The option `(parallel := true)` of `@[kernel_extern]`. -/
syntax kernelExternParallel := atomic(" (" &"parallel") " := " &"true" ")"

/-- `@[kernel_extern]`: compile the kernel to C on the host and declare its compiled code, `X.host32` and
`X.host64` (`NumLean/Kernel/Host/Extern/Attr.lean`). `(members := n)`: the constant is a family of kernels indexed by a
natural number, and its members `0, …, n` are compiled. `(wide := "t")`: a second build of the same C for the
target `t` of the C compiler (`"avx512f"`), used when the CPU that runs has it. `(parallel := true)`: a launch may
run the groups on several threads (`Host.driverText`, `Host/Extern/Par.lean`), for a kernel whose launches are independent
(`Kernel.Independent`). -/
syntax (name := kernelExtern) "kernel_extern" (atomic(" (" &"members") " := " num ")")? (atomic(" (" &"wide") " := " str ")")?
  (kernelExternParallel)? : attr

namespace NumLean.KernelLang.Host.Attr

open Lean Meta Elab

initialize registerBuiltinAttribute {
  name := `kernelExtern
  descr := "compile a kernel to C on the host and declare its compiled code"
  applicationTime := .afterCompilation
  add := fun declName stx kind => do
    unless kind == .global do throwError "kernel_extern: the attribute is global"
    let opts : Opts ← match stx with
      | `(attr| kernel_extern $[(members := $n)]? $[(wide := $t)]? $[$p:kernelExternParallel]?) =>
        pure { members := n.map (·.getNat), wide := t.map (·.getString), parallel := p.isSome }
      | _ => throwUnsupportedSyntax
    ((addKernelExtern declName opts).run' {} {}).run' {} {}
}

/-- **The trusted constants that make a `Host.Cert` and that `@[kernel_extern]` did not issue**: every constant of
the environment (imported or of this module), not a theorem, declared outside `NumLean.Kernel.Host.Compiled` (the
type itself), whose type mentions `Host.Cert` or `Host.CertPointed`, and which is run-time code whose compiled
value is not its logical value (`implemented_by`, `extern`, `opaque`, an initializer, `unsafe`; or a definition of
a module that does not expose its body, whose value cannot be seen). Such a constant is a certificate the program
made for itself (finding `forged/compiled-with-own-certificate` of NumLeanNativeFalse): a `Host.Compiled` built
with it runs any code as the C of a kernel. Safe code cannot make a `Host.Cert` (the type has no constructor and
`Classical.choice` is not compiled), so a program in which this list is empty has no certificate but the
attribute's, **unless trusted code of its own returns a value of any type** (an `implemented_by` whose type is
`(α : Type) → α`, say): that is not found here, and such code proves `False` by `native_decide` without NumLean.
The certificates the attribute issued are recorded in `issuedCerts`; a metaprogram can add to it, as it can add
any declaration, so the check is about the code a program writes, not about its metaprograms. -/
def foreignCertificates : MetaM (Array Name) := do
  let env := (← getEnv).setExporting false
  let issued := issuedCerts.getState env
  let certTypes := [``Host.Cert, ``Host.CertPointed]
  let mut out : Array Name := #[]
  for (c, info) in env.constants.toList do
    if info matches .thmInfo _ then continue
    if issued.contains c then continue
    if moduleOf? env c == some `NumLean.Kernel.Host.Compiled then continue
    unless certTypes.any info.type.getUsedConstants.contains do continue
    let hidden ← match info with
      | .axiomInfo v => pure !(← isProp v.type)
      | _ => pure false
    if hidden || runtimeHazards.hazardOf? env c then out := out.push c
  return out.qsort Name.lt

/-- `#check_host_certificates`: an error naming every trusted constant of the environment that makes a
`Host.Cert` and that `@[kernel_extern]` did not issue (`Host.Attr.foreignCertificates`); a message with the number
of the issued ones otherwise. A package that launches compiled kernels puts it in a module that imports all of
its own (its test root, say). -/
elab "#check_host_certificates" : command => do
  let (foreign, issued) ← Command.liftTermElabM do
    pure (← foreignCertificates, (issuedCerts.getState (← getEnv)).size)
  unless foreign.isEmpty do
    throwError "#check_host_certificates: trusted code makes a `Host.Cert` that `@[kernel_extern]` did not issue: {foreign.toList.map (m!"`{·}`")}. A `Host.Compiled` with it would run that code as the C of a kernel."
  logInfo m!"#check_host_certificates: every certificate is one of the {issued} that `@[kernel_extern]` issued"

end NumLean.KernelLang.Host.Attr
