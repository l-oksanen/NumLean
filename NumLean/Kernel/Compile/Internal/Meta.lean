module

public import Lean
public import NumLean.Kernel.OfFn
public import NumLean.Kernel.Compile.Internal.Rules

/-!
# The translator of `compile_ofFn`

`compileOfFn` proves a goal `OfFnKernel R f`: it translates the body of `f` to the IR of a per-element kernel and
proves, with the step lemmas of `Kernel/Compile/Internal/Rules.lean`, that the work item `j` computes `f j`.

**Two passes.** The signature of the kernel (its parameters and its input buffers) is known only when the whole
body has been read, and every IR term mentions it. So the first pass reads the body and returns, for each node,
an `Emit`: a function that builds the IR term and its proof once the signature is known. The first pass also
collects the parameters (the closed scalar and natural subterms, computed by the caller) and the buffers (the
captured tensors that the body reads).

**Encodings** (see `Rules.lean`): a scalar is itself, a natural number `n` is `(n : Int)`, an index `t` is the
position `((toFin t).val : Int)`, a decidable proposition `p` is `decide p`. An index of a product is kept as its
two components (`IdxRep.pair`) until a load needs its position.

**Binders.** The work item `j`, the variables of the `let`s of the body and the hypotheses of the `dite`s are free
variables of the first pass; the second pass runs with the same local declarations (`withExistingLocalDecls`), so
the proofs can abstract them.
-/

public section

namespace NumLean.KernelLang.Compile

open Lean Meta Elab

/-- What the second pass needs: the signature and the context of the work item. -/
structure ECtx where
  /-- The signature `Sig.mk params bufs []`. -/
  S : Lean.Expr
  /-- The context `Ctx.mk params views gid odims` of the work item. -/
  c : Lean.Expr
  /-- The tuple of the parameters. -/
  params : Lean.Expr
  /-- The views of the buffers. -/
  views : Lean.Expr
  /-- The extents of the axes of the launch, `sh.toList`. -/
  odims : Lean.Expr
  /-- The IR types of the parameters, in order. -/
  paramTys : List Lean.Expr
  /-- The IR types of the buffers, in order. -/
  bufTys : List Lean.Expr

/-- The second pass of one node: its IR term and the proof that it evaluates to the encoding of the Lean term. -/
abbrev Emit := ECtx → MetaM (Lean.Expr × Lean.Expr)

/-- A captured value: a parameter of the kernel. -/
structure Param where
  /-- The value, of the IR type `ty` in the model. -/
  val : Lean.Expr
  /-- The IR type, `Ty.real` or `Ty.int`. -/
  ty : Lean.Expr

/-- The state of the first pass. -/
structure St where
  params : Array Param := #[]
  /-- The captured tensors, by position. -/
  bufs : Array Lean.Expr := #[]
  /-- The local declarations the first pass introduced, in order. -/
  decls : Array LocalDecl := #[]

/-- The scope of a node: the locals of the IR and their environment. -/
structure Scope where
  /-- The IR types of the locals, innermost first. -/
  tys : List Lean.Expr := []
  /-- The `let`-bound free variables, innermost first, with their IR types. -/
  vars : List FVarId := []
  /-- The environment, `(y₀, (y₁, …, ()))`. -/
  ρ : Lean.Expr

/-- The index of the work item and the facts of the goal. -/
structure Info where
  R : Lean.Expr
  Rt : Lean.Expr
  instST : Lean.Expr
  /-- The free variables bound by the first pass: a term without them is closed (a parameter). -/
  locals : Array FVarId
  /-- The representation of the index of the work item. -/
  item : FVarId

/-- An index as the first pass keeps it. -/
inductive IdxRep where
  /-- An index with its position. -/
  | leaf (e : Emit)
  /-- A pair `t`, as its two components: `t.1` and `t.2`, of the index type `A × B` with `nB` indices in `B`. -/
  | pair (t nB : Lean.Expr) (a b : IdxRep)

abbrev CM := ReaderT (Info × Scope) (StateRefT St MetaM)

meta section

/-! ### Building terms -/

def tyReal : Lean.Expr := mkConst ``Ty.real
def tyInt : Lean.Expr := mkConst ``Ty.int
def tyBool : Lean.Expr := mkConst ``Ty.bool

def listTy : List Lean.Expr → Lean.Expr
  | [] => mkApp (mkConst ``List.nil [0]) (mkConst ``Ty)
  | x :: xs => mkApp3 (mkConst ``List.cons [0]) (mkConst ``Ty) x (listTy xs)

/-- The proof `pf` with its type stated as `ty` (a proposition): `@id ty pf`. -/
def hint (pf ty : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``id [Level.zero]) ty pf

/-- The variable number `i` (innermost first) of the context `tys`, of type `Var tys τ`. -/
def mkVar : List Lean.Expr → Nat → MetaM Lean.Expr
  | τ :: tail, 0 => pure (mkApp2 (mkConst ``Var.here) τ (listTy tail))
  | σ :: tail, i + 1 => do
    let v ← mkVar tail i
    let τ := (tail[i]?).getD tyReal
    pure (mkApp4 (mkConst ``Var.there) τ σ (listTy tail) v)
  | [], _ => throwError "compile_ofFn: internal error: a variable out of its context"

/-- `e.eval c ρ = rhs`. -/
def evalEq (c ρ e rhs : Lean.Expr) : MetaM Lean.Expr := do
  let Γ := (← whnfR (← inferType e)).getAppArgs[1]!
  mkEq (← mkAppOptM ``Expr.eval #[none, none, none, none, none, Γ, c, ρ, none, e]) rhs

/-- `((n : Nat) : Int)`. -/
def natEnc (n : Lean.Expr) : Lean.Expr := mkApp3 (mkConst ``Nat.cast [0]) (mkConst ``Int) (mkConst ``instNatCastInt) n

/-- `((toFin t).val : Int)`. -/
def idxEnc (t : Lean.Expr) : MetaM Lean.Expr := do
  return natEnc (← mkAppM ``Fin.val #[← mkAppM ``IndexType.toFin #[t]])

/-- A proof by reflexivity of `e.eval c ρ = rhs`: the IR term evaluates to `rhs` by unfolding. -/
def rflEval (c ρ e rhs : Lean.Expr) : MetaM Lean.Expr := do
  return hint (← mkEqRefl rhs) (← evalEq c ρ e rhs)

/-! ### The first pass -/

def scope : CM Scope := return (← read).2
def info : CM Info := return (← read).1

/-- No variable of the first pass occurs in `e`: it is computed by the caller. -/
def isClosed (e : Lean.Expr) : CM Bool := do
  let l := (← info).locals
  return !e.hasAnyFVar (fun fv => l.contains fv)

/-- Under a new local declaration of the first pass. -/
def withLocal {α : Type} (n : Name) (ty : Lean.Expr) (k : Lean.Expr → CM α) : CM α := do
  withLocalDeclD n ty fun x => do
    let d ← x.fvarId!.getDecl
    modify fun st => { st with decls := st.decls.push d }
    withReader (fun (i, s) => ({ i with locals := i.locals.push x.fvarId! }, s)) (k x)

/-- A parameter with the value `val` of the IR type `ty`: an `Emit` of `param i`, by reflexivity. -/
def addParam (val ty : Lean.Expr) : CM Emit := do
  let st ← get
  let i ← match st.params.findIdx? (fun p => p.val == val) with
    | some i => pure i
    | none => do
      set { st with params := st.params.push { val, ty } }
      pure st.params.size
  let sc ← scope
  return fun ec => do
    let v ← mkVar ec.paramTys i
    let e := mkApp4 (mkConst ``Expr.param) ec.S (listTy sc.tys) ty v
    return (e, ← rflEval ec.c sc.ρ e val)

def addBuf (x : Lean.Expr) : CM Nat := do
  let st ← get
  match st.bufs.findIdx? (· == x) with
  | some i => pure i
  | none =>
    set { st with bufs := st.bufs.push x }
    pure st.bufs.size

def unsupported {α : Type} (what : String) (e : Lean.Expr) : CM α :=
  throwError "compile_ofFn: unsupported {what}{indentExpr e}\nThe body of the function may use: `let`, \
    `if`/`dite`, `+ - * /`, unary `-`, `ROps.exp`/`log`/`sqrt`/`sin`/`cos`/`tanh`/`abs`/`min`/`max`, numeric literals, \
    reads `x[t]` of captured tensors of scalars, and on indices `Fin.val`, `Fin.succ`, `Fin.castSucc`, \
    `Fin.mk`, pairs and their projections, natural numbers with `+ - * / %`, comparisons, `¬ ∧ ∨`; \
    closed subterms are computed by the caller. Other definitions are unfolded."

/-- `e` with its head definition unfolded, if it has one. A field of an instance that is a variable (`ROps.tanh`
of a generic scalar) is not unfolded: there is nothing to translate. -/
def unfold? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let e' := e.headBeta
  if e' != e then return some e'
  let r ← match ← unfoldProjInst? e with
    | some e'' => pure (some e''.headBeta)
    | none => do return (← unfoldDefinition? e).map (·.headBeta)
  match r with
  | some e'' => if e''.getAppFn.isProj || e''.getAppFn.isFVar then return none else return some e''
  | none => return none

/-- A node built from one lemma: the IR term `mk irs` and the proof `lemma proofs`. -/
def node (lemmaName : Name) (mk : ECtx → List Lean.Expr → MetaM Lean.Expr) (args : List Emit) : CM Emit := do
  let sc ← scope
  return fun ec => do
    let rs ← args.mapM (· ec)
    let ir ← mk ec (rs.map (·.1))
    let pf ← mkAppM lemmaName (rs.map (·.2)).toArray
    let _ := sc
    return (ir, pf)

def irRBin (op : Name) : ECtx → List Lean.Expr → MetaM Lean.Expr := fun ec xs => do
  let Γ ← pure (← inferType xs[0]!).getAppArgs[1]!
  return mkApp5 (mkConst ``Expr.rbin) ec.S Γ (mkConst op) xs[0]! xs[1]!

def irRUn (op : Name) : ECtx → List Lean.Expr → MetaM Lean.Expr := fun ec xs => do
  let Γ ← pure (← inferType xs[0]!).getAppArgs[1]!
  return mkApp4 (mkConst ``Expr.runa) ec.S Γ (mkConst op) xs[0]!

def irIBin (op : Name) : ECtx → List Lean.Expr → MetaM Lean.Expr := fun ec xs => do
  let Γ ← pure (← inferType xs[0]!).getAppArgs[1]!
  return mkApp5 (mkConst ``Expr.ibin) ec.S Γ (mkConst op) xs[0]! xs[1]!

def irCmp (ctor op : Name) : ECtx → List Lean.Expr → MetaM Lean.Expr := fun ec xs => do
  let Γ ← pure (← inferType xs[0]!).getAppArgs[1]!
  return mkApp5 (mkConst ctor) ec.S Γ (mkConst op) xs[0]! xs[1]!

def irLitInt (S Γ : Lean.Expr) (n : Int) : Lean.Expr := mkApp3 (mkConst ``Expr.litInt) S Γ (toExpr n)

/-- A natural literal `n` as an integer node. -/
def natLit (n : Nat) : CM Emit := do
  let sc ← scope
  return fun ec => do
    let e := irLitInt ec.S (listTy sc.tys) n
    return (e, ← rflEval ec.c sc.ρ e (natEnc (mkRawNatLit n)))

/-- The raw value of a natural literal `n` or `OfNat.ofNat n`. -/
def natLit? (e : Lean.Expr) : Option Nat :=
  match e with
  | .lit (.natVal n) => some n
  | _ => if e.isAppOfArity ``OfNat.ofNat 3 then
           match e.appFn!.appArg! with
           | .lit (.natVal n) => some n
           | _ => none
         else none

/-- The operations of `ROps` with a step lemma: the lemma, the IR operation, binary or not. -/
def rops : List (Name × Name × Bool) :=
  [(``Lemmas.exp, ``RUn.exp, false), (``Lemmas.log, ``RUn.log, false), (``Lemmas.sqrt, ``RUn.sqrt, false),
   (``Lemmas.sin, ``RUn.sin, false), (``Lemmas.cos, ``RUn.cos, false), (``Lemmas.abs, ``RUn.abs, false),
   (``Lemmas.min, ``RBin.min, true), (``Lemmas.max, ``RBin.max, true)]

/-- The head constant and the arity of the right side of a step lemma. -/
def ropsHead? (lem : Name) : MetaM (Option (Name × Nat)) := do
  let info ← getConstInfo lem
  forallTelescope info.type fun _ concl => do
    let some (_, _, rhs) := concl.eq? | return none
    return rhs.getAppFn.constName?.map (·, rhs.getAppNumArgs)

/-- `(a, b).1` is `a` and `(a, b).2` is `b`, through nested projections. -/
partial def reduceProjMk (e : Lean.Expr) : Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.fst 3 || e.isAppOfArity ``Prod.snd 3 then
    let p := reduceProjMk e.appArg!
    if p.isAppOfArity ``Prod.mk 4 then
      reduceProjMk (if e.isAppOfArity ``Prod.fst 3 then p.appFn!.appArg! else p.appArg!)
    else e
  else e

mutual

/-- A natural number: an `int` node with the value `(e : Int)`. -/
partial def compileNat (e : Lean.Expr) : CM Emit := do
  let e := reduceProjMk e
  if let some n := natLit? e then return ← natLit n
  if ← isClosed e then return ← addParam (natEnc e) tyInt
  let bin (lem op : Name) : CM Emit := do
    let a ← compileNat e.appFn!.appArg!
    let b ← compileNat e.appArg!
    node lem (irIBin op) [a, b]
  if e.isAppOfArity ``HAdd.hAdd 6 then return ← bin ``Lemmas.natAdd ``IBin.add
  if e.isAppOfArity ``HMul.hMul 6 then return ← bin ``Lemmas.natMul ``IBin.mul
  if e.isAppOfArity ``HDiv.hDiv 6 then return ← bin ``Lemmas.natDiv ``IBin.div
  if e.isAppOfArity ``HMod.hMod 6 then return ← bin ``Lemmas.natMod ``IBin.mod
  if e.isAppOfArity ``HSub.hSub 6 then
    let a ← compileNat e.appFn!.appArg!
    let b ← compileNat e.appArg!
    let sc ← scope
    return fun ec => do
      let (ea, ha) ← a ec
      let (eb, hb) ← b ec
      let Γ := listTy sc.tys
      let ir := mkApp5 (mkConst ``Expr.ibin) ec.S Γ (mkConst ``IBin.max)
        (mkApp5 (mkConst ``Expr.ibin) ec.S Γ (mkConst ``IBin.sub) ea eb) (irLitInt ec.S Γ 0)
      return (ir, ← mkAppM ``Lemmas.natSub #[ha, hb])
  if e.isAppOfArity ``Fin.val 2 then
    -- the position of an index of `Fin n` is its value
    let t := e.appArg!
    let emit ← linearize (← compileIdx t)
    let sc ← scope
    return fun ec => do
      let (ir, pf) ← emit ec
      return (ir, hint pf (← evalEq ec.c sc.ρ ir (natEnc e)))
  if e.isAppOfArity ``ite 5 then
    let args := e.getAppArgs
    let hc ← compileProp args[1]! args[2]!
    let a ← compileNat args[3]!
    let b ← compileNat args[4]!
    return ← node ``Lemmas.iteNat (fun ec xs => do
      let Γ := (← inferType xs[1]!).getAppArgs[1]!
      return mkApp6 (mkConst ``Expr.select) ec.S Γ tyInt xs[0]! xs[1]! xs[2]!) [hc, a, b]
  match ← unfold? e with
  | some e' => compileNat e'
  | none => unsupported "natural number" e

/-- An index `t : I`. -/
partial def compileIdx (t : Lean.Expr) : CM IdxRep := do
  let t := reduceProjMk t
  let i ← info
  if t.isFVarOf i.item then return ← itemRep
  -- the variable of a loop: an `int` local with the position of the index
  if let .fvar fv := t then
    let sc ← scope
    if let some k := sc.vars.idxOf? fv then
      return .leaf fun ec => do
        let v ← mkVar sc.tys k
        let ir := mkApp4 (mkConst ``Expr.var) ec.S (listTy sc.tys) tyInt v
        return (ir, ← rflEval ec.c sc.ρ ir (← idxEnc t))
  if ← isClosed t then
    return .leaf (← addParam (← idxEnc t) tyInt)
  if t.isAppOfArity ``Prod.mk 4 then
    let ty ← whnfR (← inferType t)
    let B := ty.appArg!
    let nB ← cardOf B
    return .pair t nB (← compileIdx t.appFn!.appArg!) (← compileIdx t.appArg!)
  if t.isAppOfArity ``Prod.fst 3 || t.isAppOfArity ``Prod.snd 3 then
    let fst := t.isAppOfArity ``Prod.fst 3
    let p := t.appArg!
    match ← compileIdx p with
    | .pair _ _ a b => return if fst then a else b
    | .leaf e =>
      let pty ← whnfR (← inferType p)
      let nB ← compileNat (← cardOf pty.appArg!)
      return .leaf (← node (if fst then ``Lemmas.fstOfPos else ``Lemmas.sndOfPos)
        (irIBin (if fst then ``IBin.div else ``IBin.mod)) [e, nB])
  if t.isAppOfArity ``Fin.succ 2 then
    let a ← linearize (← compileIdx t.appArg!)
    let sc ← scope
    return .leaf fun ec => do
      let (ea, ha) ← a ec
      let Γ := listTy sc.tys
      let ir := mkApp5 (mkConst ``Expr.ibin) ec.S Γ (mkConst ``IBin.add) ea (irLitInt ec.S Γ 1)
      let pf ← mkAppM ``Lemmas.finSucc #[ha]
      return (ir, hint pf (← evalEq ec.c sc.ρ ir (← idxEnc t)))
  if t.isAppOfArity ``Fin.castSucc 2 || t.isAppOfArity ``Fin.mk 3 then
    -- the same position: `(castSucc i).val = i.val`, `(⟨n, h⟩ : Fin m).val = n`
    let a ← if t.isAppOfArity ``Fin.mk 3 then compileNat t.appFn!.appArg!
      else linearize (← compileIdx t.appArg!)
    let sc ← scope
    return .leaf fun ec => do
      let (ir, pf) ← a ec
      return (ir, hint pf (← evalEq ec.c sc.ρ ir (← idxEnc t)))
  if t.isAppOfArity ``ite 5 || t.isAppOfArity ``dite 5 then
    let dep := t.isAppOfArity ``dite 5
    let args := t.getAppArgs
    let hc ← compileProp args[1]! args[2]!
    let (a, b) ← branches dep args[1]! args[3]! args[4]! fun x => do linearize (← compileIdx x)
    return .leaf (← node (if dep then ``Lemmas.diteIdx else ``Lemmas.iteIdx) (fun ec xs => do
      let Γ := (← inferType xs[1]!).getAppArgs[1]!
      return mkApp6 (mkConst ``Expr.select) ec.S Γ tyInt xs[0]! xs[1]! xs[2]!) [hc, a, b])
  match ← unfold? t with
  | some t' => compileIdx t'
  | none => unsupported "index" t

/-- The two branches of an `ite` or a `dite`, each compiled by `k`; under the hypothesis for a `dite`, whose
proofs then quantify over it. -/
partial def branches (dep : Bool) (p a b : Lean.Expr) (k : Lean.Expr → CM Emit) : CM (Emit × Emit) := do
  if !dep then return (← k a, ← k b)
  let br (f : Lean.Expr) (hyp : Lean.Expr) : CM Emit := do
    withLocal `h hyp fun h => do
      let e ← k (f.beta #[h]).headBeta
      return fun ec => do
        let (ir, pf) ← e ec
        return (ir, ← mkLambdaFVars #[h] pf)
  return (← br a p, ← br b (mkNot p))

/-- The position of an index: a pair is made one position (`Lemmas.linPair`). -/
partial def linearize : IdxRep → CM Emit
  | .leaf e => pure e
  | .pair t nB a b => do
    let ea ← linearize a
    let eb ← linearize b
    let en ← compileNat nB
    let sc ← scope
    return fun ec => do
      let (xa, ha) ← ea ec
      let (xb, hb) ← eb ec
      let ha := hint ha (← evalEq ec.c sc.ρ xa (← idxEnc (← mkAppM ``Prod.fst #[t])))
      let hb := hint hb (← evalEq ec.c sc.ρ xb (← idxEnc (← mkAppM ``Prod.snd #[t])))
      let (xn, hn) ← en ec
      let Γ := listTy sc.tys
      let ir := mkApp5 (mkConst ``Expr.ibin) ec.S Γ (mkConst ``IBin.add) xb
        (mkApp5 (mkConst ``Expr.ibin) ec.S Γ (mkConst ``IBin.mul) xn xa)
      return (ir, ← mkAppM ``Lemmas.linPair #[ha, hb, hn])

/-- The index of the work item: its components along the axes of the launch. -/
partial def itemRep : CM IdxRep := do
  let i ← info
  let j := mkFVar i.item
  let J ← inferType j
  let leaves ← leafPaths J j
  let r := leaves.size
  let sc ← scope
  if r == 1 then
    return .leaf fun ec => do
      let e := mkApp2 (mkConst ``Expr.gid) ec.S (listTy sc.tys)
      return (e, ← rflEval ec.c sc.ρ e (← idxEnc j))
  let rec build (J t : Lean.Expr) (k : Nat) : CM (IdxRep × Nat) := do
    let J ← whnfR J
    if J.isAppOfArity ``Prod 2 then
      let (a, k) ← build J.appFn!.appArg! (← mkAppM ``Prod.fst #[t]) k
      let (b, k) ← build J.appArg! (← mkAppM ``Prod.snd #[t]) k
      return (.pair t (← cardOf J.appArg!) a b, k)
    let leaf : Emit := fun ec => do
      let e := mkApp4 (mkConst ``Expr.gaxis) ec.S (listTy sc.tys) (mkRawNatLit r) (mkRawNatLit k)
      let hr := hint (← mkEqRefl (mkRawNatLit r)) (← mkEq (← mkAppM ``List.length #[ec.odims]) (mkRawNatLit r))
      let hk ← mkDecideProof (← mkAppM ``LT.lt #[mkRawNatLit k, mkRawNatLit r])
      let pf ← mkAppOptM ``Lemmas.gaxis #[none, none, none, none, ec.S, listTy sc.tys, sc.ρ, none, none, none,
        none, none, none, none, ec.params, ec.views, j, mkRawNatLit r, mkRawNatLit k, hr, hk]
      return (e, hint pf (← evalEq ec.c sc.ρ e (← idxEnc t)))
    return (.leaf leaf, k + 1)
  return (← build J j 0).1

/-- The leaves of a product index type, with the projections to them. -/
partial def leafPaths (J t : Lean.Expr) : MetaM (Array Lean.Expr) := do
  let J ← whnfR J
  if J.isAppOfArity ``Prod 2 then
    return (← leafPaths J.appFn!.appArg! (← mkAppM ``Prod.fst #[t])) ++
      (← leafPaths J.appArg! (← mkAppM ``Prod.snd #[t]))
  return #[t]

/-- The number of indices of an index type: the `n` of its `IndexType I n`. -/
partial def cardOf (I : Lean.Expr) : MetaM Lean.Expr := do
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let inst ← mkAppM ``IndexType #[I, n]
  let _ ← synthInstance inst
  instantiateMVars n

/-- A decidable proposition `p` with the instance `inst`: a `bool` node with the value `@decide p inst`. -/
partial def compileProp (p inst : Lean.Expr) : CM Emit := do
  let p ← whnfR p.consumeMData
  let e ← compilePropCanon p
  let sc ← scope
  -- the same value at the instance of the term
  return fun ec => do
    let (ir, pf) ← e ec
    let ty ← inferType pf
    let some (_, _, rhs) := ty.eq? | throwError "compile_ofFn: internal error: a condition without its value"
    let ip := rhs.appArg!
    let p' := rhs.appFn!.appArg!
    let iff ← mkAppM ``Iff.refl #[p']
    let pf' ← mkAppOptM ``Lemmas.decCongr #[none, none, none, none, none, none, none, none, ir, p', p, ip, pf,
      iff, inst]
    let _ := sc
    return (ir, pf')

/-- A proposition, with the value `decide` at the instance that the step lemma finds. -/
partial def compilePropCanon (p : Lean.Expr) : CM Emit := do
  let cmp (lem : Name) (ctor op : Name) (k : Lean.Expr → CM Emit) : CM Emit := do
    let a ← k p.appFn!.appArg!
    let b ← k p.appArg!
    node lem (irCmp ctor op) [a, b]
  let isNat (x : Lean.Expr) : CM Bool := do return (← whnfR (← inferType x)).isConstOf ``Nat
  let isFin (x : Lean.Expr) : CM Bool := do return (← whnfR (← inferType x)).isAppOfArity ``Fin 1
  let isR (x : Lean.Expr) : CM Bool := do isDefEq (← inferType x) (← info).R
  let finVal (x : Lean.Expr) : CM Emit := do compileNat (← mkAppM ``Fin.val #[x])
  if p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``Eq 3 then
    let x := p.appFn!.appArg!
    let lt := p.isAppOfArity ``LT.lt 4
    let le := p.isAppOfArity ``LE.le 4
    if ← isNat x then
      if lt then return ← cmp ``Lemmas.natLt ``Expr.icmp ``Cmp.lt compileNat
      if le then return ← cmp ``Lemmas.natLe ``Expr.icmp ``Cmp.le compileNat
      return ← cmp ``Lemmas.natEq ``Expr.icmp ``Cmp.eq compileNat
    if ← isFin x then
      -- `i < j` is `i.val < j.val`; `i = j` is equivalent to `i.val = j.val`
      if lt then return ← cmp ``Lemmas.natLt ``Expr.icmp ``Cmp.lt finVal
      if le then return ← cmp ``Lemmas.natLe ``Expr.icmp ``Cmp.le finVal
      let e ← cmp ``Lemmas.natEq ``Expr.icmp ``Cmp.eq finVal
      return fun ec => do
        let (ir, pf) ← e ec
        let iff ← mkAppM ``Iff.symm #[← mkAppM ``Fin.ext_iff #[]]
        let inst ← synthInstance (mkApp (mkConst ``Decidable) p)
        let pf' ← mkAppOptM ``Lemmas.decCongr #[none, none, none, none, none, none, none, none, ir, none, p, none,
          pf, iff, inst]
        return (ir, pf')
    if ← isR x then
      if lt then return ← cmp ``Lemmas.realLt ``Expr.rcmp ``Cmp.lt compileReal
      if le then return ← cmp ``Lemmas.realLe ``Expr.rcmp ``Cmp.le compileReal
  if p.isAppOfArity ``Not 1 then
    let a ← compilePropCanon (← whnfR p.appArg!)
    return ← node ``Lemmas.not (fun ec xs => do
      let Γ := (← inferType xs[0]!).getAppArgs[1]!
      return mkApp3 (mkConst ``Expr.not) ec.S Γ xs[0]!) [a]
  if p.isAppOfArity ``And 2 || p.isAppOfArity ``Or 2 then
    let a ← compilePropCanon (← whnfR p.appFn!.appArg!)
    let b ← compilePropCanon (← whnfR p.appArg!)
    let and := p.isAppOfArity ``And 2
    return ← node (if and then ``Lemmas.and else ``Lemmas.or) (fun ec xs => do
      let Γ := (← inferType xs[0]!).getAppArgs[1]!
      return mkApp4 (mkConst (if and then ``Expr.and else ``Expr.or)) ec.S Γ xs[0]! xs[1]!) [a, b]
  unsupported "condition" p

/-- A scalar: a `real` node with the value `e`. -/
partial def compileReal (e : Lean.Expr) : CM Emit := do
  let e := e.consumeMData
  let i ← info
  let sc ← scope
  -- a `let`-bound variable of the body
  if let .fvar fv := e then
    if let some k := sc.vars.idxOf? fv then
      return fun ec => do
        let v ← mkVar sc.tys k
        let ir := mkApp4 (mkConst ``Expr.var) ec.S (listTy sc.tys) tyReal v
        return (ir, ← rflEval ec.c sc.ρ ir e)
  -- literals
  if e.isAppOfArity ``OfNat.ofNat 3 then
    if let some n := natLit? e then
      return fun ec => do
        let ir := mkApp3 (mkConst ``Expr.litNat) ec.S (listTy sc.tys) (mkRawNatLit n)
        return (ir, ← rflEval ec.c sc.ρ ir e)
  if e.isAppOfArity ``OfScientific.ofScientific 5 then
    let args := e.getAppArgs
    match args[2]!, args[3]!, args[4]! with
    | .lit (.natVal _), s, .lit (.natVal _) =>
      if s.isConstOf ``Bool.true || s.isConstOf ``Bool.false then
        return fun ec => do
          let ir := mkApp5 (mkConst ``Expr.litSci) ec.S (listTy sc.tys) args[2]! s args[4]!
          return (ir, ← rflEval ec.c sc.ρ ir e)
    | _, _, _ => pure ()
  -- a closed scalar is a parameter
  if ← isClosed e then return ← addParam e tyReal
  let bin (lem op : Name) : CM Emit := do
    node lem (irRBin op) [← compileReal e.appFn!.appArg!, ← compileReal e.appArg!]
  let un (lem op : Name) : CM Emit := do node lem (irRUn op) [← compileReal e.appArg!]
  if e.isAppOfArity ``HAdd.hAdd 6 then return ← bin ``Lemmas.add ``RBin.add
  if e.isAppOfArity ``HSub.hSub 6 then return ← bin ``Lemmas.sub ``RBin.sub
  if e.isAppOfArity ``HMul.hMul 6 then return ← bin ``Lemmas.mul ``RBin.mul
  if e.isAppOfArity ``HDiv.hDiv 6 then return ← bin ``Lemmas.div ``RBin.div
  if e.isAppOfArity ``Neg.neg 3 then return ← un ``Lemmas.neg ``RUn.neg
  -- the operations of `ROps`, recognised by the head of the right side of their step lemma
  for (lem, op, bin?) in rops do
    if let some (hd, arity) ← ropsHead? lem then
      if e.isAppOfArity hd arity then
        return ← (if bin? then bin lem op else un lem op)
  -- the primitives of the library
  if let some (hd, arity) ← ropsHead? ``Lemmas.tanh then
    if e.isAppOfArity hd arity then
      return ← node ``Lemmas.tanh (fun ec xs => do
        let Γ := (← inferType xs[0]!).getAppArgs[1]!
        let ea := mkApp4 (mkConst ``Prod.mk [2, 2]) (mkApp3 (mkConst ``Expr) ec.S Γ tyReal) (mkConst ``PUnit [3])
          xs[0]! (mkConst ``PUnit.unit [3])
        return mkAppN (mkConst ``Prim.call) #[listTy [tyReal], tyReal, mkConst ``Lib.tanh, ec.S, Γ, ea])
        [← compileReal e.appArg!]
  -- a read of a captured tensor
  if e.isAppOfArity ``GetElem.getElem 8 then
    let args := e.getAppArgs
    let x := args[5]!
    let coll ← whnfR args[0]!
    if coll.isAppOf ``Tensor && !(← isDefEq (← inferType args[6]!) coll.getAppArgs[1]!) then
      -- an untyped index (`x[i, 0, j]`): the read at the typed index `UntypedIndex.ofRaw`
      if let some e' ← unfoldProjInst? e then return ← compileReal e'.headBeta
    if coll.isAppOf ``Tensor then
      unless ← isClosed x do unsupported "read of a tensor that the body computes" e
      let b ← addBuf x
      let off ← linearize (← compileIdx args[6]!)
      return fun ec => do
        let (eo, ho) ← off ec
        let bv ← mkVar ec.bufTys b
        let ir := mkApp5 (mkConst ``Expr.load) ec.S (listTy sc.tys) tyReal bv eo
        let lhs ← mkAppM ``Bufs.get #[bv, ← mkAppM ``Ctx.bufs #[ec.c]]
        let ab ← mkAppM ``AnyBuf.ofTensor #[← mkAppM ``flatT #[x]]
        let view ← mkAppM ``AnyBuf.view #[ab]
        let hb := hint (← mkEqRefl view) (← mkEq lhs view)
        let pf ← mkAppOptM ``Lemmas.load #[none, none, none, none, ec.S, listTy sc.tys, ec.c, sc.ρ, none, none, none, none,
          none, none, none, none, none, bv, x, hb, none, none, ho]
        return (ir, pf)
  if e.isAppOfArity ``ite 5 || e.isAppOfArity ``dite 5 then
    let dep := e.isAppOfArity ``dite 5
    let args := e.getAppArgs
    let hc ← compileProp args[1]! args[2]!
    let (a, b) ← branches dep args[1]! args[3]! args[4]! compileReal
    return ← node (if dep then ``Lemmas.dite else ``Lemmas.ite) (fun ec xs => do
      let Γ := (← inferType xs[1]!).getAppArgs[1]!
      return mkApp6 (mkConst ``Expr.select) ec.S Γ tyReal xs[0]! xs[1]! xs[2]!) [hc, a, b]
  if let .letE _ _ v b _ := e then
    return ← compileReal (b.instantiate1 v)
  let _ := i
  match ← unfold? e with
  | some e' => compileReal e'
  | none => unsupported "scalar term" e

end


/-- The environment `(x, ρ)` of the scope with one more local of the IR type `τ`. -/
def pushEnv (τ x : Lean.Expr) (sc : Scope) : CM Lean.Expr := do
  let i ← info
  return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp4 (mkConst ``Ty.denote) i.R i.Rt i.instST τ)
    (mkApp4 (mkConst ``Env) i.R i.Rt i.instST (listTy sc.tys)) x sc.ρ

/-- `e` unfolded until its head is `Fin.foldl`, if a few unfoldings get there. -/
def unfoldToFold? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let mut e := e
  for _ in [0:8] do
    if e.isAppOfArity ``Fin.foldl 4 then return some e
    match ← unfold? e with
    | some e' => e := e'
    | none => return none
  return none

/-- The subterms of `e` that are folds behind definitions (`sum n f`) unfolded to the fold, so that the fold can be
made a `let` of the body. -/
def exposeFolds (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (pre := fun s => do
    if s.isAppOfArity ``Fin.foldl 4 then return .continue
    unless s.isApp && s.getAppFn.isConst do return .continue
    match ← unfoldToFold? s with
    | some s' => return .visit s'
    | none => return .continue)

/-- A `let` inside an expression of the body, floated out: `a + (let t := v; b)` is `let t := v; a + b` (the same
term up to `zeta`). Outermost first; only a `let` that mentions no variable bound between it and the body. -/
def floatLet? (e : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some s := e.find? (fun s => s.isLet && !s.hasLooseBVars) | return none
  if s == e then return none
  let .letE n t v b _ := s | return none
  let abs ← kabstract e s
  withLocalDeclD n t fun x => do
    let e2 := abs.instantiate1 (b.instantiate1 x)
    return some (mkLet n t v (e2.abstract #[x]))

/-- A fold of scalars `Fin.foldl n g init` in the body that mentions a variable of the first pass (a closed one is
a parameter), outermost first. -/
def findFold? (e : Lean.Expr) : CM (Option Lean.Expr) := do
  let l := (← info).locals
  return e.find? fun s =>
    s.isAppOfArity ``Fin.foldl 4 && !s.hasLooseBVars && s.hasAnyFVar (fun fv => l.contains fv)

/-- The IR of the loop `for i in [0:n] do body` over the accumulator, in the context `Γ` of the fold. -/
def loopIR (ec : ECtx) (Γ : List Lean.Expr) (irn irg : Lean.Expr) : Lean.Expr :=
  let Γa := listTy (tyReal :: Γ)
  mkApp5 (mkConst ``Stmt.forRange) ec.S Γa (irLitInt ec.S Γa 0) irn irg

mutual

/-- A body: the `let`s whose value is a scalar are the `let`s of the kernel (the others are substituted), a `let`
of a fold of scalars is a loop, and the returned scalar. A fold inside an expression is first made a `let` (the
same term up to `zeta`). A `Body` node with the value `e`. -/
partial def compileBody (e : Lean.Expr) : CM Emit := do
  let e := e.consumeMData
  let R := (← info).R
  if let .letE n t v b _ := e then
    if ← isDefEq t R then
      if v.isAppOfArity ``Fin.foldl 4 then return ← compileFoldLet n v b
      let ev ← compileReal v
      let sc ← scope
      return ← withLocal n t fun y => do
        let sc' : Scope := { tys := tyReal :: sc.tys, vars := y.fvarId! :: sc.vars, ρ := ← pushEnv tyReal y sc }
        let eb ← withReader (fun (i, _) => (i, sc')) (compileBody (b.instantiate1 y))
        return fun ec => do
          let (irv, hv) ← ev ec
          let (irb, hb) ← eb ec
          let ir := mkApp6 (mkConst ``Body.letMut) ec.S (listTy sc.tys) tyReal tyReal irv irb
          let hb' ← mkLambdaFVars #[y] hb
          return (ir, ← mkAppM ``Lemmas.letMut #[hv, hb'])
    return ← compileBody (b.instantiate1 v)
  let e ← exposeFolds (← Core.betaReduce e)
  if let some e' ← floatLet? e then return ← compileBody e'
  if let some fold ← findFold? e then
    if ← isDefEq (← inferType fold) R then
      return ← compileBody (mkLet `s R fold (← kabstract e fold))
  let er ← compileReal e
  let sc ← scope
  return fun ec => do
    let (ir, pf) ← er ec
    return (mkApp4 (mkConst ``Body.ret) ec.S (listTy sc.tys) tyReal ir, ← mkAppM ``Lemmas.ret #[pf])

/-- The loop of a fold `Fin.foldl n g init` in the current scope: the initial value, the number of iterations (in
the scope of the accumulator), and the body of the loop, a statement that sets the accumulator (`compileStmt`),
whose proof is in the form of `Lemmas.loopFold`. -/
partial def compileFoldParts (fold : Lean.Expr) : CM (Emit × Emit × Emit) := do
  let R := (← info).R
  let args := fold.getAppArgs
  let n := args[1]!; let g := args[2]!; let init := args[3]!
  let sc ← scope
  let ev ← compileReal init
  let scAcc : Scope := { tys := tyReal :: sc.tys, vars := (← mkFreshFVarId) :: sc.vars, ρ := ← pushEnv tyReal init sc }
  let en ← withReader (fun (i, _) => (i, scAcc)) (compileNat n)
  let finN := mkApp (mkConst ``Fin) n
  let eg ← withLocal `i finN fun i => withLocal `acc R fun acc => do
    let scIn : Scope := { tys := tyReal :: sc.tys, vars := acc.fvarId! :: sc.vars, ρ := ← pushEnv tyReal acc sc }
    let iEnc := natEnc (← mkAppM ``Fin.val #[i])
    let ρb ← withReader (fun (inf, _) => (inf, scIn)) (pushEnv tyInt iEnc scIn)
    let scB : Scope := { tys := tyInt :: scIn.tys, vars := i.fvarId! :: scIn.vars, ρ := ρb }
    let gb := (mkApp2 g acc i).headBeta
    -- the body sets the accumulator, the variable number `1`
    let es ← withReader (fun (inf, _) => (inf, scB)) (compileStmt gb 1)
    let inf ← info
    return fun ec => do
      let (irs, hs) ← es ec
      let after := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp4 (mkConst ``Ty.denote) inf.R inf.Rt inf.instST tyInt)
        (mkApp4 (mkConst ``Env) inf.R inf.Rt inf.instST (listTy scIn.tys)) iEnc
        (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp4 (mkConst ``Ty.denote) inf.R inf.Rt inf.instST tyReal)
          (mkApp4 (mkConst ``Env) inf.R inf.Rt inf.instST (listTy sc.tys)) gb sc.ρ)
      let hs := hint hs (← mkEq (← mkAppM ``Stmt.eval #[ec.c, irs, ρb]) after)
      return (irs, ← mkLambdaFVars #[i, acc] hs)
  return (ev, en, eg)

/-- `let s := Fin.foldl n g init; b`: `let mut acc := init; for i in [0:n] do …`, then `b` with `s` the
accumulator (`Lemmas.foldl`). -/
partial def compileFoldLet (sName : Name) (fold b : Lean.Expr) : CM Emit := do
  let R := (← info).R
  let sc ← scope
  let (ev, en, eg) ← compileFoldParts fold
  let (eb, sFv) ← withLocal sName R fun s' => do
    let sc' : Scope := { tys := tyReal :: sc.tys, vars := s'.fvarId! :: sc.vars, ρ := ← pushEnv tyReal s' sc }
    return (← withReader (fun (i, _) => (i, sc')) (compileBody (b.instantiate1 s')), s')
  return fun ec => do
    let (irv, hv) ← ev ec
    let (irn, hn) ← en ec
    let (irg, hg) ← eg ec
    let (irb, hb) ← eb ec
    let Γa := listTy (tyReal :: sc.tys)
    let ir := mkApp6 (mkConst ``Body.letMut) ec.S (listTy sc.tys) tyReal tyReal irv
      (mkApp5 (mkConst ``Body.seq) ec.S Γa tyReal (loopIR ec sc.tys irn irg) irb)
    return (ir, ← mkAppM ``Lemmas.foldl #[hv, hn, hg, ← mkLambdaFVars #[sFv] hb])

/-- A statement that sets the scalar variable number `k` of the scope to the value of `e` (with `let`s and folds
as in `compileBody`): the proof is `s.eval c ρ = Env.set v e ρ`. -/
partial def compileStmt (e : Lean.Expr) (k : Nat) : CM Emit := do
  let e := e.consumeMData
  let R := (← info).R
  let sc ← scope
  if let .letE n t v b _ := e then
    if ← isDefEq t R then
      if v.isAppOfArity ``Fin.foldl 4 then
        let (ev, en, eg) ← compileFoldParts v
        let (et, sFv) ← withLocal n R fun s' => do
          let sc' : Scope := { tys := tyReal :: sc.tys, vars := s'.fvarId! :: sc.vars, ρ := ← pushEnv tyReal s' sc }
          return (← withReader (fun (i, _) => (i, sc')) (compileStmt (b.instantiate1 s') (k + 1)), s')
        return fun ec => do
          let (irv, hv) ← ev ec
          let (irn, hn) ← en ec
          let (irg, hg) ← eg ec
          let (irt, ht) ← et ec
          let Γa := listTy (tyReal :: sc.tys)
          let ir := mkApp5 (mkConst ``Stmt.letMut) ec.S (listTy sc.tys) tyReal irv
            (mkApp4 (mkConst ``Stmt.seq) ec.S Γa (loopIR ec sc.tys irn irg) irt)
          return (ir, ← mkAppM ``Lemmas.stmtFold #[hv, hn, hg, ← mkLambdaFVars #[sFv] ht])
      let ev ← compileReal v
      let (es, yFv) ← withLocal n t fun y => do
        let sc' : Scope := { tys := tyReal :: sc.tys, vars := y.fvarId! :: sc.vars, ρ := ← pushEnv tyReal y sc }
        return (← withReader (fun (i, _) => (i, sc')) (compileStmt (b.instantiate1 y) (k + 1)), y)
      return fun ec => do
        let (irv, hv) ← ev ec
        let (irs, hs) ← es ec
        let ir := mkApp5 (mkConst ``Stmt.letMut) ec.S (listTy sc.tys) tyReal irv irs
        return (ir, ← mkAppM ``Lemmas.stmtLet #[hv, ← mkLambdaFVars #[yFv] hs])
    return ← compileStmt (b.instantiate1 v) k
  let e ← exposeFolds (← Core.betaReduce e)
  if let some e' ← floatLet? e then return ← compileStmt e' k
  if let some fold ← findFold? e then
    if ← isDefEq (← inferType fold) R then
      return ← compileStmt (mkLet `s R fold (← kabstract e fold)) k
  let er ← compileReal e
  return fun ec => do
    let (ir, pf) ← er ec
    let v ← mkVar sc.tys k
    let st := mkApp5 (mkConst ``Stmt.assign) ec.S (listTy sc.tys) tyReal v ir
    return (st, ← mkAppM ``Lemmas.stmtRet #[v, pf])

end

/-- `(x₀, (x₁, …, ()))` of the types `tys`. -/
def mkTuple (tys : List Lean.Expr) (xs : List Lean.Expr) : MetaM Lean.Expr := do
  match tys, xs with
  | τ :: tys, x :: xs => do
    let rest ← mkTuple tys xs
    return mkApp4 (mkConst ``Prod.mk [0, 0]) τ (← inferType rest) x rest
  | _, _ => return mkConst ``Unit.unit

/-- The equations `lhs = rhs` tagged `@[kernel_rewrite]`. -/
initialize kernelRewriteExt : SimpleScopedEnvExtension Name (Array Name) ←
  registerSimpleScopedEnvExtension { addEntry := fun s n => s.push n, initial := #[] }

initialize registerBuiltinAttribute {
  name := `kernel_rewrite
  descr := "an equation `lhs = rhs` that `compile_ofFn` rewrites with before it translates a body: the way to give \
    the translator a function in a form it translates (a fold as `Fin.foldl`)"
  add := fun decl _ kind => kernelRewriteExt.add decl kind
}

/-- The body rewritten by the equations tagged `@[kernel_rewrite]` (`simp only` with them, keeping the `let`s), with
the proof `body = body'`; `none` if none applies. -/
def rewriteBody (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let names := kernelRewriteExt.getState (← getEnv)
  if names.isEmpty then return none
  let mut thms : SimpTheorems := {}
  for n in names do thms ← thms.addConst n
  let mut cfg : Simp.Config := {}
  cfg := { cfg with zeta := false, zetaDelta := false, proj := false, iota := false }
  cfg := { cfg with autoUnfold := false, unfoldPartialApp := false }
  let ctx ← Simp.mkContext (config := cfg) (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  let (r, _) ← simp e ctx (simprocs := #[])
  if r.expr == e then return none
  return some (r.expr, ← r.getProof)

/-- The translation of a goal `OfFnKernel R f`: the arguments of the goal, the kernel, its parameters and its
inputs, and the proof of the field `evalAt_eq`. -/
structure Result where
  args : Array Lean.Expr
  /-- The captured values of the parameters and the captured tensors, in order. -/
  paramVals : Array Lean.Expr
  bufVals : Array Lean.Expr
  kernel : Lean.Expr
  params : Lean.Expr
  ins : Lean.Expr
  evalAtEq : Lean.Expr

/-- **`compile_ofFn`** on the goal `OfFnKernel R f`: the translation, not yet assigned. -/
def compileOfFn (goal : MVarId) : MetaM Result := goal.withContext do
  let ty ← whnfR (← instantiateMVars (← goal.getType))
  unless ty.isAppOfArity ``OfFnKernel 15 do
    throwError "compile_ofFn: the goal is not `OfFnKernel R f`:{indentExpr ty}"
  let args := ty.getAppArgs
  let R := args[0]!; let Rt := args[3]!; let instST := args[4]!
  let J := args[8]!; let sh := args[12]!; let f := args[14]!
  let jName := match f with | .lam n .. => n | _ => `j
  withLocalDeclD jName J fun j => do
    let body0 := (mkApp f j).headBeta
    -- the equations tagged `@[kernel_rewrite]`, applied first
    let (body, hRw?) ← match ← rewriteBody body0 with
      | some (b, h) => pure (b, some h)
      | none => pure (body0, none)
    let jd ← j.fvarId!.getDecl
    let unitTy := mkConst ``Unit
    let _ := unitTy
    let inf : Info := { R, Rt, instST, locals := #[j.fvarId!], item := j.fvarId! }
    let sc0 : Scope := { ρ := mkConst ``Unit.unit }
    let (eb, st) ← ((compileBody body).run (inf, sc0)).run {}
    -- the signature
    let paramTys := st.params.toList.map (·.ty)
    let bufTys := st.bufs.toList.map fun _ => tyReal
    let S := mkApp3 (mkConst ``Sig.mk) (listTy paramTys) (listTy bufTys) (listTy [])
    let denote (τ : Lean.Expr) := mkApp4 (mkConst ``Ty.denote) R Rt instST τ
    let params ← mkTuple (paramTys.map denote) (st.params.toList.map (·.val))
    let abs ← st.bufs.toList.mapM fun x => do mkAppM ``AnyBuf.ofTensor #[← mkAppM ``flatT #[x]]
    let anyTys ← abs.mapM inferType
    let ins ← mkTuple anyTys abs
    let views ← mkAppM ``Ins.views #[listTy bufTys, ins]
    let gid ← mkAppM ``Fin.val #[← mkAppM ``IndexType.toFin #[j]]
    let odims ← mkAppM ``HTuple.toList #[sh]
    let c ← mkAppOptM ``Ctx.mk #[R, Rt, instST, S, params, views, gid, odims]
    let ec : ECtx := { S, c, params, views, odims, paramTys, bufTys }
    let (irBody, pf) ← withExistingLocalDecls (jd :: st.decls.toList) (eb ec)
    if irBody.hasFVar then
      throwError "compile_ofFn: internal error: the kernel depends on a variable{indentExpr irBody}"
    let kernel := mkApp3 (mkConst ``ElemKernel.mk) tyReal S irBody
    let evalAt ← mkAppM ``ElemKernel.evalAt #[kernel, params, views, gid, odims]
    let pf ← match hRw? with
      | some h => mkEqTrans (hint pf (← mkEq evalAt body)) (← mkEqSymm h)
      | none => pure pf
    let pf := hint pf (← mkEq evalAt (mkApp f j))
    let pfAll ← mkLambdaFVars #[j] pf
    return { args, paramVals := st.params.map (·.val), bufVals := st.bufs, kernel, params, ins, evalAtEq := pfAll }

end

end NumLean.KernelLang.Compile
