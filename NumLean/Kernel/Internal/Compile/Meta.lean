module

public import Mathlib.Data.Fin.VecNotation

/-!
# Meta helpers of the `compile_kernel` rules

The helpers shared by the rule procedures of `Kernel/Internal/Compile/Rules.lean` (`KernelExpr`) and
`Kernel/Internal/Compile/ComplexRules.lean` (`ComplexKernelExpr`, `RealKernelExpr`), so that each rule procedure is
a short call:
* `isKernelLiteral`: the syntactic test for a numeric literal;
* `collectParamsOfTypes`, `assignParamVector`, `collectKernelParams`: the collection rule, which
  finds the captured scalars (parameters) of a term and sets the parameter vectors;
* `kernelLit?`: the literal rule;
* `kernelParam?`: the parameter rule;
* `throwKernelUnsupported`: the error of the unsupported-term rule.

The module has no `compile_kernel` rule itself. Callers of the tactic import
`NumLean.Kernel` (see `Kernel/Compile.lean`).
-/

@[expose] public section

namespace NumLean.KernelExpr

/-- Whether `e` is a numeric literal of a scalar type, syntactically: `OfNat.ofNat _ n _` with a
raw natural literal `n`, `OfScientific.ofScientific _ _ m s x` with raw natural literals `m`, `x`
and `s` one of `Bool.true`, `Bool.false`, or `Neg.neg` of one of these (so that `-2.5` is one
literal). The test does not look at the scalar type, so it works at every `K`. -/
meta def isKernelLiteral (e : Lean.Expr) : Bool :=
  let isUnsigned (e : Lean.Expr) : Bool :=
    (e.isAppOfArity ``OfNat.ofNat 3 && e.appFn!.appArg!.isRawNatLit) ||
      (e.isAppOfArity ``OfScientific.ofScientific 5 &&
        e.appFn!.appFn!.appArg!.isRawNatLit &&
        (e.appFn!.appArg!.isConstOf ``Bool.true || e.appFn!.appArg!.isConstOf ``Bool.false) &&
        e.appArg!.isRawNatLit)
  isUnsigned e || (e.isAppOfArity ``Neg.neg 3 && isUnsigned e.appArg!)

meta section

open Qq

open Lean Meta in
/-- The parameters of a kernel term `e` with input vector `vars` (the captured scalars of
`Kernel/Compile.lean`), sorted by type: `types` lists the scalar types of the kernel (`#[K]` for `KernelExpr K`, `#[R, K]` for a
complex kernel), `e` has type `types[i]`, and `acc[j]` collects the parameters of type `types[j]`.
The parameters are the maximal subterms, walking `e` left to right, that do not contain `vars`
and are not literals (`isKernelLiteral`); each is appended to the array of its type. The walk
descends only into arguments whose type is one of `types` (at reducible transparency; not into type
or instance arguments, nor under binders) and stops at a collected subterm; a subterm already in
its array (syntactically) is not added again. An argument whose type is several of `types` goes to
the first. -/
partial def collectParamsOfTypes (types : Array Expr) (vars : FVarId) (e : Expr) (i : Nat)
    (acc : Array (Array Expr)) : MetaM (Array (Array Expr)) := do
  let e := e.consumeMData
  if !e.containsFVar vars && !e.hasLooseBVars then
    if isKernelLiteral e || acc[i]!.contains e then
      return acc
    return acc.modify i (·.push e)
  unless e.isApp do
    return acc
  let mut acc := acc
  for arg in e.getAppArgs do
    unless arg.hasLooseBVars do
      let argType ← inferType arg
      if let some j ← types.findIdxM? (fun T => withReducible <| isDefEq argType T) then
        acc ← collectParamsOfTypes types vars arg j acc
  return acc

open Lean Meta in
/-- Sets the parameter vector `params : Fin nparam → K` to `![t₀, …, tₙ₋₁]`, the collected
parameters `ps`, and `nparam` to their count, if `params` is still a metavariable (otherwise does
nothing). Fails if `nparam` is fixed to another number; `kind` (`""`, `"real "`, `"complex "`) names
the vector in the error. -/
def assignParamVector (K nparam params : Expr) (ps : Array Expr) (kind : String := "") :
    MetaM Unit := do
  let params ← instantiateMVars params
  unless params.isMVar do
    return
  let n := mkNatLit ps.size
  unless ← isDefEq nparam n do
    throwError "compile_kernel: the term captures {ps.size} {kind}scalars{indentD
      (MessageData.joinSep (ps.toList.map fun p => m!"{p}") ", ")}\nbut the number of {kind}\
      parameters is {← instantiateMVars nparam}"
  let mut vec ← mkAppOptM ``Matrix.vecEmpty #[K]
  for p in ps.reverse do
    vec ← mkAppM ``Matrix.vecCons #[p, vec]
  unless ← isDefEq params vec do
    throwError "compile_kernel: cannot set the parameters{indentExpr params}\nto{indentExpr vec}"

open Lean Meta in
/-- The collection step of the collection rules, on a root goal `k.eval vars params = e` with the
term `e` of the sort `sortIdx`: `types`, `counts`, `params` and `kinds` have one entry per sort
(`#[K]`, `#[nparam]`, `#[params]`, `#[""]` for `KernelExpr`; `#[R, K]`, `#[nrparam, ncparam]`,
`#[rparams, cparams]`, `#["real ", "complex "]` for a complex kernel). While one of the vectors is
still a metavariable, it collects the parameters of `e` by type (`collectParamsOfTypes`) and sets
each free vector to `![t₀, …, tₙ₋₁]` and its count to `n` (`assignParamVector`), each captured
scalar going to the vector of its type, in order of first occurrence. Does nothing when no vector is
free or when `vars` is not a free variable. -/
def collectKernelParams (types counts params : Array Expr) (kinds : Array String)
    (vars e : Expr) (sortIdx : Nat) : MetaM Unit := do
  unless ← params.anyM fun p => return (← instantiateMVars p).isMVar do
    return
  let .fvar varsId ← instantiateMVars vars | return
  let e ← Core.betaReduce (← instantiateMVars e)
  let ps ← collectParamsOfTypes types varsId e sortIdx (types.map fun _ => #[])
  for j in [:types.size] do
    assignParamVector types[j]! counts[j]! params[j]! ps[j]! kinds[j]!

open Lean Meta in
/-- The literal rule: if `e` is a numeric literal (`isKernelLiteral`), the tree `k` is the literal
tree `mkLit e` and the proof is `mkProof e` (`eval_lit` of the sort); otherwise, or if `k` does not
unify with the tree, `none`. -/
def kernelLit? (e k : Expr) (mkLit : Expr → Expr) (mkProof : Expr → MetaM Expr) :
    MetaM (Option Expr) := do
  let e ← instantiateMVars e
  unless isKernelLiteral e do
    return none
  unless ← isDefEq k (mkLit e) do
    return none
  return some (← mkProof e)

open Lean Meta in
/-- The parameter rule: a term `e` that does not contain the inputs `vars` and is not a literal is
the parameter `param i` of its sort, where `params : Fin nparam → T` (the sort's vector) is `![…]`
with `e` at index `i` (compared syntactically). `mkParam idx` builds the tree `param idx`. The proof
is `Eq.refl` with the goal as type hint: `(param i).eval …` reduces to `params i`, which is `e`.
`none` if `e` is not among the parameters, so that the theorem rules (or the error) handle it. -/
def kernelParam? (nparam params vars k e goal : Expr) (mkParam : Expr → Expr) :
    MetaM (Option Expr) := do
  let .fvar varsId ← instantiateMVars vars | return none
  let e ← Core.betaReduce (← instantiateMVars e)
  if e.containsFVar varsId || e.hasLooseBVars || isKernelLiteral e then
    return none
  let (entries, _, tail) ←
    Matrix.matchVecConsPrefix (nparam : Q(Nat)) (← instantiateMVars params)
  unless (← whnfR tail).isAppOf ``Matrix.vecEmpty do
    return none
  let some i := entries.idxOf? e | return none
  let nparam ← instantiateMVars nparam
  let idx ← mkNumeral (mkApp (mkConst ``Fin) nparam) i
  unless ← isDefEq k (mkParam idx) do
    return none
  let goal ← instantiateMVars goal
  let some (_, lhs, _) := goal.eq? | return none
  unless ← withDefault <| isDefEq lhs e do
    return none
  return some (← mkExpectedTypeHint (← mkEqRefl e) goal)

open Lean Meta in
/-- The error of the unsupported-term rules: no other rule handled the term `e`, so
`compile_kernel` fails and names it. The theorem rules handle a term before its subterms, so the
error names the innermost unsupported subterm. `vars`, `k` and `params` are the goal's input
vector, tree and parameter vectors (shown joined by `", "`); `sort` is the word of
the message (`"complex"`, `"real"`, or `""` for none), and `supported` the list after `Supported: `.
When the tree `k` is given rather than searched for, the error also says that the term may only
differ from it. -/
def throwKernelUnsupported {α : Type} (sort supported : String) (vars k e : Expr)
    (params : Array Expr) : MetaM α := do
  let e ← Core.betaReduce (← instantiateMVars e)
  let k ← instantiateMVars k
  let closed := match (← instantiateMVars vars) with
    | .fvar varsId => !e.containsFVar varsId && !e.hasLooseBVars
    | _ => false
  let params ← params.mapM instantiateMVars
  let reason ←
    if closed then
      pure m!"\nIt does not depend on the inputs and is not among the parameters\
        {indentD (MessageData.joinSep (params.toList.map fun p => m!"{p}") ", ")}"
    else if k.isMVar then pure m!""
    else pure m!"\nor it does not match the given tree{indentExpr k}"
  let word := if sort.isEmpty then "" else sort ++ " "
  throwError "compile_kernel: unsupported {word}term{indentExpr e}{reason}\nSupported: {supported}"

end

end NumLean.KernelExpr
