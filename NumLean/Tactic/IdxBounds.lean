module

public import NumLean.Index.IdxLemmas
public import NumLean.Index.IdxMachine
public import NumLean.Tactic.GetTensorElem
public import NumLean.Tactic.TBounds

/-!
# `idx_bounds`: index bounds of `Idx` arithmetic

The `idx_bounds` tactic proves the bounds of an `Idx` index or of `Idx` arithmetic, such as
`-1 ≤ i - 1 ∧ i - 1 < n + 1` for `i : Idx 0 n` (the bound of `x[i - 1]` on `R^[Idx (-1) (n + 1)]`):

1. it fails at once, before any `simp` or `omega`, when neither the target nor a local of the context
   mentions `Idx` or `IdxOf` (`Idx64`, `Idx32`);
2. it rewrites the raw arithmetic `i ± k` and the typed `Idx.addInt`, `Idx.subInt`, `Idx.rev` to `Int`
   arithmetic on `Idx.val` (the `simp` lemmas of `NumLean/Index/IdxLemmas.lean`) and reduces the tuple
   projections of product indices;
3. it adds `lo ≤ e.val` and `e.val < hi` for every local `e : Idx lo hi` and every `Idx.val e` of the
   target, and the domain `e.mem` of every local `e : IdxOf α lo hi` (for `Idx64 lo hi`,
   `lo ≤ e.val.toInt ∧ e.val.toInt < hi`);
4. it calls `omega`.

`idx_bounds` is registered as a `get_elem_tactic_extensible` rule after the rules of `tbounds` and
`get_tensor_elem_tactic`, so it is tried first; the check of step 1 keeps it cheap on the goals without
`Idx`, and on `Idx` goals it runs before the slow `ring_nf at *; nlinarith` fallback of `tbounds`.

The tests are in `Tests/Index/Idx.lean`.
-/

@[expose] public section

open Lean Elab Tactic Meta

namespace NumLean

namespace IdxBounds

/-- Whether `e` mentions `Idx`, `IdxOf` or a declaration of their namespaces (`Idx.val`, `Idx.rev`,
`IdxOf.val`, the instances of the raw arithmetic, ...). -/
meta def mentionsIdx (e : Expr) : Bool :=
  (e.find? fun e => match e with
    | .const n _ => (``Idx).isPrefixOf n || (``IdxOf).isPrefixOf n
    | _ => false).isSome

/-- The locals of the context whose type is `Idx lo hi` or `IdxOf α lo hi`. -/
meta def idxLocals : MetaM (Array Expr) := do
  (← getLCtx).foldlM (init := #[]) fun acc decl => do
    if decl.isImplementationDetail then return acc
    let head := (← instantiateMVars decl.type).getAppFn
    if head.isConstOf ``Idx || head.isConstOf ``IdxOf then
      return acc.push decl.toExpr
    return acc

/-- Accumulate the indices `e` of the subterms `Idx.val e` of `t` (without loose bound variables). -/
meta def valArgs (t : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc :=
    if t.isAppOfArity ``Idx.val 3 && !t.hasLooseBVars && !acc.contains t.appArg! then
      acc.push t.appArg!
    else acc
  match t with
  | .app f a => valArgs a (valArgs f acc)
  | .lam _ d b _ | .forallE _ d b _ => valArgs b (valArgs d acc)
  | .letE _ ty v b _ => valArgs b (valArgs v (valArgs ty acc))
  | .mdata _ e | .proj _ _ e => valArgs e acc
  | _ => acc

/-- The tactic `idx_bounds`; see the module docstring. -/
meta def idxBoundsCore : TacticM Unit := do
  let target ← instantiateMVars (← getMainTarget)
  let locals ← withMainContext idxLocals
  -- Fail fast: this rule is tried first on every `get_elem_tactic` goal of the library.
  if locals.isEmpty && !mentionsIdx target then
    throwError "idx_bounds: neither the goal nor the context mentions `Idx`"
  evalTactic (← `(tactic| try simp only [Idx.hAdd_int, Idx.hSub_int, Idx.hAdd_nat, Idx.hSub_nat,
    Idx.val_addInt, Idx.val_subInt, Idx.val_rev, and_true, true_and]))
  if (← getGoals).isEmpty then return
  withMainContext do
    let target ← instantiateMVars (← getMainTarget)
    let mut idxs := locals
    for e in valArgs target do
      unless idxs.contains e do idxs := idxs.push e
    let mut hyps : Array Hypothesis := #[]
    for e in idxs do
      if (← whnfR (← inferType e)).getAppFn.isConstOf ``IdxOf then
        -- The domain of the raw value, e.g. `lo ≤ e.val.toInt ∧ e.val.toInt < hi` for `Idx64 lo hi`.
        let proof ← mkAppM ``IdxOf.mem #[e]
        let type := (← instantiateMVars (← inferType proof)).headBeta
        hyps := hyps.push { userName := `hidx, type, value := proof }
      else
        for bound in [``Idx.lo_le, ``Idx.lt_hi] do
          let proof ← mkAppM bound #[e]
          hyps := hyps.push { userName := `hidx, type := ← inferType proof, value := proof }
    let (_, g) ← (← getMainGoal).assertHypotheses hyps
    replaceMainGoal [g]
  evalTactic (← `(tactic| omega))

end IdxBounds

/-- Proves the bounds of an `Idx` index or of `Idx` arithmetic by `omega`, from the bounds of the `Idx`
terms in the goal and the context. Fails at once on goals without `Idx`. -/
elab "idx_bounds" : tactic => IdxBounds.idxBoundsCore

macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| idx_bounds)

end NumLean
