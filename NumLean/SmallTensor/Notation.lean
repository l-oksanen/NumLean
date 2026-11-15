module

public import NumLean.SmallTensor.GetElemLemmas
public import NumLean.Tensor.Internal.Notation.Elab
public meta import NumLean.Tensor.Internal.Notation.Elab
public import Lean.Elab.Term
public import Lean.PrettyPrinter.Delaborator

/-!
# `⊞` builder notation for `SmallTensor`

The `⊞ i j => body` of `NumLean/Tensor/Internal/Notation/Elab.lean` builds a `Tensor` (`R^[…]`). The
elaborator below, registered for the same syntax and tried first, builds a `SmallTensor` when the
expected type is an application of `SmallTensor` (after `instantiateMVars`, without unfolding):

* expected type `SmallTensor R s`: `SmallTensor.ofFn` (through an index adapter, see below);
* expected type unknown (none, or an unassigned metavariable): it postpones (`tryPostpone`), so that
  in `acc + ⊞ k => f k` (`binop%`) it is resumed once `binop%` has given the leaf the type of `acc`;
* otherwise, or when no type ever arrives: `unsupportedSyntax`, and the `Tensor` elaborator runs,
  so every `Tensor` case and `⊞` with no expected type still build a `Tensor`.

Binders follow the shape, as for `R^[…]`:

* `h(n)`: one binder `Fin n` (`⊞ i => …`), through `SmallTensor.ofFn1`;
* `h(m, n)`: two curried binders `Fin m`, `Fin n` (`⊞ i j => …`), through `SmallTensor.ofFn2`;
* every other case, and one binder at `h(m, n)`: one binder over `FinHTuple s`, `SmallTensor.ofFn`.

The adapters destructure the multi-index (`FinHTuple.toFin1`/`toFin2`, which fold at the literal
indices of the generated `ofFn`) and apply the body as `inline (f i j)`: the body is used once per
component, and without the marker it is lambda-lifted. A body that does not depend on the
binders (`⊞ _ => c`) elaborates to `SmallTensor.const c`: `ofFn` of a constant function does not compile at
a covered shape (see `Ops.lean`), and every fill goes through `const`. App unexpanders print `ofFn`,
`ofFn1` and `ofFn2` back as `⊞ …`.
-/

@[expose] public section

namespace NumLean

open Tensor

namespace FinHTuple

/-- The `Fin` of a rank-1 multi-index, by destructuring (it folds at a constructor). -/
@[inline] def toFin1 {n : Nat} : FinHTuple h(n) → Fin n
  | ⟨.leaf i, h⟩ => ⟨i, h⟩

/-- The pair of `Fin`s of a rank-2 multi-index, by destructuring. -/
@[inline] def toFin2 {m n : Nat} : FinHTuple h(m, n) → Fin m × Fin n
  | ⟨.prod (.leaf i) (.leaf j), h⟩ => (⟨i, h.1⟩, ⟨j, h.2⟩)

@[simp] theorem toFin1_ix1 {n : Nat} (i : Fin n) : toFin1 (ix1 i) = i := rfl

/-- The destructuring `toFin1` is `FinHTuple.toFin`. -/
theorem toFin1_eq_toFin {n : Nat} (i : FinHTuple h(n)) : toFin1 i = i.toFin := by
  calc toFin1 i = toFin1 (ix1 i.toFin) := by rw [ix1_eq_ofFin, FinHTuple.ofFin_toFin]
    _ = i.toFin := toFin1_ix1 _

@[simp] theorem toFin2_ix2 {m n : Nat} (i : Fin m) (j : Fin n) : toFin2 (ix2 i j) = (i, j) := rfl

end FinHTuple

namespace SmallTensor

variable {R : Type} {Rs : {r : Rank} → Shape r → Type} [SmallTensorOps R Rs]

/-- The vector with components `f i`, `i : Fin n`. The application of `f` is marked `inline`:
`f` is used once per component, and without the marker it is lambda-lifted. -/
@[inline] def ofFn1 {n : Nat} (f : Fin n → R) : SmallTensor R h(n) :=
  SmallTensor.ofFn fun i => inline (f (FinHTuple.toFin1 i))

/-- The matrix with entries `f i j`, `i : Fin m`, `j : Fin n`; `f` is applied under `inline`, as in
`ofFn1`. -/
@[inline] def ofFn2 {m n : Nat} (f : Fin m → Fin n → R) : SmallTensor R h(m, n) :=
  SmallTensor.ofFn fun ij => match FinHTuple.toFin2 ij with | (i, j) => inline (f i j)

@[simp] theorem getElem_ofFn1 {n : Nat} (f : Fin n → R) (i : ℕ) (hi : i < n) :
    (ofFn1 f : SmallTensor R h(n))[i] = f ⟨i, hi⟩ :=
  SmallTensorOps.get_ofFn _ _

@[simp] theorem getElem_ofFn2 {m n : Nat} (f : Fin m → Fin n → R) (i j : ℕ) (hi : i < m)
    (hj : j < n) : (ofFn2 f : SmallTensor R h(m, n))[i, j] = f ⟨i, hi⟩ ⟨j, hj⟩ :=
  SmallTensorOps.get_ofFn _ _

end SmallTensor

open Lean Lean.Elab Lean.Elab.Term Lean.Meta

/-- The extents of `s` when it is `h(n)` (`[n]`) or `h(m, n)` (`[m, n]`), up to reducible unfolding;
`[]` otherwise. They decide the `Fin` binders of `⊞`. -/
private meta def finExtents (s : Expr) : MetaM (List Expr) := do
  let s ← whnfR (← instantiateMVars s)
  if s.isAppOfArity ``HTuple.leaf 2 then return [s.appArg!]
  if s.isAppOfArity ``HTuple.prod 5 then
    let a ← whnfR s.appFn!.appArg!
    let b ← whnfR s.appArg!
    if a.isAppOfArity ``HTuple.leaf 2 && b.isAppOfArity ``HTuple.leaf 2 then
      return [a.appArg!, b.appArg!]
  return []

/-- The number of leading lambdas of `e` and its body under them. -/
private meta def peelLams : Expr → Nat → Nat × Expr
  | .lam _ _ b _, k => peelLams b (k + 1)
  | e, k => (k, e)

/-- `⊞ … => body` at an expected type `SmallTensor R s`; postponed while the expected type is
unknown, `unsupportedSyntax` (so the `Tensor` builder runs) for every other expected type.

The function is elaborated against `Fin n → R` (`h(n)`, one binder), `Fin m → Fin n → R`
(`h(m, n)`, two binders) or `FinHTuple s → R`, and wrapped in `ofFn1`, `ofFn2` or `ofFn`. A body that
does not depend on the binders is `SmallTensor.const body`: `ofFn` of a constant function does not
compile at a covered shape (the `inline` marker on the component). -/
@[term_elab Tensor.tensorOfFnNotationParser]
meta def elabSmallTensorOfFnNotation : TermElab := fun stx expectedType? => do
  let `(term| ⊞ $bs:funBinder* => $body:term) := stx
    | throwUnsupportedSyntax
  let expectedType? ← expectedType?.mapM instantiateMVars
  -- unknown expected type: wait for it (`binop%` assigns the type of the other operand)
  if expectedType?.all (·.getAppFn.isMVar) then
    tryPostpone
    throwUnsupportedSyntax
  let some expectedType := expectedType? | throwUnsupportedSyntax
  unless expectedType.isAppOfArity ``SmallTensor 5 do throwUnsupportedSyntax
  let args := expectedType.getAppArgs
  let R := args[0]!
  let fin (n : Expr) : Expr := mkApp (mkConst ``Fin) n
  let generic : TermElabM (Expr × Expr) := do
    pure (mkAppN (mkConst ``SmallTensor.ofFn) (args.extract 0 5),
      ← mkArrow (← mkAppM ``FinHTuple #[args[4]!]) R)
  -- the builder and the function type it takes
  let (builder, fnType) ← do
    match ← finExtents args[4]!, bs.size with
    | [n], 1 =>
      pure (mkAppN (mkConst ``SmallTensor.ofFn1) (args.extract 0 3 |>.push n), ← mkArrow (fin n) R)
    | [m, n], 2 =>
      pure (mkAppN (mkConst ``SmallTensor.ofFn2) (args.extract 0 3 |>.push m |>.push n),
        ← mkArrow (fin m) (← mkArrow (fin n) R))
    | _, _ => generic
  let elabFn (fnType : Expr) : TermElabM Expr := do
    let fn ← elabTermEnsuringType (← `(term| fun $bs* => $body)) fnType
    synthesizeSyntheticMVarsNoPostponing
    instantiateMVars fn
  -- a `Fin` binder first; a binder annotated with the multi-index (`⊞ (i : FinHTuple s) => …`)
  -- falls back to `ofFn`
  let (builder, fn) ← do
    if builder.isAppOf ``SmallTensor.ofFn then pure (builder, ← elabFn fnType)
    else
      let saved ← saveState
      try pure (builder, ← withoutErrToSorry (elabFn fnType))
      catch _ =>
        saved.restore
        let (builder', fnType') ← generic
        try pure (builder', ← withoutErrToSorry (elabFn fnType'))
        catch _ =>
          -- neither reading elaborates: report the errors of the `Fin` one
          saved.restore
          pure (builder, ← elabFn fnType)
  let (k, c) := peelLams fn 0
  let out :=
    if k == bs.size && !c.hasLooseBVars then
      mkAppN (mkConst ``SmallTensor.const) (args.push c)
    else
      mkApp builder fn
  Term.ensureHasType (some expectedType) out

open Lean.PrettyPrinter in
/-- `SmallTensor.ofFn f`, `ofFn1 f`, `ofFn2 f` print as `⊞ …`, like `Tensor.ofFn`. -/
@[app_unexpander SmallTensor.ofFn]
meta def unexpandSmallTensorOfFn : Unexpander
  | `($(_) $f) => unexpandBuilder f
  | _ => throw ()
where
  unexpandBuilder (f : Term) : UnexpandM Term :=
    match f with
    | `(term| fun $bs:funBinder* => $body:term) => `(term| ⊞ $bs* => $body)
    | _ => throw ()

open Lean.PrettyPrinter in
@[app_unexpander SmallTensor.ofFn1]
meta def unexpandSmallTensorOfFn1 : Unexpander
  | `($(_) $f) => unexpandSmallTensorOfFn.unexpandBuilder f
  | _ => throw ()

open Lean.PrettyPrinter in
@[app_unexpander SmallTensor.ofFn2]
meta def unexpandSmallTensorOfFn2 : Unexpander
  | `($(_) $f) => unexpandSmallTensorOfFn.unexpandBuilder f
  | _ => throw ()

end NumLean
