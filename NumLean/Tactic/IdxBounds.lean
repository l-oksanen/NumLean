/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Index.IdxLemmas
public import NumLean.Index.Idx.Machine
public import NumLean.Index.Idx.MachineLemmas
public import NumLean.Tactic.GetTensorElem
public import NumLean.Tactic.TBounds

/-!
# `idx_bounds`: index bounds of `Idx` arithmetic and of machine-integer arithmetic

The `idx_bounds` tactic proves the bounds of an `Idx` index or of `Idx` arithmetic, such as
`-1 ≤ i - 1 ∧ i - 1 < n + 1` for `i : Idx 0 n` (the bound of `x[i - 1]` on `R^[Idx (-1) (n + 1)]`), and the
bounds of `Int64`/`Int32` arithmetic, such as `0 ≤ (i + 1).toInt ∧ (i + 1).toInt < n` for `i : Int64` (the
bound of `x[i + 1]` on `R^[n]`), from the hypotheses at hand:

1. it fails at once, before any `simp` or `omega`, when no local of the context is an `Idx` or an `IdxOf`
   (`Idx64`, `Idx32`) and the target mentions none of `Idx`, `IdxOf`, `Int64.toInt`, `Int32.toInt`;
2. it rewrites the raw arithmetic `i ± k` and the typed `Idx.addInt`, `Idx.subInt`, `Idx.rev` to `Int`
   arithmetic on `Idx.val` (the `simp` lemmas of `NumLean/Index/IdxLemmas.lean`), the raw arithmetic `i ± k` of
   an `Idx64` or `Idx32` to machine arithmetic on `IdxOf.val` (`IdxOf.Lemmas.hAdd_nat_int64` and the others of
   `NumLean/Index/Idx/MachineLemmas.lean`), and reduces the tuple projections of product indices;
3. it adds `lo ≤ e.val` and `e.val < hi` for every local `e : Idx lo hi` and every `Idx.val e` of the
   target, the domain `e.mem` of every local `e : IdxOf α lo hi` and every `IdxOf.val e` of the target, such
   as `e = i.rev64` (for `Idx64 lo hi`, `lo ≤ e.val.toInt ∧ e.val.toInt < hi`), and the range of the width, `-2^63 ≤ e.toInt` and
   `e.toInt < 2^63` (`Int64.le_toInt`, `Int64.toInt_lt`, and the `Int32` ones), for every machine integer `e`
   of the target under a `toInt` and its operands under `+`, `-`, `*` and negation;
4. when the target mentions `Int64.toInt` or `Int32.toInt`, it rewrites the `toInt` of machine arithmetic to
   integer arithmetic: the core lemmas `Int64.toInt_add`, `toInt_sub`, `toInt_mul`, `toInt_neg`, `toInt_ofNat`,
   ... give `(a.toInt + b.toInt).bmod (2 ^ 64)`, and `Int.bmod_eq_of_le` removes the `bmod`, with the side
   conditions (no overflow) proved by `omega` from the hypotheses of step 3 and of the context. A wrap-around
   the hypotheses do not exclude stays a `bmod` and `omega` fails;
5. it calls `omega`.

So `x[i + 1]`, `x[i - 1]` and `x[n.toInt64 - 1 - i]` with `i : Int64` need hypotheses that bound `i` and the
size (`0 ≤ i.toInt`, `i.toInt < n`, `n < 2^63`) in the signature, and no proof in the body. A size `n : Nat`
enters machine arithmetic as `n.toInt64` (`Nat.toInt64`); there is no `NatCast Int64` instance.

`idx_bounds` is registered as a `get_elem_tactic_extensible` rule after the rules of `tbounds` and
`get_tensor_elem_tactic`, so it is tried first; the check of step 1 keeps it cheap on the goals without
`Idx` or machine integers, and on these goals it runs before the slow `ring_nf at *; nlinarith` fallback of
`tbounds`.

The tests are in `Tests/Index/Idx.lean` and `Tests/Index/RawIndex.lean`.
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

/-- Accumulate the indices `e` of the subterms `Idx.val e` and `IdxOf.val e` of `t` (without loose bound
variables); `e` is an `Idx` or an `IdxOf` that need not be a local, such as `i.rev64`. -/
meta def valArgs (t : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let acc :=
    if (t.isAppOfArity ``Idx.val 3 || t.isAppOfArity ``IdxOf.val 6) && !t.hasLooseBVars
        && !acc.contains t.appArg! then
      acc.push t.appArg!
    else acc
  match t with
  | .app f a => valArgs a (valArgs f acc)
  | .lam _ d b _ | .forallE _ d b _ => valArgs b (valArgs d acc)
  | .letE _ ty v b _ => valArgs b (valArgs v (valArgs ty acc))
  | .mdata _ e | .proj _ _ e => valArgs e acc
  | _ => acc

/-- The machine-integer types: the `toInt` function and the lemmas of the range of the width. -/
meta def machineInts : Array (Name × Name × Name) :=
  #[(``Int64.toInt, ``Int64.le_toInt, ``Int64.toInt_lt), (``Int32.toInt, ``Int32.le_toInt, ``Int32.toInt_lt)]

/-- Whether `e` mentions `Int64.toInt` or `Int32.toInt`. -/
meta def mentionsToInt (e : Expr) : Bool :=
  (e.find? fun e => e.isConstOf ``Int64.toInt || e.isConstOf ``Int32.toInt).isSome

/-- Accumulate `e` and its operands under `+`, `-`, `*` and negation, numerals excluded. -/
meta partial def machineOperands (e : Expr) (acc : Array Expr) : Array Expr :=
  if e.hasLooseBVars || e.isAppOf ``OfNat.ofNat || acc.contains e then acc
  else
    let acc := acc.push e
    if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 || e.isAppOfArity ``HMul.hMul 6 then
      machineOperands e.appArg! (machineOperands e.appFn!.appArg! acc)
    else if e.isAppOfArity ``Neg.neg 3 then
      machineOperands e.appArg! acc
    else acc

/-- Accumulate, for every subterm `toInt e` of `t` (`Int64.toInt` or `Int32.toInt`), the machine integers
`e` and its operands (`machineOperands`), each with the index of its type in `machineInts`. -/
meta def toIntArgs (t : Expr) (acc : Array (Nat × Expr) := #[]) : Array (Nat × Expr) :=
  let acc := match t with
    | .app (.const c _) e =>
      match machineInts.findIdx? (·.1 == c) with
      | some k =>
        (machineOperands e #[]).foldl (init := acc) fun acc e =>
          if acc.contains (k, e) then acc else acc.push (k, e)
      | none => acc
    | _ => acc
  match t with
  | .app f a => toIntArgs a (toIntArgs f acc)
  | .lam _ d b _ | .forallE _ d b _ => toIntArgs b (toIntArgs d acc)
  | .letE _ ty v b _ => toIntArgs b (toIntArgs v (toIntArgs ty acc))
  | .mdata _ e | .proj _ _ e => toIntArgs e acc
  | _ => acc

/-- The tactic `idx_bounds`; see the module docstring. -/
meta def idxBoundsCore : TacticM Unit := do
  let target ← instantiateMVars (← getMainTarget)
  let locals ← withMainContext idxLocals
  -- Fail fast: this rule is tried first on every `get_elem_tactic` goal of the library.
  if locals.isEmpty && !mentionsIdx target && !mentionsToInt target then
    throwError "idx_bounds: neither the goal nor the context mentions `Idx`"
  evalTactic (← `(tactic| try simp only [Idx.Lemmas.hAdd_int, Idx.Lemmas.hSub_int, Idx.Lemmas.hAdd_nat, Idx.Lemmas.hSub_nat,
    Idx.Lemmas.val_addInt, Idx.Lemmas.val_subInt, Idx.Lemmas.val_rev, IdxOf.Lemmas.hAdd_val, IdxOf.Lemmas.hSub_val, IdxOf.Lemmas.hAdd_nat_int64,
    IdxOf.Lemmas.hSub_nat_int64, IdxOf.Lemmas.hAdd_nat_int32, IdxOf.Lemmas.hSub_nat_int32, and_true, true_and]))
  if (← getGoals).isEmpty then return
  let machine ← withMainContext do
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
    -- The range of the width of every machine integer under a `toInt` of the target.
    let machineArgs := toIntArgs target
    for (k, e) in machineArgs do
      let (_, le, lt) := machineInts[k]!
      for bound in [le, lt] do
        let proof := mkApp (mkConst bound) e
        hyps := hyps.push { userName := `hidx, type := ← inferType proof, value := proof }
    let (_, g) ← (← getMainGoal).assertHypotheses hyps
    replaceMainGoal [g]
    return !machineArgs.isEmpty || mentionsToInt target
  if machine then
    -- `toInt` of machine arithmetic to integer arithmetic; the `bmod` goes when `omega` excludes overflow.
    evalTactic (← `(tactic| try simp (disch := omega) only [Int64.toInt_add, Int64.toInt_sub,
      Int64.toInt_mul, Int64.toInt_neg, Int64.toInt_zero, Int64.toInt_one, Int64.toInt_ofNat,
      Int64.toInt_ofNat', Int64.size, Nat.toInt64, Int32.toInt_add, Int32.toInt_sub, Int32.toInt_mul,
      Int32.toInt_neg, Int32.toInt_zero, Int32.toInt_one, Int32.toInt_ofNat, Int32.toInt_ofNat',
      Int32.size, Nat.toInt32, Int.bmod_eq_of_le, and_true, true_and]))
    if (← getGoals).isEmpty then return
  evalTactic (← `(tactic| omega))

end IdxBounds

/-- Proves the bounds of an `Idx` index, of `Idx` arithmetic or of `Int64`/`Int32` arithmetic by `omega`, from
the bounds of the `Idx` terms and of the machine integers in the goal and the context; the `toInt` of machine
arithmetic is rewritten to integer arithmetic when the hypotheses exclude overflow. Fails at once on goals
without `Idx` or machine integers. -/
elab "idx_bounds" : tactic => IdxBounds.idxBoundsCore

macro_rules | `(tactic| get_elem_tactic_extensible) => `(tactic| idx_bounds)

end NumLean
