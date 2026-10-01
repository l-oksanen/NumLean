module

public import Batteries.Data.FloatArray
import all Init.Data.FloatArray.Basic
public import NumLean.Experimental.Data.KernelExpr.Basic
public import NumLean.Experimental.Data.KernelExpr.Register
public import NumLean.Tactic.ApplyRuleSets
public import NumLean.Tactic.ApplyRuleSets.RuleProc
public import Mathlib.Logic.Equiv.Basic

@[expose] public section

namespace NumLean

abbrev kernelBoundVars (x : Float) (i : Nat) :
    Array ((t : KernelTypeTag) × KernelType Float t) :=
  #[⟨.real, x⟩, ⟨.nat, i⟩]

/--
`HasKernelExpr x i ctx e kernel` records that the scalar/index expression `e` can be
represented by the typed kernel expression `kernel` when evaluating element `x` at global
index `i` with array context `ctx`.

This is intentionally `FloatArray`-specific for now. The shape mirrors the OpenCL version,
but the array context is plain `FloatArray`; it can later be generalized over a flat-array
interface.
-/
structure HasKernelExpr (x : Float) (i : Nat) (ctx : List FloatArray) {t}
    (e : KernelType Float t) (kernel : KernelExpr Float t) : Prop where
  well_formed : kernel.WellFormed (kernelBoundVars x i) (ctx.map (·.data)).toArray
  denote : ∀ hk : kernel.WellFormed (kernelBoundVars x i) (ctx.map (·.data)).toArray,
    kernel.eval (kernelBoundVars x i) (ctx.map (·.data)).toArray hk = e

structure HasContextIndex (ctx : List FloatArray) (xs : FloatArray) (i : Nat) : Prop where
  in_context : ctx[i]? = some xs

namespace HasKernelExpr

variable {x : Float} {i : Nat} {ctx : List FloatArray}

theorem expr_congr {ctx : List FloatArray} {t}
    {e : KernelType Float t} {kernel kernel' : KernelExpr Float t}
    (h : HasKernelExpr x i ctx e kernel) (h' : kernel = kernel') :
    HasKernelExpr x i ctx e kernel' := by
  subst h'
  exact h

theorem expr_ctx_congr {ctx ctx' : List FloatArray} {t}
    {e : KernelType Float t} {kernel kernel' : KernelExpr Float t}
    (h : HasKernelExpr x i ctx e kernel) (hctx : ctx = ctx') (h' : kernel = kernel') :
    HasKernelExpr x i ctx' e kernel' := by
  subst hctx
  subst h'
  exact h

open Lean Meta in
@[compile_kernel_expr high]
ruleproc collect_context , (x : Float) (i : Nat) (ctx : List FloatArray) {t}
    (e : KernelType Float t) (kernel : KernelExpr Float t) :
    HasKernelExpr x i ctx e kernel :=
  fun _ _ => do
    let ctx ← instantiateMVars ctx
    let e ← instantiateMVars e

    if ctx.isMVar && ¬e.isMVar then
      let fvars := (← (e.collectFVars.run {})).2.fvarIds
      let arrayTy := mkConst ``FloatArray

      let mut arrayFVars := #[]
      for id in fvars do
        let ty ← id.getType
        if ← isDefEq ty arrayTy then
          arrayFVars := arrayFVars.push id

      let mut xs ← mkAppOptM ``List.nil #[arrayTy]
      for id in arrayFVars.reverse do
        xs ← mkAppM ``List.cons #[.fvar id, xs]

      ctx.mvarId!.assign xs

    return none

open Lean Meta in
@[compile_kernel_expr]
ruleproc has_context_index , (ctx : List FloatArray) (xs : FloatArray) (i : Nat) : HasContextIndex ctx xs i :=
  fun _ goal => do
    let ctx ← instantiateMVars ctx
    let xs ← instantiateMVars xs
    let i ← instantiateMVars i

    if ¬ctx.isMVar && xs.isFVar then
      let rec getContextFVars (ctx : Expr) (acc : Array FVarId) : Option (Array FVarId) := do
        match ctx with
        | mkApp3 (.const ``List.cons _) _ (.fvar id) ctx' =>
            getContextFVars ctx' (acc.push id)
        | Expr.app (Expr.const ``List.nil _) _ => some acc
        | _ => none
      let some ctxFVars := getContextFVars ctx #[] | return none
      let .fvar id := xs | return none
      let some n := ctxFVars.idxOf? id | return none
      if i.isMVar then
        i.mvarId!.assign (mkNatLit n)
      let prf ← mkFreshExprMVar goal
      let fields ← prf.mvarId!.constructor
      match fields with
      | [field] =>
        try field.refl catch _ => return none
        return prf
      | _ => return none
    return none

@[compile_kernel_expr]
theorem x_rule : HasKernelExpr x i ctx x (.bvar .real 0) := by
  refine { well_formed := ?_, denote := ?_ }
  · simp [KernelExpr.WellFormed, kernelBoundVars]
  · intro hk
    rw [KernelExpr.eval.eq_1]
    rfl

@[compile_kernel_expr]
theorem i_rule : HasKernelExpr x i ctx i (.bvar .nat 1) := by
  refine { well_formed := ?_, denote := ?_ }
  · simp [KernelExpr.WellFormed, kernelBoundVars]
  · intro hk
    rw [KernelExpr.eval.eq_1]
    rfl

theorem lit_rule_proof (v : Float) : HasKernelExpr x i ctx v (.lit v) := by
  refine { well_formed := ?_, denote := ?_ }
  · simp [KernelExpr.WellFormed]
  · intro hk
    apply KernelExpr.eval.eq_4

theorem nat_lit_rule_proof (v : Nat) : HasKernelExpr x i ctx v (.natLit v) := by
  refine { well_formed := ?_, denote := ?_ }
  · simp [KernelExpr.WellFormed]
  · intro hk
    apply KernelExpr.eval.eq_5

theorem int_lit_rule_proof (v : Int) : HasKernelExpr x i ctx v (.intLit v) := by
  refine { well_formed := ?_, denote := ?_ }
  · simp [KernelExpr.WellFormed]
  · intro hk
    apply KernelExpr.eval.eq_6

open Lean Meta in
@[compile_kernel_expr low]
ruleproc lit_rule , (x : Float) (i : Nat) (ctx : List FloatArray)
    (v : Float) (kernel : KernelExpr Float .real) : HasKernelExpr x i ctx v kernel :=
  fun _ _ => do
    let v ← instantiateMVars v
    let kernel ← instantiateMVars kernel
    if !kernel.isMVar then
      return none
    try
      discard <| Meta.evalExpr Float (mkConst ``Float) v
    catch _ =>
      return none
    kernel.mvarId!.assign (← mkAppOptM ``KernelExpr.lit #[some (mkConst ``Float), some v])
    return some (← mkAppOptM ``HasKernelExpr.lit_rule_proof #[some x, some i, some ctx, some v])

open Lean Meta in
@[compile_kernel_expr low]
ruleproc nat_lit_rule , (x : Float) (i : Nat) (ctx : List FloatArray)
    (v : Nat) (kernel : KernelExpr Float .nat) : HasKernelExpr x i ctx v kernel :=
  fun _ _ => do
    let v ← instantiateMVars v
    let kernel ← instantiateMVars kernel
    if !kernel.isMVar then
      return none
    try
      discard <| Meta.evalExpr Nat (mkConst ``Nat) v
    catch _ =>
      return none
    kernel.mvarId!.assign (← mkAppOptM ``KernelExpr.natLit #[some (mkConst ``Float), some v])
    return some (← mkAppOptM ``HasKernelExpr.nat_lit_rule_proof #[some x, some i, some ctx, some v])

open Lean Meta in
@[compile_kernel_expr low]
ruleproc int_lit_rule , (x : Float) (i : Nat) (ctx : List FloatArray)
    (v : Int) (kernel : KernelExpr Float .int) : HasKernelExpr x i ctx v kernel :=
  fun _ _ => do
    let v ← instantiateMVars v
    let kernel ← instantiateMVars kernel
    if !kernel.isMVar then
      return none
    try
      discard <| Meta.evalExpr Int (mkConst ``Int) v
    catch _ =>
      return none
    kernel.mvarId!.assign (← mkAppOptM ``KernelExpr.intLit #[some (mkConst ``Float), some v])
    return some (← mkAppOptM ``HasKernelExpr.int_lit_rule_proof #[some x, some i, some ctx, some v])

@[compile_kernel_expr]
theorem add_real {a b : Float} {ka kb : KernelExpr Float .real}
    (ha : HasKernelExpr x i ctx a ka) (hb : HasKernelExpr x i ctx b kb) :
    HasKernelExpr x i ctx (a + b) (.add ka kb) := by
  refine { well_formed := ?_, denote := ?_ }
  · exact ⟨ha.well_formed, hb.well_formed⟩
  · intro hk
    rw [KernelExpr.eval.eq_16, ha.denote, hb.denote]

@[compile_kernel_expr]
theorem sub_real {a b : Float} {ka kb : KernelExpr Float .real}
    (ha : HasKernelExpr x i ctx a ka) (hb : HasKernelExpr x i ctx b kb) :
    HasKernelExpr x i ctx (a - b) (.sub ka kb) := by
  refine { well_formed := ?_, denote := ?_ }
  · exact ⟨ha.well_formed, hb.well_formed⟩
  · intro hk
    rw [KernelExpr.eval.eq_17, ha.denote, hb.denote]

@[compile_kernel_expr]
theorem mul_real {a b : Float} {ka kb : KernelExpr Float .real}
    (ha : HasKernelExpr x i ctx a ka) (hb : HasKernelExpr x i ctx b kb) :
    HasKernelExpr x i ctx (a * b) (.mul ka kb) := by
  refine { well_formed := ?_, denote := ?_ }
  · exact ⟨ha.well_formed, hb.well_formed⟩
  · intro hk
    rw [KernelExpr.eval.eq_20, ha.denote, hb.denote]

@[compile_kernel_expr]
theorem div_real {a b : Float} {ka kb : KernelExpr Float .real}
    (ha : HasKernelExpr x i ctx a ka) (hb : HasKernelExpr x i ctx b kb) :
    HasKernelExpr x i ctx (a / b) (.div ka kb) := by
  refine { well_formed := ?_, denote := ?_ }
  · exact ⟨ha.well_formed, hb.well_formed⟩
  · intro hk
    rw [KernelExpr.eval.eq_23, ha.denote, hb.denote]

@[compile_kernel_expr]
theorem neg_real {a : Float} {ka : KernelExpr Float .real}
    (ha : HasKernelExpr x i ctx a ka) :
    HasKernelExpr x i ctx (-a) (.neg ka) := by
  refine { well_formed := ?_, denote := ?_ }
  · simpa [KernelExpr.WellFormed] using ha.well_formed
  · intro hk
    rw [KernelExpr.eval.eq_26, ha.denote]

@[compile_kernel_expr]
theorem add_nat {a b : Nat} {ka kb : KernelExpr Float .nat}
    (ha : HasKernelExpr x i ctx a ka) (hb : HasKernelExpr x i ctx b kb) :
    HasKernelExpr x i ctx (a + b) (.add ka kb) := by
  refine { well_formed := ?_, denote := ?_ }
  · exact ⟨ha.well_formed, hb.well_formed⟩
  · intro hk
    rw [KernelExpr.eval.eq_16, ha.denote, hb.denote]

@[compile_kernel_expr]
theorem mul_nat {a b : Nat} {ka kb : KernelExpr Float .nat}
    (ha : HasKernelExpr x i ctx a ka) (hb : HasKernelExpr x i ctx b kb) :
    HasKernelExpr x i ctx (a * b) (.mul ka kb) := by
  refine { well_formed := ?_, denote := ?_ }
  · exact ⟨ha.well_formed, hb.well_formed⟩
  · intro hk
    rw [KernelExpr.eval.eq_21, ha.denote, hb.denote]

@[compile_kernel_expr]
theorem cast_real_of_nat {a : Nat} {ka : KernelExpr Float .nat}
    (ha : HasKernelExpr x i ctx a ka) :
    HasKernelExpr x i ctx (a • (1 : Float)) (KernelExpr.cast .real ka) := by
  refine { well_formed := ?_, denote := ?_ }
  · simpa [KernelExpr.WellFormed] using ha.well_formed
  · intro hk
    rw [KernelExpr.eval.eq_8, ha.denote]

@[compile_kernel_expr]
theorem ctx_get_elem (xs : FloatArray) (idx : Nat)
    {eidx} (hidx : HasKernelExpr x i ctx idx eidx)
    {ixs} (hxs : HasContextIndex ctx xs ixs) :
    HasKernelExpr x i ctx (xs.data[idx]?.getD 0) (.ctx ixs eidx) := by
  refine { well_formed := ?_, denote := ?_ }
  · constructor
    · have : ixs < ctx.length := (List.getElem?_eq_some_iff.mp hxs.in_context).1
      simpa using this
    · exact hidx.well_formed
  · intro hk
    rw [KernelExpr.eval.eq_2, hidx.denote]
    obtain ⟨hixs, hctx⟩ := List.getElem?_eq_some_iff.mp hxs.in_context
    have harray : (ctx.map (·.data)).toArray[ixs] = xs.data := by
      simpa using congrArg FloatArray.data hctx
    rw [harray]
    simp [Array.getD, Array.getD_getElem?]

@[compile_kernel_expr]
theorem ctx_size (xs : FloatArray)
    {ixs} (hxs : HasContextIndex ctx xs ixs) :
    HasKernelExpr x i ctx xs.size (.ctxSize ixs) := by
  refine { well_formed := ?_, denote := ?_ }
  · rw [KernelExpr.WellFormed.eq_3]
    have : ixs < ctx.length := (List.getElem?_eq_some_iff.mp hxs.in_context).1
    simpa using this
  · intro hk
    rw [KernelExpr.eval.eq_3]
    obtain ⟨hixs, hctx⟩ := List.getElem?_eq_some_iff.mp hxs.in_context
    have harray : (ctx.map (·.data)).toArray[ixs] = xs.data := by
      simpa using congrArg FloatArray.data hctx
    rw [harray]
    cases xs with
    | mk data => exact (_root_.FloatArray.size.eq_1 data).symm

section Examples

private def one : Float := 1
private def two : Float := 2

variable (x : Float) (i : Nat) (xs ys : FloatArray)

example : HasKernelExpr x i [] (x + one)
    (KernelExpr.bvar .real 0 + KernelExpr.lit one) := by
  apply HasKernelExpr.expr_congr
  apply_rulesets [compile_kernel_expr]
  rfl

example : HasKernelExpr x i [] (i • (1 : Float))
    (KernelExpr.cast .real (KernelExpr.bvar .nat 1)) := by
  apply HasKernelExpr.expr_congr
  apply_rulesets [compile_kernel_expr]
  rfl

example : HasContextIndex [xs, ys] ys 1 := by
  apply_rulesets [compile_kernel_expr]

example : HasKernelExpr x i [xs] (xs.data[i]?.getD 0)
    (.ctx 0 (KernelExpr.bvar .nat 1)) := by
  apply HasKernelExpr.expr_ctx_congr
  apply_rulesets [compile_kernel_expr]
  rfl
  rfl

example : HasKernelExpr x i [ys] ys.size (.ctxSize 0) := by
  apply HasKernelExpr.expr_ctx_congr
  apply_rulesets [compile_kernel_expr]
  rfl
  rfl

end Examples

end HasKernelExpr

end NumLean
