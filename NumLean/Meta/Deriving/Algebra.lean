/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Lean.Elab.Deriving.Util
public import Mathlib.Tactic.ProxyType
public import Mathlib.Algebra.Group.TransferInstance
public meta import Mathlib.Tactic.ProxyType
public meta import NumLean.Meta.ExposedProxyType
public import NumLean.Algebra.Equiv
public import NumLean.Meta.Deriving.Algebra.SigmaOps
public import NumLean.Meta.RewriteBy

/-!
# Deriving the algebra operation classes

The `deriving` handlers that give a structure the operation classes of `Algebra/` (`AddGroupOps`,
`GroupOps`, …) field by field, through Mathlib's `ProxyType`. They support non-recursive structures
without proof fields; the operations on sigma types are in `Deriving/Algebra/SigmaOps.lean`.
-/

@[expose] public section

namespace NumLean

open Lean Elab Command Term Meta
open Lean.Elab.Deriving

namespace Algebra.Deriving

meta def checkSupported (indVal : InductiveVal) : CommandElabM Unit := do
  if indVal.isRec then
    throwError "deriving algebra ops only supports non-recursive structures"
  if indVal.numIndices != 0 then
    throwError "deriving algebra ops only supports types without indices"
  if indVal.numCtors != 1 then
    throwError "deriving algebra ops only supports structures/single-constructor inductives"

meta def hasPropField (indVal : InductiveVal) : TermElabM Bool := do
  forallBoundedTelescope indVal.type indVal.numParams fun params _ => do
    let ctorInfo ← getConstInfoCtor indVal.ctors[0]!
    let ctorType ← inferType <|
      mkAppN (mkConst ctorInfo.name (indVal.levelParams.map Level.param)) params
    forallBoundedTelescope ctorType ctorInfo.numFields fun xs _ => do
      xs.anyM fun x => do
        isProp (← inferType x)

meta def checkNoPropFields (indVal : InductiveVal) : CommandElabM Unit := do
  if ← liftTermElabM <| hasPropField indVal then
    throwError "deriving algebra ops does not support structures with proof fields"

/-- The instance `className T` obtained from the proxy type of `T`. `ofEquivName` is Mathlib's
transfer `Equiv.add`, … (`mathlib := true`, applied to `T ≃ proxy`) or NumLean's `ofEquiv` for the
`…Ops` classes (applied to `proxy ≃ T`). -/
meta def mkInstanceCmd
    (className ofEquivName : Name) (indVal : InductiveVal) (mathlib : Bool := false) :
    TermElabM Command := do
  let argNames ← mkInductArgNames indVal
  let binders ← mkImplicitBinders argNames
  let instBinders : Array (TSyntax ``Parser.Term.instBinder) :=
    (← mkInstImplicitBinders className indVal argNames).map fun stx => ⟨stx⟩
  let indType ← mkInductiveApp indVal argNames
  let proxyEquivName := indVal.name.mkStr "proxyTypeEquiv"
  let equiv ←
    if mathlib then `(term| (proxy_equiv% $indType).symm) else `(term| proxy_equiv% $indType)
  `(command|
    instance $binders:implicitBinder* $instBinders:instBinder* : $(mkCIdent className) $indType :=
      ($(mkCIdent ofEquivName) $equiv) rewrite_by
        dsimp only [$(mkCIdent ofEquivName):ident, $(mkCIdent proxyEquivName):ident,
          Equiv.coe_fn_symm_mk, Equiv.coe_fn_mk, Equiv.symm_symm, Equiv.invFun_as_coe,
          Equiv.toFun_as_coe]
        simp only [Sigma.mk_zero_mk, Sigma.mk_one_mk, Sigma.mk_add_mk, Sigma.mk_sub_mk,
          Sigma.neg_mk, Sigma.mk_mul_mk, Sigma.mk_div_mk, Sigma.inv_mk,
          Sigma.nat_smul_mk, Sigma.int_smul_mk, Sigma.mk_npow, Sigma.mk_zpow])

meta def mkAddGroupOpsCmds (indVal : InductiveVal) : TermElabM (Array Command) := do
  return #[]
    |>.push (← mkInstanceCmd ``Add ``Equiv.add indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``Sub ``Equiv.sub indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``Neg ``Equiv.Neg indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``Zero ``Equiv.zero indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``AddGroupOps ``AddGroupOps.ofEquiv indVal)

meta def mkGroupOpsCmds (indVal : InductiveVal) : TermElabM (Array Command) := do
  return #[]
    |>.push (← mkInstanceCmd ``Mul ``Equiv.mul indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``Div ``Equiv.div indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``Inv ``Equiv.Inv indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``One ``Equiv.one indVal (mathlib := true))
    |>.push (← mkInstanceCmd ``GroupOps ``GroupOps.ofEquiv indVal)

meta def mkOpsInstances
    (typeName : Name) (mkCmds : InductiveVal → TermElabM (Array Command)) : CommandElabM Unit := do
  let indVal ← getConstInfoInduct typeName
  checkSupported indVal
  checkNoPropFields indVal
  liftTermElabM <|
    NumLean.Meta.ExposedProxyType.ensureProxyEquivExposed
      (Mathlib.ProxyType.ProxyEquivConfig.default indVal) indVal
  let cmds ← liftTermElabM <| mkCmds indVal
  trace[Elab.Deriving.Algebra] "instance commands:\n{cmds}"
  elabCommand <| mkNullNode cmds

meta def addGroupOpsDerivingHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then
    return false
  mkOpsInstances declNames[0]! mkAddGroupOpsCmds
  return true

meta def groupOpsDerivingHandler (declNames : Array Name) : CommandElabM Bool := do
  if declNames.size != 1 then
    return false
  mkOpsInstances declNames[0]! mkGroupOpsCmds
  return true

meta initialize
  registerDerivingHandler ``AddGroupOps addGroupOpsDerivingHandler
  registerDerivingHandler ``GroupOps groupOpsDerivingHandler
  registerTraceClass `Elab.Deriving.Algebra

end Algebra.Deriving
end NumLean
