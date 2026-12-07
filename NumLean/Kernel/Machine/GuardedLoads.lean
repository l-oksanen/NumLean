/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Loads

/-!
# The loads that are performed, with lazy guards or without

"Every load that is performed satisfies `P`", as a proposition about the run of an expression and of a statement:
`Expr.GLoads lz P` and `Stmt.GLoads lz P`, where

* with `lz = false` every load of the expression is performed: this is `Expr.Loads`, `Stmt.Loads`
  (`Expr.Lemmas.gLoads_false`, `Stmt.Lemmas.gLoads_false`, `Machine/GuardedLoadsLemmas.lean`);
* with `lz = true` the loads of the side of `select(c, a, b)` that is not selected, of `b` in `a && b` when `a` is
  false and of `b` in `a || b` when `a` is true are not performed: what code does that evaluates these lazily.

`Expr.GuardedInBounds`, `Stmt.GuardedInBounds`: every load performed under lazy guards is inside its buffer. The
program-level specification of the conditions of a launch (`Prog.GLoadsInBounds`) is in `Machine/InBounds.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **Every load performed by the evaluation of `e` satisfies `P`**, with lazy guards (`lz = true`: of a
selection only the selected side is evaluated, and the second operand of `&&` and `||` only when the first does
not decide) or without (`lz = false`: every load, `Expr.Loads`). -/
def Expr.GLoads (lz : Bool) (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) :
    {τ : Ty} → Expr S Γ τ → Prop
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ | _, .litInt _
  | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => True
  | _, .load b i => i.GLoads lz P c ρ ∧ P b (i.eval c ρ)
  | _, .loadv b n i => i.GLoads lz P c ρ ∧ ∀ k : Fin n, P b ((n : Int) * i.eval c ρ + (k.val : Int))
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.GLoads lz P c ρ
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b
  | _, .vbin _ a b | _, .dot a b => a.GLoads lz P c ρ ∧ b.GLoads lz P c ρ
  | _, .and a b => a.GLoads lz P c ρ ∧ ((lz = true → a.eval c ρ = true) → b.GLoads lz P c ρ)
  | _, .or a b => a.GLoads lz P c ρ ∧ ((lz = true → a.eval c ρ = false) → b.GLoads lz P c ρ)
  | _, .comp a k => a.GLoads lz P c ρ ∧ k.GLoads lz P c ρ
  | _, .select k a b =>
    k.GLoads lz P c ρ ∧ ((lz = true → k.eval c ρ = true) → a.GLoads lz P c ρ) ∧
      ((lz = true → k.eval c ρ = false) → b.GLoads lz P c ρ)
  | _, .vofFn f => ∀ j, (f j).GLoads lz P c ρ
  | _, .call _ xs => ∀ j, (xs j).GLoads lz P c ρ

/-- **Every load performed by the run of the statement from `ρ` satisfies `P`**, with lazy guards in its
expressions or without (`Expr.GLoads`); `ws` are the stores issued before the statement, as in `Stmt.Loads`. -/
def Stmt.GLoads (lz : Bool) (P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) :
    {Γ : List Ty} → Stmt S Γ → Env R Γ → List (Write R S.outs) → Prop
  | _, .skip, _, _ => True
  | _, .seq a b, ρ, ws => a.GLoads lz P c ρ ws ∧ b.GLoads lz P c (a.eval c ρ) (ws ++ a.writes c ρ)
  | _, .assign _ e, ρ, ws => e.GLoads lz (P ws) c ρ
  | _, .setComp _ k e, ρ, ws => k.GLoads lz (P ws) c ρ ∧ e.GLoads lz (P ws) c ρ
  | _, .letMut e rest, ρ, ws => e.GLoads lz (P ws) c ρ ∧ rest.GLoads lz P c (e.eval c ρ, ρ) ws
  | _, .ite k t e, ρ, ws =>
    k.GLoads lz (P ws) c ρ ∧ (bif k.eval c ρ then t.GLoads lz P c ρ ws else e.GLoads lz P c ρ ws)
  | _, .forRange lo hi body, ρ, ws =>
    lo.GLoads lz (P ws) c ρ ∧ hi.GLoads lz (P ws) c ρ ∧
      ∀ j : Nat, j < (hi.eval c ρ - lo.eval c ρ).toNat →
        let st := forLoop (lo.eval c ρ) j
          (fun i (st : Env R _ × List (Write R S.outs)) =>
            ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])
        body.GLoads lz P c (lo.eval c ρ + j, st.1) (ws ++ st.2)
  | _, .store _ i e, ρ, ws => i.GLoads lz (P ws) c ρ ∧ e.GLoads lz (P ws) c ρ

/-- Every load performed by `e.eval c ρ` under lazy guards has its index inside its buffer. -/
def Expr.GuardedInBounds (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) : Prop :=
  e.GLoads true (fun {_} b i => c.InBuf b i) c ρ

/-- Every load performed by the run of the statement from `ρ` under lazy guards is inside its buffer. -/
def Stmt.GuardedInBounds (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ) : Prop :=
  s.GLoads true (fun _ {_} b i => c.InBuf b i) c ρ []

end NumLean.KernelLang
