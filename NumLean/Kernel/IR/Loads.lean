/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval
public import NumLean.Kernel.IR.KFun

/-!
# The loads of an expression and of a statement

`Expr.Loads P c ρ e` says that **every load that the evaluation of `e` performs satisfies `P`**: `P b i` is a
condition on the buffer and the index of a load. A vector load is the loads of its elements; both sides of a
selection are evaluated, so both count. `Stmt.Loads P c s ρ ws` is the same for the run of a statement; there the
condition may depend on **the stores the statement has issued before the load** (`ws` are the stores issued
before the statement): of an `if` the branch taken counts, of a loop every iteration from the state it starts in.

Two conditions are instances:

* *the load is inside its buffer* (`Expr.InBounds`, `Stmt.InBounds`): what lets a backend read without a test;
* *the load is not from a location that the launch stores to* (`Run/InPlace.lean`): what lets a launch store
  into a buffer that it reads.

`IR/LoadsLemmas.lean` has the theorem that makes the second one meaningful: an expression or a statement
computes the same from two contexts whose buffers agree at every index that satisfies `P`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **Every load evaluated by `e.eval c ρ` satisfies `P`** (a vector load: each of its elements). -/
def Expr.Loads (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) :
    {τ : Ty} → Expr S Γ τ → Prop
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ | _, .litInt _
  | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => True
  | _, .load b i => i.Loads P c ρ ∧ P b (i.eval c ρ)
  | _, .loadv b n i => i.Loads P c ρ ∧ ∀ k : Fin n, P b ((n : Int) * i.eval c ρ + (k.val : Int))
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.Loads P c ρ
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.Loads P c ρ ∧ b.Loads P c ρ
  | _, .comp a k => a.Loads P c ρ ∧ k.Loads P c ρ
  | _, .select k a b => k.Loads P c ρ ∧ a.Loads P c ρ ∧ b.Loads P c ρ
  | _, .vofFn f => ∀ j, (f j).Loads P c ρ
  | _, .call _ xs => ∀ j, (xs j).Loads P c ρ

/-- Every load evaluated by the arguments of a call satisfies `P` (`Prim.Lemmas.loads_call`). -/
def EArgs.Loads (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) :
    {ts : List Ty} → EArgs S Γ ts → Prop
  | [], _ => True
  | _ :: _, xs => xs.1.Loads P c ρ ∧ EArgs.Loads P c ρ xs.2

/-- **Every load evaluated by the run of the statement from `ρ` satisfies `P`**, where the condition of a load
may depend on the stores issued before it: `ws` are the stores issued before the statement. -/
def Stmt.Loads (P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) :
    {Γ : List Ty} → Stmt S Γ → Env R Γ → List (Write R S.outs) → Prop
  | _, .skip, _, _ => True
  | _, .seq a b, ρ, ws => a.Loads P c ρ ws ∧ b.Loads P c (a.eval c ρ) (ws ++ a.writes c ρ)
  | _, .assign _ e, ρ, ws => e.Loads (P ws) c ρ
  | _, .setComp _ k e, ρ, ws => k.Loads (P ws) c ρ ∧ e.Loads (P ws) c ρ
  | _, .letMut e rest, ρ, ws => e.Loads (P ws) c ρ ∧ rest.Loads P c (e.eval c ρ, ρ) ws
  | _, .ite k t e, ρ, ws => k.Loads (P ws) c ρ ∧ (bif k.eval c ρ then t.Loads P c ρ ws else e.Loads P c ρ ws)
  | _, .forRange lo hi body, ρ, ws =>
    lo.Loads (P ws) c ρ ∧ hi.Loads (P ws) c ρ ∧
      ∀ j : Nat, j < (hi.eval c ρ - lo.eval c ρ).toNat →
        -- the locals and the stores after the first `j` iterations
        let st := forLoop (lo.eval c ρ) j
          (fun i (st : Env R _ × List (Write R S.outs)) =>
            ((body.eval c (i, st.1)).2, st.2 ++ body.writes c (i, st.1))) (ρ, [])
        body.Loads P c (lo.eval c ρ + j, st.1) (ws ++ st.2)
  | _, .store _ i e, ρ, ws => i.Loads (P ws) c ρ ∧ e.Loads (P ws) c ρ

/-- Every load evaluated by the run of the body from `ρ` satisfies `P`. -/
def Body.Loads (P : {σ : Ty} → Var S.bufs σ → Int → Prop) (c : Ctx R S) :
    {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Env R Γ → Prop
  | _, _, .ret e, ρ => e.Loads P c ρ
  | _, _, .letMut e rest, ρ => e.Loads P c ρ ∧ rest.Loads P c (e.eval c ρ, ρ)
  | _, _, .seq s rest, ρ => s.Loads (fun _ => P) c ρ [] ∧ rest.Loads P c (s.eval c ρ)

/-- The load of the element `i` of the buffer `b` is inside the buffer. -/
def Ctx.InBuf (c : Ctx R S) {σ : Ty} (b : Var S.bufs σ) (i : Int) : Prop :=
  0 ≤ i ∧ i < ((c.bufs.get b).size : Int)

/-- Every load evaluated by `e.eval c ρ` has its index inside its buffer. -/
def Expr.InBounds (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) {τ : Ty} (e : Expr S Γ τ) : Prop :=
  e.Loads (fun {_} b i => c.InBuf b i) c ρ

/-- Every load evaluated by the run of the statement from `ρ` is inside its buffer. -/
def Stmt.InBounds (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) (ρ : Env R Γ) : Prop :=
  s.Loads (fun _ {_} b i => c.InBuf b i) c ρ []

/-- Every load evaluated by the run of the body from `ρ` is inside its buffer. -/
def Body.InBounds (c : Ctx R S) {Γ : List Ty} {τ : Ty} (b : Body S Γ τ) (ρ : Env R Γ) : Prop :=
  b.Loads (fun {_} b i => c.InBuf b i) c ρ

end NumLean.KernelLang
