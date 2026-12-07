/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Machine.InBounds

/-!
# The in-bounds facts of one launch, decided by running it

`Prog.GuardedLoadsInBounds` and `Prog.StoresInBounds` (`Machine/InBounds.lean`) say of one run of a group that
every load it performs and every store it issues is inside its buffer. `Kernel.boundsWhen` proves them for every
launch from conditions on the numbers of the launch; when it cannot (a kernel driven by tables), the caller of
`Host.Compiled.runAtIn` gives them. Here they are **decidable**: the instances run the semantics of the launch and
look at every index, so `decide` of them is one interpretation of the launch. For tests, and for a caller that
checks one launch before it runs the compiled code many times on the same tables; not for a launch on the hot
path (the check costs a run of the interpreter).

Instances, given decidable predicates on the loads: `Expr.instDecidableGLoads`, `Stmt.instDecidableGLoads`,
`Prog.instDecidableGLoadsInBounds`, `Prog.instDecidableStoresInBounds`; `Ctx.instDecidableInBuf`.

There are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

namespace InBoundsDecidable

/-- An implication of decidable propositions. -/
@[inline] def decImp {p q : Prop} (dp : Decidable p) (dq : Decidable q) : Decidable (p → q) :=
  match dp with
  | isTrue hp => match dq with
    | isTrue hq => isTrue fun _ => hq
    | isFalse hq => isFalse fun h => hq (h hp)
  | isFalse hp => isTrue fun h => absurd h hp

/-- A conjunction of decidable propositions. -/
@[inline] def decAnd {p q : Prop} (dp : Decidable p) (dq : Decidable q) : Decidable (p ∧ q) :=
  @instDecidableAnd p q dp dq

/-- The branch of a `bif` that its condition takes. -/
@[inline] def decCond {p q : Prop} (c : Bool) (dp : Decidable p) (dq : Decidable q) : Decidable (bif c then p else q) :=
  match c with
  | true => dp
  | false => dq

/-- A statement about every number below `n`. -/
@[inline] def decBallLT (n : Nat) {p : Nat → Prop} (d : ∀ j, j < n → Decidable (p j)) :
    Decidable (∀ j, j < n → p j) :=
  @Nat.decidableBallLT n (fun j _ => p j) fun j h => d j h

/-- A statement about every element of `Fin n`. -/
@[inline] def decAllFin (n : Nat) {p : Fin n → Prop} (d : ∀ j, Decidable (p j)) : Decidable (∀ j, p j) :=
  decidable_of_iff (∀ j, (h : j < n) → p ⟨j, h⟩)
    ⟨fun h j => h j.val j.isLt, fun h j hj => h ⟨j, hj⟩⟩

end InBoundsDecidable

open InBoundsDecidable

/-- The index is inside the buffer: decidable. -/
instance Ctx.instDecidableInBuf (c : Ctx R S) {σ : Ty} (b : Var S.bufs σ) (i : Int) : Decidable (c.InBuf b i) :=
  inferInstanceAs (Decidable (0 ≤ i ∧ i < ((c.bufs.get b).size : Int)))

/-- **Every load of the evaluation of an expression satisfies a decidable predicate**: decidable, by evaluating
the expression. -/
def Expr.decGLoads (lz : Bool) (P : {σ : Ty} → Var S.bufs σ → Int → Prop)
    (dP : ∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), Decidable (P b i)) (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) :
    {τ : Ty} → (e : Expr S Γ τ) → Decidable (e.GLoads lz P c ρ)
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ | _, .litInt _
  | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => isTrue trivial
  | _, .load b i => decAnd (i.decGLoads lz P dP c ρ) (dP b _)
  | _, .loadv b n i => decAnd (i.decGLoads lz P dP c ρ) (decAllFin n fun _ => dP b _)
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.decGLoads lz P dP c ρ
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b
  | _, .vbin _ a b | _, .dot a b => decAnd (a.decGLoads lz P dP c ρ) (b.decGLoads lz P dP c ρ)
  | _, .and a b =>
    decAnd (a.decGLoads lz P dP c ρ) (decImp (decImp (instDecidableEqBool lz true) (instDecidableEqBool _ true))
      (b.decGLoads lz P dP c ρ))
  | _, .or a b =>
    decAnd (a.decGLoads lz P dP c ρ) (decImp (decImp (instDecidableEqBool lz true) (instDecidableEqBool _ false))
      (b.decGLoads lz P dP c ρ))
  | _, .comp a k => decAnd (a.decGLoads lz P dP c ρ) (k.decGLoads lz P dP c ρ)
  | _, .select k a b =>
    decAnd (k.decGLoads lz P dP c ρ)
      (decAnd (decImp (decImp (instDecidableEqBool lz true) (instDecidableEqBool _ true)) (a.decGLoads lz P dP c ρ))
        (decImp (decImp (instDecidableEqBool lz true) (instDecidableEqBool _ false)) (b.decGLoads lz P dP c ρ)))
  | _, .vofFn f => decAllFin _ fun j => (f j).decGLoads lz P dP c ρ
  | _, .call _ xs => decAllFin _ fun j => (xs j).decGLoads lz P dP c ρ

instance Expr.instDecidableGLoads (lz : Bool) (P : {σ : Ty} → Var S.bufs σ → Int → Prop)
    [dP : ∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), Decidable (P b i)] (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ)
    {τ : Ty} (e : Expr S Γ τ) : Decidable (e.GLoads lz P c ρ) :=
  e.decGLoads lz P dP c ρ

/-- **Every load of the run of a statement satisfies a decidable predicate**: decidable, by running the
statement. -/
def Stmt.decGLoads (lz : Bool) (P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop)
    (dP : ∀ ws {σ : Ty} (b : Var S.bufs σ) (i : Int), Decidable (P ws b i)) (c : Ctx R S) :
    {Γ : List Ty} → (s : Stmt S Γ) → (ρ : Env R Γ) → (ws : List (Write R S.outs)) →
    Decidable (s.GLoads lz P c ρ ws)
  | _, .skip, _, _ => isTrue trivial
  | _, .seq a b, ρ, ws => decAnd (a.decGLoads lz P dP c ρ ws) (b.decGLoads lz P dP c _ _)
  | _, .assign _ e, ρ, ws => e.decGLoads lz (P ws) (dP ws) c ρ
  | _, .setComp _ k e, ρ, ws => decAnd (k.decGLoads lz (P ws) (dP ws) c ρ) (e.decGLoads lz (P ws) (dP ws) c ρ)
  | _, .letMut e rest, ρ, ws => decAnd (e.decGLoads lz (P ws) (dP ws) c ρ) (rest.decGLoads lz P dP c _ ws)
  | _, .ite k t e, ρ, ws =>
    decAnd (k.decGLoads lz (P ws) (dP ws) c ρ)
      (decCond _ (t.decGLoads lz P dP c ρ ws) (e.decGLoads lz P dP c ρ ws))
  | _, .forRange lo hi body, ρ, ws =>
    decAnd (lo.decGLoads lz (P ws) (dP ws) c ρ) (decAnd (hi.decGLoads lz (P ws) (dP ws) c ρ)
      (decBallLT _ fun _ _ => body.decGLoads lz P dP c _ _))
  | _, .store _ i e, ρ, ws => decAnd (i.decGLoads lz (P ws) (dP ws) c ρ) (e.decGLoads lz (P ws) (dP ws) c ρ)

instance Stmt.instDecidableGLoads (lz : Bool)
    (P : List (Write R S.outs) → {σ : Ty} → Var S.bufs σ → Int → Prop) [dP : ∀ ws {σ : Ty} (b : Var S.bufs σ) (i : Int), Decidable (P ws b i)] (c : Ctx R S) {Γ : List Ty}
    (s : Stmt S Γ) (ρ : Env R Γ) (ws : List (Write R S.outs)) : Decidable (s.GLoads lz P c ρ ws) :=
  s.decGLoads lz P dP c ρ ws

variable {shared : List Ty}

/-- **Every load of the run of a program is inside its buffer**: decidable, by running the program. -/
def Prog.decGLoadsInBounds (lz : Bool) (groupSize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) : {d : Nat} → {Γ : List Ty} → (w : Prog S shared d Γ) →
    (δ : Env R (counters d)) → (st : GroupState R shared S.outs groupSize Γ) →
    Decidable (w.GLoadsInBounds lz groupSize gdims params bufs g δ st)
  | _, _, .skip, _, _ => isTrue trivial
  | _, _, .seq a b, δ, st =>
    decAnd (a.decGLoadsInBounds lz groupSize gdims params bufs g δ st)
      (b.decGLoadsInBounds lz groupSize gdims params bufs g δ _)
  | _, _, .step _, _, _ => decAllFin groupSize fun _ => inferInstance
  | _, _, .letMut _ rest, δ, _ =>
    decAnd (decAllFin groupSize fun _ => inferInstance) (rest.decGLoadsInBounds lz groupSize gdims params bufs g δ _)
  | _, _, .forRange _ _ body, _, _ =>
    decAnd inferInstance
      (decAnd inferInstance (decBallLT _ fun _ _ => body.decGLoadsInBounds lz groupSize gdims params bufs g _ _))

instance Prog.instDecidableGLoadsInBounds (lz : Bool) (groupSize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) (δ : Env R (counters d))
    (st : GroupState R shared S.outs groupSize Γ) : Decidable (w.GLoadsInBounds lz groupSize gdims params bufs g δ st) :=
  w.decGLoadsInBounds lz groupSize gdims params bufs g δ st

/-- **Every store of the run of a program is inside its buffer**: decidable, by running the program. -/
def Prog.decStoresInBounds (sharedSizes osizes : List Nat) (groupSize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g : Nat) : {d : Nat} → {Γ : List Ty} → (w : Prog S shared d Γ) →
    (δ : Env R (counters d)) → (st : GroupState R shared S.outs groupSize Γ) →
    Decidable (w.StoresInBounds sharedSizes osizes groupSize gdims params bufs g δ st)
  | _, _, .skip, _, _ => isTrue trivial
  | _, _, .seq a b, δ, st =>
    decAnd (a.decStoresInBounds sharedSizes osizes groupSize gdims params bufs g δ st)
      (b.decStoresInBounds sharedSizes osizes groupSize gdims params bufs g δ _)
  | _, _, .step _, _, _ => decAllFin groupSize fun _ => inferInstance
  | _, _, .letMut _ rest, δ, _ => rest.decStoresInBounds sharedSizes osizes groupSize gdims params bufs g δ _
  | _, _, .forRange _ _ body, _, _ =>
    decBallLT _ fun _ _ => body.decStoresInBounds sharedSizes osizes groupSize gdims params bufs g _ _

instance Prog.instDecidableStoresInBounds (sharedSizes osizes : List Nat) (groupSize : Nat) (gdims : List Nat)
    (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ)
    (δ : Env R (counters d)) (st : GroupState R shared S.outs groupSize Γ) :
    Decidable (w.StoresInBounds sharedSizes osizes groupSize gdims params bufs g δ st) :=
  w.decStoresInBounds sharedSizes osizes groupSize gdims params bufs g δ st

end NumLean.KernelLang
