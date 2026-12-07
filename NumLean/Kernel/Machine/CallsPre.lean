/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Subst

/-!
# The calls that are performed satisfy their preconditions

A primitive may have a precondition (`Prim.pre?`, `Prim.Pre`): its meaning is total, and the range rule of the
primitive and the text of its library operation are sound under the precondition. **The launch obligation of a
kernel** is that every call of the launch satisfies its precondition (`Kernel.CallsPre`); the bound of the
integers (`Kernel.bound`, `Machine/Bound.lean`) and the conditions of the bounds tests (`Kernel.boundsWhen`,
`Machine/InBounds.lean`) are sound under it.

* `Expr.CallsPre c ρ e`: every call of the evaluation of `e` satisfies its precondition. Every call of the tree
  counts, both sides of a `select`, `&&`, `||` (eager, as `Expr.Loads`): the analyses bound both sides.
* `Stmt.CallsPre`, `Body.CallsPre`: along the run, the taken branch of an `if` and every iteration of a loop (as
  `Stmt.GLoads`); a call that the caller cannot justify for every input goes under a statement `if`.
* `Prog.CallsPre`: every work item of every step of a group, the initialisers of the private variables and the
  bounds of the loops of the group (as `Prog.GLoadsInBounds`).
* `Kernel.CallsPre`: every group of the launch.

The syntactic side: `Expr.prePrims` (and of statements, bodies, programs) are the names of the primitives with a
precondition that a tree calls, and `Kernel.hasPre` says whether there is one. A kernel without such a call
satisfies its obligation for every launch (`Kernel.Lemmas.callsPre_of_hasPre`, `Machine/CallsPreLemmas.lean`).
`Kernel.preLoads` lists the calls whose argument is a load of a real input buffer, with their preconditions: when
every call is one, the obligation is a fact about the elements of the buffers
(`Kernel.Lemmas.callsPre_of_preLoads`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### The primitives with preconditions that a tree calls -/

section PrePrims

variable {S : Sig}

/-- The names of the primitives with a precondition (`Prim.hasPre`) that an expression calls. -/
def Expr.prePrims {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List String
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ => []
  | _, .load _ i => i.prePrims
  | _, .loadv _ _ i => i.prePrims
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.prePrims
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.prePrims ++ b.prePrims
  | _, .comp a k => a.prePrims ++ k.prePrims
  | _, .select c a b => c.prePrims ++ a.prePrims ++ b.prePrims
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).prePrims
  | _, .call f xs => (if f.hasPre then [f.name] else []) ++ (List.finRange _).flatMap fun j => (xs j).prePrims

/-- The names of the primitives with a precondition that a statement calls. -/
def Stmt.prePrims : {Γ : List Ty} → Stmt S Γ → List String
  | _, .skip => []
  | _, .seq a b => a.prePrims ++ b.prePrims
  | _, .assign _ e => e.prePrims
  | _, .setComp _ k e => k.prePrims ++ e.prePrims
  | _, .letMut e rest => e.prePrims ++ rest.prePrims
  | _, .ite c t e => c.prePrims ++ t.prePrims ++ e.prePrims
  | _, .forRange lo hi body => lo.prePrims ++ hi.prePrims ++ body.prePrims
  | _, .store _ i e => i.prePrims ++ e.prePrims

/-- The names of the primitives with a precondition that a body calls. -/
def Body.prePrims : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → List String
  | _, _, .ret e => e.prePrims
  | _, _, .letMut e rest => e.prePrims ++ rest.prePrims
  | _, _, .seq s rest => s.prePrims ++ rest.prePrims

/-- The names of the primitives with a precondition that a work-group program calls. -/
def Prog.prePrims {shared : List Ty} : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → List String
  | _, _, .skip => []
  | _, _, .seq a b => a.prePrims ++ b.prePrims
  | _, _, .step s => s.prePrims
  | _, _, .letMut e rest => e.prePrims ++ rest.prePrims
  | _, _, .forRange lo hi body => lo.prePrims ++ hi.prePrims ++ body.prePrims

end PrePrims

/-- **The kernel calls a primitive with a precondition**: its launches need a proof of `Kernel.CallsPre`. -/
def Kernel.hasPre (k : Kernel) : Bool := !k.body.prePrims.isEmpty

/-! ### Preconditioned calls of loaded values

When every call of a primitive with a precondition has a load of a real input buffer as its one argument, the
launch obligation follows from a fact about the elements of those buffers (`Kernel.Lemmas.callsPre_of_preLoads`,
`Machine/CallsPreLemmas.lean`): `Kernel.preLoads` lists the buffers and the preconditions. -/

section PreLoads

/-- **A call of a primitive with a precondition whose argument is a load of a real input buffer**: the buffer
and the precondition of the call, as a predicate on the loaded value. -/
structure PreLoad (bufs : List Ty) : Type 1 where
  /-- The buffer that the argument of the call loads from. -/
  b : Var bufs .real
  /-- The precondition of the call, of the loaded value. -/
  pre : {R : Type} → [ROps R] → {Rt : {r : Rank} → Shape r → Type} → [SmallTensorOps R Rt] → R → Prop

variable {bufs : List Ty}

/-- The entries of two parts of a tree, when both have them. -/
def PreLoad.both : Option (List (PreLoad bufs)) → Option (List (PreLoad bufs)) → Option (List (PreLoad bufs))
  | some x, some y => some (x ++ y)
  | _, _ => none

/-- The entries of the parts of a tree, when each has them. -/
def PreLoad.all : List (Option (List (PreLoad bufs))) → Option (List (PreLoad bufs))
  | [] => some []
  | a :: as => PreLoad.both a (PreLoad.all as)

/-- The entry of a step as an entry of the kernel: `none` for a load of a shared array. -/
def PreLoad.unshare (shared : List Ty) (l : PreLoad (shared ++ bufs)) : Option (PreLoad bufs) :=
  match Var.split shared l.b with
  | .inl _ => none
  | .inr b => some ⟨b, l.pre⟩

/-- The entries of a step as entries of the kernel, when none loads from a shared array. -/
def PreLoad.unshareAll (shared : List Ty) : Option (List (PreLoad (shared ++ bufs))) → Option (List (PreLoad bufs))
  | none => none
  | some ls => PreLoad.all (ls.map fun l => (l.unshare shared).map ([·]))

variable {S : Sig}

/-- The buffer and the index of an expression that is a load of a real buffer. -/
def Expr.loadOf? {Γ : List Ty} : Expr S Γ .real → Option (Var S.bufs .real × Expr S Γ .int)
  | .load b i => some (b, i)
  | _ => none

/-- The entry of a call of `f` on the arguments `xs`, when `f` has a precondition and its one argument is a load
of a real buffer. -/
def Prim.preLoad? {Γ : List Ty} : {args : List Ty} → {ret : Ty} → Prim args ret →
    ((i : Fin args.length) → Expr S Γ (args.get i)) → Option (PreLoad S.bufs)
  | [.real], _, f, xs =>
    match f.pre?, (xs ⟨0, Nat.zero_lt_one⟩).loadOf? with
    | some q, some (b, _) => some ⟨b, fun x => q (x, ())⟩
    | _, _ => none
  | _, _, _, _ => none

/-- **The calls of an expression with a precondition, each on a load of a real buffer**: their entries, or
`none` when one has another argument. -/
def Expr.preLoads {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Option (List (PreLoad S.bufs))
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ => some []
  | _, .load _ i => i.preLoads
  | _, .loadv _ _ i => i.preLoads
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.preLoads
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => PreLoad.both a.preLoads b.preLoads
  | _, .comp a k => PreLoad.both a.preLoads k.preLoads
  | _, .select c a b => PreLoad.both c.preLoads (PreLoad.both a.preLoads b.preLoads)
  | _, .vofFn f => PreLoad.all ((List.finRange _).map fun j => (f j).preLoads)
  | _, .call f xs =>
    PreLoad.both (if f.hasPre then (f.preLoad? xs).map ([·]) else some [])
      (PreLoad.all ((List.finRange _).map fun j => (xs j).preLoads))

/-- The calls of a statement with a precondition, each on a load of a real buffer. -/
def Stmt.preLoads : {Γ : List Ty} → Stmt S Γ → Option (List (PreLoad S.bufs))
  | _, .skip => some []
  | _, .seq a b => PreLoad.both a.preLoads b.preLoads
  | _, .assign _ e => e.preLoads
  | _, .setComp _ k e => PreLoad.both k.preLoads e.preLoads
  | _, .letMut e rest => PreLoad.both e.preLoads rest.preLoads
  | _, .ite c t e => PreLoad.both c.preLoads (PreLoad.both t.preLoads e.preLoads)
  | _, .forRange lo hi body => PreLoad.both lo.preLoads (PreLoad.both hi.preLoads body.preLoads)
  | _, .store _ i e => PreLoad.both i.preLoads e.preLoads

/-- The calls of a work-group program with a precondition, each on a load of a real input buffer of the kernel
(not of a shared array). -/
def Prog.preLoads {shared : List Ty} : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Option (List (PreLoad S.bufs))
  | _, _, .skip => some []
  | _, _, .seq a b => PreLoad.both a.preLoads b.preLoads
  | _, _, .step s => PreLoad.unshareAll shared s.preLoads
  | _, _, .letMut e rest => PreLoad.both (PreLoad.unshareAll shared e.preLoads) rest.preLoads
  | _, _, .forRange lo hi body => PreLoad.both lo.preLoads (PreLoad.both hi.preLoads body.preLoads)

end PreLoads

/-- **The calls of the kernel with a precondition, each on a load of a real input buffer**: the buffers and the
preconditions (`none` when a call has another argument). With them the launch obligation is a fact about the
elements of the buffers (`Kernel.Lemmas.callsPre_of_preLoads`). -/
def Kernel.preLoads (k : Kernel) : Option (List (PreLoad k.sig.bufs)) := k.body.preLoads

/-! ### The calls that are performed -/

section Spec

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig}

/-- **Every call that the evaluation of `e` performs satisfies its precondition.** Every call of the tree counts,
both sides of a `select`, `&&` and `||` (as `Expr.Loads`). -/
def Expr.CallsPre (c : Ctx R S) {Γ : List Ty} (ρ : Env R Γ) : {τ : Ty} → Expr S Γ τ → Prop
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ | _, .litInt _
  | _, .litNat _ | _, .litSci _ _ _ | _, .litBool _ => True
  | _, .load _ i => i.CallsPre c ρ
  | _, .loadv _ _ i => i.CallsPre c ρ
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.CallsPre c ρ
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b | _, .comp a b => a.CallsPre c ρ ∧ b.CallsPre c ρ
  | _, .select k a b => k.CallsPre c ρ ∧ a.CallsPre c ρ ∧ b.CallsPre c ρ
  | _, .vofFn f => ∀ j, (f j).CallsPre c ρ
  | _, .call f xs => (∀ j, (xs j).CallsPre c ρ) ∧ f.Pre (Env.ofFn _ fun i => (xs i).eval c ρ)

/-- **Every call that the run of the statement from `ρ` performs satisfies its precondition**: the calls of its
expressions (`Expr.CallsPre`), of the branch of an `if` that is taken and of every iteration of a loop. -/
def Stmt.CallsPre (c : Ctx R S) : {Γ : List Ty} → Stmt S Γ → Env R Γ → Prop
  | _, .skip, _ => True
  | _, .seq a b, ρ => a.CallsPre c ρ ∧ b.CallsPre c (a.eval c ρ)
  | _, .assign _ e, ρ => e.CallsPre c ρ
  | _, .setComp _ k e, ρ => k.CallsPre c ρ ∧ e.CallsPre c ρ
  | _, .letMut e rest, ρ => e.CallsPre c ρ ∧ rest.CallsPre c (e.eval c ρ, ρ)
  | _, .ite k t e, ρ => k.CallsPre c ρ ∧ (bif k.eval c ρ then t.CallsPre c ρ else e.CallsPre c ρ)
  | _, .forRange lo hi body, ρ =>
    lo.CallsPre c ρ ∧ hi.CallsPre c ρ ∧
      ∀ j : Nat, j < (hi.eval c ρ - lo.eval c ρ).toNat →
        body.CallsPre c (lo.eval c ρ + j, forLoop (lo.eval c ρ) j (fun i ρ' => (body.eval c (i, ρ')).2) ρ)
  | _, .store _ i e, ρ => i.CallsPre c ρ ∧ e.CallsPre c ρ

/-- **Every call that the run of the body from `ρ` performs satisfies its precondition**, its returned expression
included. -/
def Body.CallsPre (c : Ctx R S) : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Env R Γ → Prop
  | _, _, .ret e, ρ => e.CallsPre c ρ
  | _, _, .letMut e rest, ρ => e.CallsPre c ρ ∧ rest.CallsPre c (e.eval c ρ, ρ)
  | _, _, .seq s rest, ρ => s.CallsPre c ρ ∧ rest.CallsPre c (s.eval c ρ)

variable {shared : List Ty}

/-- **Every call that the run of a program performs satisfies its precondition**: in every step, for every work
item of the group; in the initialiser of a private variable; in the bounds of a loop of the group. -/
def Prog.CallsPre (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs groupSize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.CallsPre groupSize gdims params bufs g δ st ∧
      b.CallsPre groupSize gdims params bufs g δ (a.eval groupSize gdims params bufs g δ st)
  | _, _, .step s, δ, st => ∀ lid : Fin groupSize, s.CallsPre (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid]
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin groupSize, e.CallsPre (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.CallsPre groupSize gdims params bufs g δ
      { st with pv := Vector.ofFn fun lid : Fin groupSize =>
          (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uniformCtx gdims params bufs g δ) ()
    let h : Int := hi.eval (uniformCtx gdims params bufs g δ) ()
    lo.CallsPre (uniformCtx gdims params bufs g δ) () ∧ hi.CallsPre (uniformCtx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.CallsPre groupSize gdims params bufs g (l + k, δ)
        (forLoop l k (fun i st => body.eval groupSize gdims params bufs g (i, δ) st) st)

/-- The calls of the expressions of the position of a substitution satisfy their preconditions (true of a
substitution that keeps the position). -/
def Subst.PosCallsPre {S' : Sig} {Δ : List Ty} (σ : Subst S S' Δ) (c' : Ctx R S') (δ : Env R Δ) : Prop :=
  σ.gid.CallsPre c' δ ∧ (∀ r k : Nat, (σ.gaxis r k).CallsPre c' δ) ∧ ∀ k : Nat, (σ.odim k).CallsPre c' δ

end Spec

section Kernel

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The launch obligation of a kernel**: every call of every work item of every group of a launch over a grid
of `gdims` groups satisfies its precondition. A kernel that calls no primitive with a precondition satisfies it
for every launch (`Kernel.Lemmas.callsPre_of_hasPre`). -/
def Kernel.CallsPre (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat) :
    Prop :=
  ∀ g < axesSize gdims, k.body.CallsPre k.groupSize gdims params bufs g () k.initState

end Kernel

end NumLean.KernelLang
