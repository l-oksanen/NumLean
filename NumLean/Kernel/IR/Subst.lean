/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Loads

/-!
# Substitution: placing a tree in another signature, among other locals, at another item

**One substitution.** A `Subst S S' Δ` says what the leaves of a tree over the signature `S` become in the
signature `S'` among the outer locals `Δ`: a parameter becomes an expression (`param`), a buffer to read or to
store to is renamed (`buf`, `out`), and the position in the launch (`gid`, `gaxis r k`, `odim k`) becomes an
expression. The position is kept unless it is given: `{ param := …, buf := …, out := … }` keeps it.

**One traversal.** `Expr.substWith var σ` replaces every leaf of an expression: a local `v` by `var v`, the
other leaves along `σ` (expressions have no binders). The other forms are definitions on it:

* `Expr.rename r`: the locals renamed (`var v := .var (r v)`, `σ := Subst.id`);
* `Expr.inst f`: the locals replaced by expressions (`σ := Subst.id`);
* `Expr.subst σ`: **a tree over the locals `Γ` placed in front of the outer locals `Δ`**: the result has the
  locals `Γ ++ Δ`, a local `v` is `Var.inl v`, and the expressions of `σ` are moved behind `Γ`
  (`Subst.under Γ σ`).

On statements and bodies (with binders, so placed in front of `Δ`):

* `Stmt.subst σ`: assigns to its own locals and stores to the renamed buffers;
* `Body.toAssign σ dst`: **the statement of a body that assigns its result** to the outer local `dst`: how a call
  of a function is statements of the caller, and how a tree written for one work item runs at another item;
* `Body.toStore σ o`: **the statement of a body that stores its result** to the buffer `o` at the position
  `σ.gid`: how a per-element kernel is a kernel (`ElemKernel.toKernel`).

Substitutions: `Subst.id S Δ` (changes nothing), `Subst.under Γ σ`, `Subst.atItemOf σ g od` (**the item `g` of a
launch with the extents `od`**: `gid` is `g`, `odim k` is `od k`, `gaxis r k` is computed from them,
`Expr.gaxisOf`, `Expr.axisStrideOf`), `Subst.front S pp pb po Δ` (a signature with more in front).

Meaning: `Subst.Agree σ c c' δ` (the expressions of `σ` compute in `c'` the parameters and the position of `c`),
`Subst.PosLoads`, `Subst.LoadsIn`, `Subst.mapWrite`, `Body.locals`. The theorems are in `IR/SubstLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **A substitution**: the parameters of `S` become expressions over the signature `S'` and the outer locals
`Δ`, the buffers are renamed, and the position in the launch becomes expressions (by default it is kept). -/
structure Subst (S S' : Sig) (Δ : List Ty) where
  param : {τ : Ty} → Var S.params τ → Expr S' Δ τ
  buf : {τ : Ty} → Var S.bufs τ → Var S'.bufs τ
  out : {τ : Ty} → Var S.outs τ → Var S'.outs τ
  /-- What `Expr.gid` becomes. -/
  gid : Expr S' Δ .int := .gid
  /-- What `Expr.gaxis r k` becomes. -/
  gaxis : (r k : Nat) → Expr S' Δ .int := fun r k => .gaxis r k
  /-- What `Expr.odim k` becomes. -/
  odim : (k : Nat) → Expr S' Δ .int := fun k => .odim k

/-- **The substitution that changes nothing**, among the locals `Δ`. -/
def Subst.id (S : Sig) (Δ : List Ty) : Subst S S Δ where
  param v := .param v
  buf b := b
  out b := b

variable {S S' : Sig} {Δ : List Ty}

/-- **The one traversal of an expression**: a local `v` becomes `var v`, a parameter, a buffer and the position
go along `σ`. Expressions have no binders, so nothing is captured. -/
def Expr.substWith {Γ Γ' : List Ty} (var : {τ : Ty} → Var Γ τ → Expr S' Γ' τ) (σ : Subst S S' Γ') :
    {τ : Ty} → Expr S Γ τ → Expr S' Γ' τ
  | _, .var v => var v
  | _, .param v => σ.param v
  | _, .gid => σ.gid
  | _, .len b => .len (σ.buf b)
  | _, .dim b k => .dim (σ.buf b) k
  | _, .odim k => σ.odim k
  | _, .loadv b n i => .loadv (σ.buf b) n (i.substWith var σ)
  | _, .gaxis r k => σ.gaxis r k
  | _, .load b i => .load (σ.buf b) (i.substWith var σ)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.substWith var σ)
  | _, .rbin op a b => .rbin op (a.substWith var σ) (b.substWith var σ)
  | _, .ineg a => .ineg (a.substWith var σ)
  | _, .ibin op a b => .ibin op (a.substWith var σ) (b.substWith var σ)
  | _, .rcmp op a b => .rcmp op (a.substWith var σ) (b.substWith var σ)
  | _, .icmp op a b => .icmp op (a.substWith var σ) (b.substWith var σ)
  | _, .not a => .not (a.substWith var σ)
  | _, .and a b => .and (a.substWith var σ) (b.substWith var σ)
  | _, .or a b => .or (a.substWith var σ) (b.substWith var σ)
  | _, .select c a b => .select (c.substWith var σ) (a.substWith var σ) (b.substWith var σ)
  | _, .toReal a => .toReal (a.substWith var σ)
  | _, .vofFn g => .vofFn fun j => (g j).substWith var σ
  | _, .vconst a => .vconst (a.substWith var σ)
  | _, .vuna op a => .vuna op (a.substWith var σ)
  | _, .vbin op a b => .vbin op (a.substWith var σ) (b.substWith var σ)
  | _, .comp a k => .comp (a.substWith var σ) (k.substWith var σ)
  | _, .call fn xs => .call fn fun i => (xs i).substWith var σ
  | _, .dot a b => .dot (a.substWith var σ) (b.substWith var σ)

/-- The expression with its locals renamed along `r`. -/
def Expr.rename {Γ Γ' : List Ty} (r : {τ : Ty} → Var Γ τ → Var Γ' τ) {τ : Ty} (e : Expr S Γ τ) : Expr S Γ' τ :=
  e.substWith (fun v => .var (r v)) (Subst.id S Γ')

/-- **The expression with its locals replaced by expressions**: the local `v` becomes `f v`, an expression among
the locals `Γ'`. With it an expression written with a local for its argument is applied to an argument
expression (`AccessPattern.lift`, `Relation/AccessPattern.lean`). -/
def Expr.inst {Γ Γ' : List Ty} (f : {τ : Ty} → Var Γ τ → Expr S Γ' τ) {τ : Ty} (e : Expr S Γ τ) : Expr S Γ' τ :=
  e.substWith f (Subst.id S Γ')

/-- The substitution with its expressions moved behind the locals `Γ`. -/
def Subst.under (Γ : List Ty) (σ : Subst S S' Δ) : Subst S S' (Γ ++ Δ) where
  param v := (σ.param v).rename (Var.inr Γ)
  buf := σ.buf
  out := σ.out
  gid := σ.gid.rename (Var.inr Γ)
  gaxis r k := (σ.gaxis r k).rename (Var.inr Γ)
  odim k := (σ.odim k).rename (Var.inr Γ)

/-- **The expression substituted along `σ`**: its locals `Γ` are the first locals of the result, and the
expressions of `σ` (over the outer locals `Δ`) come after them. -/
def Expr.subst (σ : Subst S S' Δ) {Γ : List Ty} {τ : Ty} (e : Expr S Γ τ) : Expr S' (Γ ++ Δ) τ :=
  e.substWith (fun v => .var (Var.inl v)) (σ.under Γ)

/-- The statement substituted along `σ`: it assigns to its own locals (the first locals of the result) and stores
to the renamed buffers. A local it declares is declared in front of `Γ ++ Δ`. -/
def Stmt.subst (σ : Subst S S' Δ) : {Γ : List Ty} → Stmt S Γ → Stmt S' (Γ ++ Δ)
  | _, .skip => .skip
  | _, .seq a b => .seq (a.subst σ) (b.subst σ)
  | _, .assign v e => .assign (Var.inl v) (e.subst σ)
  | _, .setComp v k e => .setComp (Var.inl v) (k.subst σ) (e.subst σ)
  | _, .letMut e rest => .letMut (e.subst σ) (rest.subst σ)
  | _, .ite c t e => .ite (c.subst σ) (t.subst σ) (e.subst σ)
  | _, .forRange lo hi body => .forRange (lo.subst σ) (hi.subst σ) (body.subst σ)
  | _, .store b i e => .store (σ.out b) (i.subst σ) (e.subst σ)

/-- **The statement of a body that assigns its result**: the statements of the body, substituted along `σ`, then
the assignment of the returned value to the outer local `dst`. -/
def Body.toAssign (σ : Subst S S' Δ) {τ : Ty} (dst : Var Δ τ) : {Γ : List Ty} → Body S Γ τ → Stmt S' (Γ ++ Δ)
  | Γ, .ret e => .assign (Var.inr Γ dst) (e.subst σ)
  | _, .letMut e rest => .letMut (e.subst σ) (rest.toAssign σ dst)
  | _, .seq s rest => .seq (s.subst σ) (rest.toAssign σ dst)

/-- **The statement of a body that stores its result**: the statements of the body, substituted along `σ`, then
the store of the returned value to the buffer `o` at the position of the item (`σ.gid`). -/
def Body.toStore (σ : Subst S S' Δ) {τ : Ty} (o : Var S'.outs τ) : {Γ : List Ty} → Body S Γ τ → Stmt S' (Γ ++ Δ)
  | Γ, .ret e => .store o ((σ.under Γ).gid) (e.subst σ)
  | _, .letMut e rest => .letMut (e.subst σ) (rest.toStore σ o)
  | _, .seq s rest => .seq (s.subst σ) (rest.toStore σ o)

/-! ### Substitutions -/

/-- The product of the extents `od (k + 1), …, od (r - 1)` of a launch whose extents are the expressions `od`
(`axisStride`). -/
def Expr.axisStrideOf {Γ : List Ty} (od : Nat → Expr S Γ .int) (r k : Nat) : Expr S Γ .int :=
  (List.range' (k + 1) (r - (k + 1))).foldl (fun acc l => .ibin .mul acc (od l)) (.litInt 1)

/-- **Index `k` of the item at the row-major position `g` of a launch with `r` axes and the extents `od`**, as
an expression of `g` and of the expressions `od` (`axisIndex`). -/
def Expr.gaxisOf {Γ : List Ty} (g : Expr S Γ .int) (od : Nat → Expr S Γ .int) (r k : Nat) : Expr S Γ .int :=
  if k = 0 then .ibin .div g (Expr.axisStrideOf od r k)
  else .ibin .mod (.ibin .div g (Expr.axisStrideOf od r k)) (od k)

/-- **The substitution that places a tree at the item `g` of a launch with the extents `od`**: the parameters
and the buffers go along `σ`, the position `gid` is the expression `g`, the extent `odim k` is the expression
`od k`, and the index along an axis is computed from `g` and `od` (`Expr.gaxisOf`). The launch the tree was
written for (over the items) need not be the launch it is placed in (over the sources, say); `od := .odim`
places it in the same launch. -/
def Subst.atItemOf (σ : Subst S S' Δ) (g : Expr S' Δ .int) (od : Nat → Expr S' Δ .int) : Subst S S' Δ :=
  { σ with gid := g, gaxis := fun r k => Expr.gaxisOf g od r k, odim := od }

/-- **The substitution into a signature with more in front**: the parameters `pp`, the buffers `pb` and the
outputs `po` in front of those of `S`. A parameter is itself and a buffer is itself, at its new position. The
signatures of a work-group program and of the bodies of a store kernel are of this form (`stepSig`, `uniformSig`,
`ssig`), and so is a signature with the buffers of an assembled program in front of the buffers of a pattern
(`AccessPattern.lift`). `Subst.Lemmas.agree_front` is its agreement. -/
def Subst.front (S : Sig) (pp pb po : List Ty) (Δ : List Ty) :
    Subst S { params := pp ++ S.params, bufs := pb ++ S.bufs, outs := po ++ S.outs } Δ where
  param v := .param (Var.inr pp v)
  buf b := Var.inr pb b
  out o := Var.inr po o

/-- The buffers (by position) that the expressions of the substitution load: the expressions of the parameters
and of the position load from `L` only. -/
def Subst.LoadsIn (σ : Subst S S' Δ) (L : List Nat) : Prop :=
  (∀ {τ : Ty} (v : Var S.params τ), ∀ b ∈ (σ.param v).loadBufs, b ∈ L) ∧ (∀ b ∈ σ.gid.loadBufs, b ∈ L) ∧
    (∀ r k : Nat, ∀ b ∈ (σ.gaxis r k).loadBufs, b ∈ L) ∧ ∀ k : Nat, ∀ b ∈ (σ.odim k).loadBufs, b ∈ L

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The store with its buffer renamed along the substitution. -/
def Subst.mapWrite (σ : Subst S S' Δ) (w : Write R S.outs) : Write R S'.outs :=
  { τ := w.τ, target := σ.out w.target, idx := w.idx, val := w.val }

/-- **The locals the statements of a body leave** (the returned expression changes none; a local the body declares
is dropped at the end of its scope). -/
@[nospecialize] def Body.locals (c : Ctx R S) : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Env R Γ → Env R Γ
  | _, _, .ret _, ρ => ρ
  | _, _, .letMut e rest, ρ => (rest.locals c (e.eval c ρ, ρ)).2
  | _, _, .seq s rest, ρ => rest.locals c (s.eval c ρ)

/-- **The contexts `c`, `c'` and the outer locals `δ` agree along the substitution**: the expression of a
parameter computes the parameter, a renamed buffer is the original one, and the expressions of the position
compute, in `c'`, the position of `c`: its `gid`, its indices along the axes and the extents of its launch. For a
substitution that keeps the position this says that `c` and `c'` have the same position. -/
structure Subst.Agree (σ : Subst S S' Δ) (c : Ctx R S) (c' : Ctx R S') (δ : Env R Δ) : Prop where
  param : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).eval c' δ = c.params.get v
  buf : ∀ {τ : Ty} (b : Var S.bufs τ), c'.bufs.get (σ.buf b) = c.bufs.get b
  gid : σ.gid.eval c' δ = (c.gid : Int)
  gaxis : ∀ r k : Nat, (σ.gaxis r k).eval c' δ = ((axisIndex c.odims c.gid r k : Nat) : Int)
  odim : ∀ k : Nat, (σ.odim k).eval c' δ = ((c.odims.getD k 1 : Nat) : Int)

/-- The loads of the expressions of the position satisfy `P` (true of a substitution that keeps the
position). -/
def Subst.PosLoads (σ : Subst S S' Δ) (P : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop) (c' : Ctx R S')
    (δ : Env R Δ) : Prop :=
  σ.gid.Loads P c' δ ∧ (∀ r k : Nat, (σ.gaxis r k).Loads P c' δ) ∧ ∀ k : Nat, (σ.odim k).Loads P c' δ

end Eval

end NumLean.KernelLang
