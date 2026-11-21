module

public import NumLean.Kernel.IR.Internal.Subst
public import NumLean.Kernel.IR.Loads

/-!
# Substituting the position in the launch

`Subst` (`IR/Internal/Subst.lean`) replaces the parameters of a tree by expressions and keeps the position in the
launch: the tree and its copy are run by the same work item. A `SubstAt S S' Δ` is a `Subst` that also replaces
**the position**: `Expr.gid`, `Expr.gaxis r k` and `Expr.odim k` become expressions over the signature `S'` and
the outer locals `Δ`. With it a tree that is written for "the work item" (a local function: what one work item
computes from the values it is given) is evaluated **at another item**: the item whose position an expression of
the target computes.

* `Expr.substAt σ`, `Stmt.substAt σ`, `Body.toAssignAt σ dst`: as `Expr.subst`, `Stmt.subst`, `Body.toAssign`;
* `SubstAt.Agree σ c c' δ`: the contexts agree along `σ`, where the position of `c` is what the expressions of
  `σ` compute in `c'` (the positions of `c` and `c'` need not be the same);
* `Subst.toAt σ`: the substitution that keeps the position (`Expr.Lemmas.substAt_toAt`: it is `Expr.subst σ`);
* `Subst.id S Δ`: the substitution that changes nothing;
* `Subst.atItem σ g`: **the substitution that places the tree at the item `g`** of the same launch grid: `gid` is
  the expression `g`, `gaxis r k` is computed from `g` and the extents of the launch (`Expr.gaxisAt`), `odim k`
  is kept. `SubstAt.Lemmas.agree_atItem` is its agreement.

That the substitution does not change the meaning is in `IR/Internal/SubstAtLemmas.lean`, and what it does to
the loads in `IR/Internal/SubstAtLoadsLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **A substitution of the parameters and of the position in the launch**: the parameters of `S` become
expressions over the signature `S'` and the outer locals `Δ`, the buffers are renamed (`Subst`), and so do the
position of the work item (`gid`), its index along an axis (`gaxis r k`) and the extents of the launch
(`odim k`). -/
structure SubstAt (S S' : Sig) (Δ : List Ty) extends Subst S S' Δ where
  /-- What `Expr.gid` becomes. -/
  gid : Expr S' Δ .int
  /-- What `Expr.gaxis r k` becomes. -/
  gaxis : (r k : Nat) → Expr S' Δ .int
  /-- What `Expr.odim k` becomes. -/
  odim : (k : Nat) → Expr S' Δ .int

variable {S S' : Sig} {Δ : List Ty}

/-- **The substitution that keeps the position**: `Expr.substAt` along it is `Expr.subst`
(`Expr.Lemmas.substAt_toAt`). -/
def Subst.toAt (σ : Subst S S' Δ) : SubstAt S S' Δ :=
  { σ with gid := .gid, gaxis := fun r k => .gaxis r k, odim := fun k => .odim k }

/-- **The substitution that changes nothing**, among the outer locals `Δ`: a parameter is itself, a buffer is
itself. `(Subst.id S Δ).atItem g` places a tree of the signature `S` at the item `g`. -/
def Subst.id (S : Sig) (Δ : List Ty) : Subst S S Δ where
  param v := .param v
  buf b := b
  out b := b

/-- The product of the extents of the axes `k + 1, …, r - 1` of the launch, as an expression
(`axisStride`). -/
def Expr.axisStrideE {Γ : List Ty} (r k : Nat) : Expr S Γ .int :=
  (List.range' (k + 1) (r - (k + 1))).foldl (fun acc l => .ibin .mul acc (.odim l)) (.litInt 1)

/-- **Index `k` of the item at the row-major position `g` of a launch with `r` axes**, as an expression of `g`
and the extents of the launch: what `Expr.gaxis r k` is for the work item, for another item (`axisIndex`). -/
def Expr.gaxisAt {Γ : List Ty} (g : Expr S Γ .int) (r k : Nat) : Expr S Γ .int :=
  if k = 0 then .ibin .div g (Expr.axisStrideE r k)
  else .ibin .mod (.ibin .div g (Expr.axisStrideE r k)) (.odim k)

/-- **The substitution that places a tree at the item `g`** of the same launch grid: the parameters and the
buffers go along `σ`, the position `gid` is the expression `g`, the index along an axis is computed from `g`
(`Expr.gaxisAt`), and the extents of the launch are kept. -/
def Subst.atItem (σ : Subst S S' Δ) (g : Expr S' Δ .int) : SubstAt S S' Δ :=
  { σ with gid := g, gaxis := fun r k => Expr.gaxisAt g r k, odim := fun k => .odim k }

/-- The expression substituted along `σ`: its locals `Γ` are the first locals of the result, a parameter is the
expression `σ.param` gives (over the outer locals `Δ`, which come after `Γ`), a buffer is renamed, and the
position in the launch (`gid`, `gaxis r k`, `odim k`) is the expression `σ` gives for it. -/
def Expr.substAt (σ : SubstAt S S' Δ) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Expr S' (Γ ++ Δ) τ
  | _, .var v => .var (Var.inl v)
  | _, .param v => (σ.param v).rename (fun w => Var.inr Γ w)
  | _, .gid => σ.gid.rename (fun w => Var.inr Γ w)
  | _, .len b => .len (σ.buf b)
  | _, .dim b k => .dim (σ.buf b) k
  | _, .odim k => (σ.odim k).rename (fun w => Var.inr Γ w)
  | _, .loadv b n i => .loadv (σ.buf b) n (i.substAt σ)
  | _, .gaxis r k => (σ.gaxis r k).rename (fun w => Var.inr Γ w)
  | _, .load b i => .load (σ.buf b) (i.substAt σ)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.substAt σ)
  | _, .rbin op a b => .rbin op (a.substAt σ) (b.substAt σ)
  | _, .ineg a => .ineg (a.substAt σ)
  | _, .ibin op a b => .ibin op (a.substAt σ) (b.substAt σ)
  | _, .rcmp op a b => .rcmp op (a.substAt σ) (b.substAt σ)
  | _, .icmp op a b => .icmp op (a.substAt σ) (b.substAt σ)
  | _, .not a => .not (a.substAt σ)
  | _, .and a b => .and (a.substAt σ) (b.substAt σ)
  | _, .or a b => .or (a.substAt σ) (b.substAt σ)
  | _, .select c a b => .select (c.substAt σ) (a.substAt σ) (b.substAt σ)
  | _, .toReal a => .toReal (a.substAt σ)
  | _, .vofFn g => .vofFn fun j => (g j).substAt σ
  | _, .vconst a => .vconst (a.substAt σ)
  | _, .vuna op a => .vuna op (a.substAt σ)
  | _, .vbin op a b => .vbin op (a.substAt σ) (b.substAt σ)
  | _, .comp a k => .comp (a.substAt σ) (k.substAt σ)
  | _, .call fn xs => .call fn fun i => (xs i).substAt σ
  | _, .dot a b => .dot (a.substAt σ) (b.substAt σ)

/-- The statement substituted along `σ`, with the position in the launch substituted too: it assigns to its own locals (the first locals of the result) and stores
to the renamed buffers. A local it declares is declared in front of `Γ ++ Δ`. -/
def Stmt.substAt (σ : SubstAt S S' Δ) : {Γ : List Ty} → Stmt S Γ → Stmt S' (Γ ++ Δ)
  | _, .skip => .skip
  | _, .seq a b => .seq (a.substAt σ) (b.substAt σ)
  | _, .assign v e => .assign (Var.inl v) (e.substAt σ)
  | _, .setComp v k e => .setComp (Var.inl v) (k.substAt σ) (e.substAt σ)
  | _, .letMut e rest => .letMut (e.substAt σ) (rest.substAt σ)
  | _, .ite c t e => .ite (c.substAt σ) (t.substAt σ) (e.substAt σ)
  | _, .forRange lo hi body => .forRange (lo.substAt σ) (hi.substAt σ) (body.substAt σ)
  | _, .store b i e => .store (σ.out b) (i.substAt σ) (e.substAt σ)

/-- **The statement of a body that assigns its result, at a substituted position**: the statements of the body,
substituted along `σ`, then the assignment of the returned value to the outer local `dst`. -/
def Body.toAssignAt (σ : SubstAt S S' Δ) {τ : Ty} (dst : Var Δ τ) : {Γ : List Ty} → Body S Γ τ → Stmt S' (Γ ++ Δ)
  | Γ, .ret e => .assign (Var.inr Γ dst) (e.substAt σ)
  | _, .letMut e rest => .letMut (e.substAt σ) (rest.toAssignAt σ dst)
  | _, .seq s rest => .seq (s.substAt σ) (rest.toAssignAt σ dst)

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The contexts `c`, `c'` and the outer locals `δ` agree along the substitution**: the expression of a
parameter computes the parameter, a renamed buffer is the original one, and the expressions of the position
compute, in `c'`, the position of `c`: its `gid`, its indices along the axes and the extents of its launch. The
position of `c'` itself is free. -/
structure SubstAt.Agree (σ : SubstAt S S' Δ) (c : Ctx R S) (c' : Ctx R S') (δ : Env R Δ) : Prop where
  param : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).eval c' δ = c.params.get v
  buf : ∀ {τ : Ty} (b : Var S.bufs τ), c'.bufs.get (σ.buf b) = c.bufs.get b
  gid : σ.gid.eval c' δ = (c.gid : Int)
  gaxis : ∀ r k : Nat, (σ.gaxis r k).eval c' δ = ((axisIndex c.odims c.gid r k : Nat) : Int)
  odim : ∀ k : Nat, (σ.odim k).eval c' δ = ((c.odims.getD k 1 : Nat) : Int)

/-- The loads of the expressions of the position satisfy `P`. -/
def SubstAt.PosLoads (σ : SubstAt S S' Δ) (P : {σ₁ : Ty} → Var S'.bufs σ₁ → Int → Prop) (c' : Ctx R S')
    (δ : Env R Δ) : Prop :=
  σ.gid.Loads P c' δ ∧ (∀ r k : Nat, (σ.gaxis r k).Loads P c' δ) ∧ ∀ k : Nat, (σ.odim k).Loads P c' δ

end Eval

end NumLean.KernelLang
