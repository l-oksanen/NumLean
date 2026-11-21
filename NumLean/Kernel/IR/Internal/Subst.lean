module

public import NumLean.Kernel.IR.Internal.SigMap
public import NumLean.Kernel.IR.Prog

/-!
# Substituting the parameters of a signature by expressions

A `Subst S S' Δ` sends every parameter of the signature `S` to an **expression** over the signature `S'` and the
outer locals `Δ`, and every readable and writable buffer of `S` to one of `S'` of the same type. With it a tree
written over `S` and the locals `Γ` is placed inside a context that has the further locals `Δ`: the tree over `S'`
has the locals `Γ ++ Δ`, its own first.

* `Expr.rename r` renames the locals of an expression (expressions have no binders).
* `Expr.subst σ`, `Stmt.subst σ` substitute along `σ`: a local `v` becomes the local `Var.inl v`, a parameter `v`
  becomes the expression `σ.param v` (over `Δ`, moved behind `Γ` with `Var.inr Γ`), a buffer goes through
  `σ.buf` or `σ.out`.
* `Body.toAssign σ dst` is the statement of a body that **assigns its result**: the statements of the body,
  substituted, and at the end the assignment of the returned value to the outer local `dst`. It is how a call of
  a function is statements of the caller.

`Subst.Agree σ c c' δ` says that the contexts `c`, `c'` and the outer locals `δ` agree along `σ`. That
substitution does not change the meaning for such contexts is in `IR/Internal/SubstLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- Parameters of `S` become expressions over the signature `S'` and the outer locals `Δ`; buffers are renamed. -/
structure Subst (S S' : Sig) (Δ : List Ty) where
  param : {τ : Ty} → Var S.params τ → Expr S' Δ τ
  buf : {τ : Ty} → Var S.bufs τ → Var S'.bufs τ
  out : {τ : Ty} → Var S.outs τ → Var S'.outs τ

variable {S S' : Sig} {Δ : List Ty}

/-- The expression with its locals renamed along `r`. -/
def Expr.rename {Γ Γ' : List Ty} (r : {τ : Ty} → Var Γ τ → Var Γ' τ) : {τ : Ty} → Expr S Γ τ → Expr S Γ' τ
  | _, .var v => .var (r v)
  | _, .param v => .param v
  | _, .gid => .gid
  | _, .len b => .len b
  | _, .dim b k => .dim b k
  | _, .odim k => .odim k
  | _, .loadv b n i => .loadv b n (i.rename r)
  | _, .gaxis n k => .gaxis n k
  | _, .load b i => .load b (i.rename r)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.rename r)
  | _, .rbin op a b => .rbin op (a.rename r) (b.rename r)
  | _, .ineg a => .ineg (a.rename r)
  | _, .ibin op a b => .ibin op (a.rename r) (b.rename r)
  | _, .rcmp op a b => .rcmp op (a.rename r) (b.rename r)
  | _, .icmp op a b => .icmp op (a.rename r) (b.rename r)
  | _, .not a => .not (a.rename r)
  | _, .and a b => .and (a.rename r) (b.rename r)
  | _, .or a b => .or (a.rename r) (b.rename r)
  | _, .select c a b => .select (c.rename r) (a.rename r) (b.rename r)
  | _, .toReal a => .toReal (a.rename r)
  | _, .vofFn g => .vofFn fun j => (g j).rename r
  | _, .vconst a => .vconst (a.rename r)
  | _, .vuna op a => .vuna op (a.rename r)
  | _, .vbin op a b => .vbin op (a.rename r) (b.rename r)
  | _, .comp a k => .comp (a.rename r) (k.rename r)
  | _, .call fn xs => .call fn fun i => (xs i).rename r
  | _, .dot a b => .dot (a.rename r) (b.rename r)

/-- The expression substituted along `σ`: its locals `Γ` are the first locals of the result, a parameter is the
expression `σ.param` gives (over the outer locals `Δ`, which come after `Γ`), a buffer is renamed. -/
def Expr.subst (σ : Subst S S' Δ) {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Expr S' (Γ ++ Δ) τ
  | _, .var v => .var (Var.inl v)
  | _, .param v => (σ.param v).rename (fun w => Var.inr Γ w)
  | _, .gid => .gid
  | _, .len b => .len (σ.buf b)
  | _, .dim b k => .dim (σ.buf b) k
  | _, .odim k => .odim k
  | _, .loadv b n i => .loadv (σ.buf b) n (i.subst σ)
  | _, .gaxis r k => .gaxis r k
  | _, .load b i => .load (σ.buf b) (i.subst σ)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.subst σ)
  | _, .rbin op a b => .rbin op (a.subst σ) (b.subst σ)
  | _, .ineg a => .ineg (a.subst σ)
  | _, .ibin op a b => .ibin op (a.subst σ) (b.subst σ)
  | _, .rcmp op a b => .rcmp op (a.subst σ) (b.subst σ)
  | _, .icmp op a b => .icmp op (a.subst σ) (b.subst σ)
  | _, .not a => .not (a.subst σ)
  | _, .and a b => .and (a.subst σ) (b.subst σ)
  | _, .or a b => .or (a.subst σ) (b.subst σ)
  | _, .select c a b => .select (c.subst σ) (a.subst σ) (b.subst σ)
  | _, .toReal a => .toReal (a.subst σ)
  | _, .vofFn g => .vofFn fun j => (g j).subst σ
  | _, .vconst a => .vconst (a.subst σ)
  | _, .vuna op a => .vuna op (a.subst σ)
  | _, .vbin op a b => .vbin op (a.subst σ) (b.subst σ)
  | _, .comp a k => .comp (a.subst σ) (k.subst σ)
  | _, .call fn xs => .call fn fun i => (xs i).subst σ
  | _, .dot a b => .dot (a.subst σ) (b.subst σ)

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

/-- The contexts `c`, `c'` and the outer locals `δ` agree along the substitution: the expression of a parameter
computes the parameter, a renamed buffer is the original one, and the position in the launch is the same. -/
structure Subst.Agree (σ : Subst S S' Δ) (c : Ctx R S) (c' : Ctx R S') (δ : Env R Δ) : Prop where
  param : ∀ {τ : Ty} (v : Var S.params τ), (σ.param v).eval c' δ = c.params.get v
  buf : ∀ {τ : Ty} (b : Var S.bufs τ), c'.bufs.get (σ.buf b) = c.bufs.get b
  gid : c'.gid = c.gid
  odims : c'.odims = c.odims

end Eval

end NumLean.KernelLang
