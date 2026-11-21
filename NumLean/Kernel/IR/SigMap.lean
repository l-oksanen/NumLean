module

public import NumLean.Kernel.IR.Eval

/-!
# Renaming the signature of expressions and statements

A `SigMap S S'` sends every parameter, readable buffer and writable buffer of the signature `S` to one of `S'` of
the same type. `Expr.mapSig`, `Stmt.mapSig` rename a tree along it; the locals are not touched. With it a tree
written over the signature of a kernel is a tree over the signature of a step of a work-group program (`wsig`:
the same parameters behind the local index).

`Body.toStmt f o` is the statement of a body that **stores its result**: the statements of the body, renamed,
and at the end the store of the returned value to the writable buffer `o` at the position of the work item
(`Expr.gid`). It is how a per-element kernel is a kernel (`ElemKernel.toKernel`, `IR/ElemKernel.lean`).

That renaming does not change the meaning is in `IR/SigMapLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- A renaming of the signature `S` into `S'`: where each parameter, each buffer to read and each buffer to store
to goes. -/
structure SigMap (S S' : Sig) where
  param : {τ : Ty} → Var S.params τ → Var S'.params τ
  buf : {τ : Ty} → Var S.bufs τ → Var S'.bufs τ
  out : {τ : Ty} → Var S.outs τ → Var S'.outs τ

variable {S S' : Sig}

/-- The expression with its parameters and buffers renamed. -/
def Expr.mapSig (f : SigMap S S') {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Expr S' Γ τ
  | _, .var v => .var v
  | _, .param v => .param (f.param v)
  | _, .gid => .gid
  | _, .len b => .len (f.buf b)
  | _, .dim b k => .dim (f.buf b) k
  | _, .odim k => .odim k
  | _, .loadv b n i => .loadv (f.buf b) n (i.mapSig f)
  | _, .gaxis r k => .gaxis r k
  | _, .load b i => .load (f.buf b) (i.mapSig f)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.mapSig f)
  | _, .rbin op a b => .rbin op (a.mapSig f) (b.mapSig f)
  | _, .ineg a => .ineg (a.mapSig f)
  | _, .ibin op a b => .ibin op (a.mapSig f) (b.mapSig f)
  | _, .rcmp op a b => .rcmp op (a.mapSig f) (b.mapSig f)
  | _, .icmp op a b => .icmp op (a.mapSig f) (b.mapSig f)
  | _, .not a => .not (a.mapSig f)
  | _, .and a b => .and (a.mapSig f) (b.mapSig f)
  | _, .or a b => .or (a.mapSig f) (b.mapSig f)
  | _, .select c a b => .select (c.mapSig f) (a.mapSig f) (b.mapSig f)
  | _, .toReal a => .toReal (a.mapSig f)
  | _, .vofFn g => .vofFn fun j => (g j).mapSig f
  | _, .vconst a => .vconst (a.mapSig f)
  | _, .vuna op a => .vuna op (a.mapSig f)
  | _, .vbin op a b => .vbin op (a.mapSig f) (b.mapSig f)
  | _, .comp a k => .comp (a.mapSig f) (k.mapSig f)
  | _, .call fn xs => .call fn fun i => (xs i).mapSig f
  | _, .dot a b => .dot (a.mapSig f) (b.mapSig f)

/-- The statement with its parameters and buffers renamed. -/
def Stmt.mapSig (f : SigMap S S') : {Γ : List Ty} → Stmt S Γ → Stmt S' Γ
  | _, .skip => .skip
  | _, .seq a b => .seq (a.mapSig f) (b.mapSig f)
  | _, .assign v e => .assign v (e.mapSig f)
  | _, .setComp v k e => .setComp v (k.mapSig f) (e.mapSig f)
  | _, .letMut e rest => .letMut (e.mapSig f) (rest.mapSig f)
  | _, .ite c t e => .ite (c.mapSig f) (t.mapSig f) (e.mapSig f)
  | _, .forRange lo hi body => .forRange (lo.mapSig f) (hi.mapSig f) (body.mapSig f)
  | _, .store b i e => .store (f.out b) (i.mapSig f) (e.mapSig f)

/-- **The statement of a body that stores its result**: the statements of the body, renamed along `f`, then the
store of the returned value to the buffer `o` at the position of the work item. -/
def Body.toStmt (f : SigMap S S') : {Γ : List Ty} → {τ : Ty} → Var S'.outs τ → Body S Γ τ → Stmt S' Γ
  | _, _, o, .ret e => .store o .gid (e.mapSig f)
  | _, _, o, .letMut e rest => .letMut (e.mapSig f) (rest.toStmt f o)
  | _, _, o, .seq s rest => .seq (s.mapSig f) (rest.toStmt f o)

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The store with its buffer renamed. -/
def Write.mapOut (f : SigMap S S') (w : Write R S.outs) : Write R S'.outs :=
  { τ := w.τ, target := f.out w.target, idx := w.idx, val := w.val }

/-- **The stores the statements of a body issue**, in the order of the program (the returned expression issues
none). -/
@[nospecialize] def Body.writes (c : Ctx R S) : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → Env R Γ → List (Write R S.outs)
  | _, _, .ret _, _ => []
  | _, _, .letMut e rest, ρ => rest.writes c (e.eval c ρ, ρ)
  | _, _, .seq s rest, ρ => s.writes c ρ ++ rest.writes c (s.eval c ρ)

/-- The two contexts agree along the renaming: a renamed parameter or buffer is the original one, and the position
in the launch is the same. -/
structure SigMap.Agree (f : SigMap S S') (c : Ctx R S) (c' : Ctx R S') : Prop where
  param : ∀ {τ : Ty} (v : Var S.params τ), c'.params.get (f.param v) = c.params.get v
  buf : ∀ {τ : Ty} (b : Var S.bufs τ), c'.bufs.get (f.buf b) = c.bufs.get b
  gid : c'.gid = c.gid
  odims : c'.odims = c.odims

end Eval

end NumLean.KernelLang
