module

public import NumLean.Kernel.IR.Internal.Subst
public import NumLean.Kernel.IR.Internal.SubstAt

/-!
# Substitution: placing a tree in another signature, among other locals, at another item

The public file of substitution. The definitions the first users needed are declared in
`IR/Internal/Subst.lean` and `IR/Internal/SubstAt.lean`, which this file imports; a user imports this file (and
`IR/SubstLemmas.lean` for the theorems), not the `Internal/` modules.

From `IR/Internal/Subst.lean`:

* `Subst S S' Δ`: the parameters of `S` become expressions over `S'` and the outer locals `Δ`, the buffers are
  renamed; `Subst.Agree σ c c' δ`: two contexts agree along it;
* `Expr.rename`, `Expr.subst σ`, `Stmt.subst σ`, `Body.toAssign σ dst` (the statement of a body that assigns its
  result: how a call is statements of the caller), `Body.locals`, `Subst.mapWrite`.

From `IR/Internal/SubstAt.lean`:

* `SubstAt S S' Δ`: a `Subst` that also replaces the position in the launch (`gid`, `gaxis r k`, `odim k`);
  `SubstAt.Agree`, `SubstAt.PosLoads`;
* `Expr.substAt σ`, `Stmt.substAt σ`, `Body.toAssignAt σ dst`;
* `Subst.toAt σ` (keeps the position), `Subst.id S Δ` (changes nothing), `Subst.atItem σ g` (the item `g` of the
  same launch grid), `Expr.axisStrideE`, `Expr.gaxisAt`.

Declared here:

* `Expr.inst f`: **the locals of an expression replaced by expressions** (expressions have no binders). With it
  an expression written with a local for its argument is applied to an argument expression
  (`AccessPattern.lift`, `Scatter/AccessPattern.lean`);
* `Subst.atItemOf σ g od`: **the substitution that places a tree at the item `g` of a launch with the extents
  `od`**, given as expressions of the target: the launch the tree was written for need not be the launch it is
  placed in. `gid` is `g`, `odim k` is `od k`, and `gaxis r k` is computed from `g` and `od`
  (`Expr.gaxisOf`, `Expr.axisStrideOf`). `Subst.atItem σ g` is the case `od k = Expr.odim k`;
* `Subst.front S pp pb po Δ`: the substitution into the signature with the parameters `pp`, the buffers `pb`
  and the outputs `po` in front of those of `S`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {S S' : Sig} {Δ : List Ty}

/-- **The expression with its locals replaced by expressions**: the local `v` becomes `f v`, an expression
among the locals `Γ'`. Expressions have no binders, so nothing is captured. -/
def Expr.inst {Γ Γ' : List Ty} (f : {τ : Ty} → Var Γ τ → Expr S Γ' τ) : {τ : Ty} → Expr S Γ τ → Expr S Γ' τ
  | _, .var v => f v
  | _, .param v => .param v
  | _, .gid => .gid
  | _, .len b => .len b
  | _, .dim b k => .dim b k
  | _, .odim k => .odim k
  | _, .loadv b n i => .loadv b n (i.inst f)
  | _, .gaxis n k => .gaxis n k
  | _, .load b i => .load b (i.inst f)
  | _, .litInt n => .litInt n
  | _, .litNat n => .litNat n
  | _, .litSci m s e => .litSci m s e
  | _, .litBool b => .litBool b
  | _, .runa op a => .runa op (a.inst f)
  | _, .rbin op a b => .rbin op (a.inst f) (b.inst f)
  | _, .ineg a => .ineg (a.inst f)
  | _, .ibin op a b => .ibin op (a.inst f) (b.inst f)
  | _, .rcmp op a b => .rcmp op (a.inst f) (b.inst f)
  | _, .icmp op a b => .icmp op (a.inst f) (b.inst f)
  | _, .not a => .not (a.inst f)
  | _, .and a b => .and (a.inst f) (b.inst f)
  | _, .or a b => .or (a.inst f) (b.inst f)
  | _, .select c a b => .select (c.inst f) (a.inst f) (b.inst f)
  | _, .toReal a => .toReal (a.inst f)
  | _, .vofFn g => .vofFn fun j => (g j).inst f
  | _, .vconst a => .vconst (a.inst f)
  | _, .vuna op a => .vuna op (a.inst f)
  | _, .vbin op a b => .vbin op (a.inst f) (b.inst f)
  | _, .comp a k => .comp (a.inst f) (k.inst f)
  | _, .call fn xs => .call fn fun i => (xs i).inst f
  | _, .dot a b => .dot (a.inst f) (b.inst f)

/-- The product of the extents `od (k + 1), …, od (r - 1)` of a launch whose extents are the expressions `od`
(`axisStride`). `Expr.axisStrideE` is the case of the launch of the work item. -/
def Expr.axisStrideOf {Γ : List Ty} (od : Nat → Expr S Γ .int) (r k : Nat) : Expr S Γ .int :=
  (List.range' (k + 1) (r - (k + 1))).foldl (fun acc l => .ibin .mul acc (od l)) (.litInt 1)

/-- **Index `k` of the item at the row-major position `g` of a launch with `r` axes and the extents `od`**, as
an expression of `g` and of the expressions `od` (`axisIndex`). `Expr.gaxisAt` is the case of the launch of the
work item. -/
def Expr.gaxisOf {Γ : List Ty} (g : Expr S Γ .int) (od : Nat → Expr S Γ .int) (r k : Nat) : Expr S Γ .int :=
  if k = 0 then .ibin .div g (Expr.axisStrideOf od r k)
  else .ibin .mod (.ibin .div g (Expr.axisStrideOf od r k)) (od k)

/-- **The substitution that places a tree at the item `g` of a launch with the extents `od`**: the parameters
and the buffers go along `σ`, the position `gid` is the expression `g`, the extent `odim k` is the expression
`od k`, and the index along an axis is computed from `g` and `od` (`Expr.gaxisOf`). The launch the tree was
written for (over the items) need not be the launch it is placed in (over the sources, say). -/
def Subst.atItemOf (σ : Subst S S' Δ) (g : Expr S' Δ .int) (od : Nat → Expr S' Δ .int) : SubstAt S S' Δ :=
  { σ with gid := g, gaxis := fun r k => Expr.gaxisOf g od r k, odim := od }

/-- **The substitution into a signature with more in front**: the parameters `pp`, the buffers `pb` and the
outputs `po` in front of those of `S`. A parameter is itself and a buffer is itself, at its new position. The
signatures of a work-group program and of the bodies of a store kernel are of this form (`wsig`, `usig`,
`ssig`), and so is a signature with the buffers of an assembled program in front of the buffers of a pattern
(`AccessPattern.lift`). `Subst.Lemmas.agree_front` is its agreement. -/
def Subst.front (S : Sig) (pp pb po : List Ty) (Δ : List Ty) :
    Subst S { params := pp ++ S.params, bufs := pb ++ S.bufs, outs := po ++ S.outs } Δ where
  param v := .param (Var.inr pp v)
  buf b := Var.inr pb b
  out o := Var.inr po o

end NumLean.KernelLang
