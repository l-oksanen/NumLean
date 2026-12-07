/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Basic

/-!
# What a tree reads and calls

Lists read off the tree of an expression, a statement or a body; a backend builds the argument list of a kernel
from them and decides whether it has text for it.

* `dimUses`: the axis extents it reads, of a buffer or of the launch;
* `userPrims`: the primitives it calls that no backend prints;
* `axisRanks`: the launch axes it reads its position on;
* `Expr.loadBufs`, `Stmt.loadBufs`, `Stmt.storesTo`: the buffers it loads from and stores to;
* `Stmt.noAssign`: whether it assigns no local declared outside it.

There are no theorems here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### The axis extents a kernel reads

`dim b k` and `odim k` are kernel arguments, one per pair that occurs: a backend passes exactly these. -/

/-- The extents an expression reads: `(some b, k)` for axis `k` of the buffer number `b`, `(none, k)` for axis `k`
of the launch. -/
def Expr.dimUses {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List (Option Nat × Nat)
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ => []
  | _, .dim b k => [(some b.idx, k)]
  | _, .odim k => [(none, k)]
  -- the index along an axis is found from the extents of all the axes of the launch
  | _, .gaxis r _ => (List.range r).map fun l => (none, l)
  | _, .load _ i => i.dimUses
  | _, .loadv _ _ i => i.dimUses
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.dimUses
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.dimUses ++ b.dimUses
  | _, .comp a k => a.dimUses ++ k.dimUses
  | _, .select c a b => c.dimUses ++ a.dimUses ++ b.dimUses
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).dimUses
  -- a backend computes the implementation of a library call, and the arguments of a primitive
  | _, .call _ xs => (List.finRange _).flatMap fun j => (xs j).dimUses

/-- The extents a statement reads, as `Expr.dimUses`. -/
def Stmt.dimUses {S : Sig} : {Γ : List Ty} → Stmt S Γ → List (Option Nat × Nat)
  | _, .skip => []
  | _, .seq a b => a.dimUses ++ b.dimUses
  | _, .assign _ e => e.dimUses
  | _, .setComp _ k e => k.dimUses ++ e.dimUses
  | _, .letMut e rest => e.dimUses ++ rest.dimUses
  | _, .ite c t e => c.dimUses ++ t.dimUses ++ e.dimUses
  | _, .forRange lo hi body => lo.dimUses ++ hi.dimUses ++ body.dimUses
  | _, .store _ i e => i.dimUses ++ e.dimUses

/-- The extents a body reads, as `Expr.dimUses`. -/
def Body.dimUses {S : Sig} : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → List (Option Nat × Nat)
  | _, _, .ret e => e.dimUses
  | _, _, .letMut e rest => e.dimUses ++ rest.dimUses
  | _, _, .seq s rest => s.dimUses ++ rest.dimUses

/-! ### The primitives a kernel calls that no backend prints -/

/-- The names of the primitives that an expression calls and that are not of NumLean's library (`Prim.isLib`). -/
def Expr.userPrims {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List String
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ => []
  | _, .load _ i => i.userPrims
  | _, .loadv _ _ i => i.userPrims
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.userPrims
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.userPrims ++ b.userPrims
  | _, .comp a k => a.userPrims ++ k.userPrims
  | _, .select c a b => c.userPrims ++ a.userPrims ++ b.userPrims
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).userPrims
  | _, .call f xs => (if f.isLib then [] else [f.name]) ++ (List.finRange _).flatMap fun j => (xs j).userPrims

/-- The names of the primitives that a statement calls and that are not of NumLean's library. -/
def Stmt.userPrims {S : Sig} : {Γ : List Ty} → Stmt S Γ → List String
  | _, .skip => []
  | _, .seq a b => a.userPrims ++ b.userPrims
  | _, .assign _ e => e.userPrims
  | _, .setComp _ k e => k.userPrims ++ e.userPrims
  | _, .letMut e rest => e.userPrims ++ rest.userPrims
  | _, .ite c t e => c.userPrims ++ t.userPrims ++ e.userPrims
  | _, .forRange lo hi body => lo.userPrims ++ hi.userPrims ++ body.userPrims
  | _, .store _ i e => i.userPrims ++ e.userPrims

/-- The names of the primitives that a body calls and that are not of NumLean's library. -/
def Body.userPrims {S : Sig} : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → List String
  | _, _, .ret e => e.userPrims
  | _, _, .letMut e rest => e.userPrims ++ rest.userPrims
  | _, _, .seq s rest => s.userPrims ++ rest.userPrims

/-! ### The launch axes a kernel reads its position on -/

/-- The numbers of axes `r` of the indices `gaxis r k` that an expression reads. -/
def Expr.axisRanks {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List Nat
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ => []
  | _, .gaxis r _ => [r]
  | _, .load _ i => i.axisRanks
  | _, .loadv _ _ i => i.axisRanks
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.axisRanks
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.axisRanks ++ b.axisRanks
  | _, .comp a k => a.axisRanks ++ k.axisRanks
  | _, .select c a b => c.axisRanks ++ a.axisRanks ++ b.axisRanks
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).axisRanks
  | _, .call _ xs => (List.finRange _).flatMap fun j => (xs j).axisRanks

/-- The numbers of axes `r` of the indices `gaxis r k` that a statement reads. -/
def Stmt.axisRanks {S : Sig} : {Γ : List Ty} → Stmt S Γ → List Nat
  | _, .skip => []
  | _, .seq a b => a.axisRanks ++ b.axisRanks
  | _, .assign _ e => e.axisRanks
  | _, .setComp _ k e => k.axisRanks ++ e.axisRanks
  | _, .letMut e rest => e.axisRanks ++ rest.axisRanks
  | _, .ite c t e => c.axisRanks ++ t.axisRanks ++ e.axisRanks
  | _, .forRange lo hi body => lo.axisRanks ++ hi.axisRanks ++ body.axisRanks
  | _, .store _ i e => i.axisRanks ++ e.axisRanks

/-- The numbers of axes `r` of the indices `gaxis r k` that a body reads. -/
def Body.axisRanks {S : Sig} : {Γ : List Ty} → {τ : Ty} → Body S Γ τ → List Nat
  | _, _, .ret e => e.axisRanks
  | _, _, .letMut e rest => e.axisRanks ++ rest.axisRanks
  | _, _, .seq s rest => s.axisRanks ++ rest.axisRanks

/-! ### The buffers a statement reads and stores to -/

/-- The readable buffers (by position) whose elements an expression loads. -/
def Expr.loadBufs {S : Sig} {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → List Nat
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ => []
  | _, .load b i => b.idx :: i.loadBufs
  | _, .loadv b _ i => b.idx :: i.loadBufs
  | _, .runa _ a | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a | _, .vuna _ a => a.loadBufs
  | _, .rbin _ a b | _, .ibin _ a b | _, .rcmp _ a b | _, .icmp _ a b | _, .and a b | _, .or a b
  | _, .vbin _ a b | _, .dot a b => a.loadBufs ++ b.loadBufs
  | _, .comp a k => a.loadBufs ++ k.loadBufs
  | _, .select c a b => c.loadBufs ++ a.loadBufs ++ b.loadBufs
  | _, .vofFn f => (List.finRange _).flatMap fun j => (f j).loadBufs
  | _, .call _ xs => (List.finRange _).flatMap fun j => (xs j).loadBufs

/-- The readable buffers (by position) a statement loads from. -/
def Stmt.loadBufs {S : Sig} : {Γ : List Ty} → Stmt S Γ → List Nat
  | _, .skip => []
  | _, .seq a b => a.loadBufs ++ b.loadBufs
  | _, .assign _ e => e.loadBufs
  | _, .setComp _ k e => k.loadBufs ++ e.loadBufs
  | _, .letMut e rest => e.loadBufs ++ rest.loadBufs
  | _, .ite c t e => c.loadBufs ++ t.loadBufs ++ e.loadBufs
  | _, .forRange lo hi body => lo.loadBufs ++ hi.loadBufs ++ body.loadBufs
  | _, .store _ i e => i.loadBufs ++ e.loadBufs

/-- The writable buffers (by position) a statement stores to. -/
def Stmt.storesTo {S : Sig} : {Γ : List Ty} → Stmt S Γ → List Nat
  | _, .skip | _, .assign _ _ | _, .setComp _ _ _ => []
  | _, .seq a b => a.storesTo ++ b.storesTo
  | _, .letMut _ rest => rest.storesTo
  | _, .ite _ t e => t.storesTo ++ e.storesTo
  | _, .forRange _ _ body => body.storesTo
  | _, .store b _ _ => [b.idx]

/-- The statement assigns to no local that is declared outside it: it only declares locals, stores and branches.
Such a statement leaves the locals as they are (`Stmt.Lemmas.eval_of_noAssign`). -/
def Stmt.noAssign {S : Sig} : {Γ : List Ty} → Stmt S Γ → Bool
  | _, .skip | _, .store _ _ _ => true
  | _, .assign _ _ | _, .setComp _ _ _ => false
  | _, .seq a b => a.noAssign && b.noAssign
  | _, .letMut _ rest => rest.noAssign
  | _, .ite _ t e => t.noAssign && e.noAssign
  | _, .forRange _ _ body => body.noAssign

end NumLean.KernelLang
