/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog

/-!
# How much work a work item of a kernel does: a count of the operations of its tree

`Kernel.opCount k` is the number of operations of one group of the kernel `k`, read off its tree: one for an arithmetic
operation on reals, for a load of a scalar from a buffer and for a store, `10` for an elementary function and for a call
of a primitive, the number of components times that for small arrays, nothing for the integers of the indices. A loop
whose ends are literals counts as often as it runs; another loop counts once, since its length is known at a launch only.

It is a guess for the speed only: the host decides by it how many threads a launch is worth (`Host.Jit.launchTeam`). No
value depends on it, and there are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {S : Sig}

/-- The operations of an elementary function, and of a call of a primitive. -/
def Expr.callCount : Nat := 10

/-- The operations of a function of one real. -/
def RUn.opCount : RUn → Nat
  | .neg | .abs | .sqrt => 1
  | _ => Expr.callCount

/-- The value of an integer literal. -/
def Expr.literal? {Γ : List Ty} {τ : Ty} : Expr S Γ τ → Option Int
  | .litInt n => some n
  | _ => none

/-- How often a loop from `lo` to `hi` counts. -/
def Expr.tripCount {Γ : List Ty} (lo hi : Expr S Γ .int) : Nat :=
  match lo.literal?, hi.literal? with
  | some a, some b => (b - a).toNat
  | _, _ => 1

/-- The operations of an expression. -/
def Expr.opCount {Γ : List Ty} : {τ : Ty} → Expr S Γ τ → Nat
  | _, .var _ | _, .param _ | _, .gid | _, .len _ | _, .litInt _ | _, .litNat _ | _, .litSci _ _ _
  | _, .litBool _ | _, .dim _ _ | _, .odim _ | _, .gaxis _ _ => 0
  | τ, .load _ i => τ.width + i.opCount
  | _, .loadv _ n i => n + i.opCount
  | _, .runa op a => op.opCount + a.opCount
  | _, .ineg a | _, .not a | _, .toReal a | _, .vconst a => a.opCount
  | .arr s, .vuna op a => s.numel * op.opCount + a.opCount
  | _, .rbin _ a b | _, .rcmp _ a b => 1 + a.opCount + b.opCount
  | _, .ibin _ a b | _, .icmp _ a b | _, .and a b | _, .or a b => a.opCount + b.opCount
  | .arr s, .vbin _ a b => s.numel + a.opCount + b.opCount
  | _, .dot (s := s) a b => 2 * s.numel + a.opCount + b.opCount
  | _, .comp a k => a.opCount + k.opCount
  | _, .select c a b => c.opCount + a.opCount + b.opCount
  | _, .vofFn f => ((List.finRange _).map fun j => (f j).opCount).sum
  | _, .call _ xs => callCount + ((List.finRange _).map fun j => (xs j).opCount).sum

/-- The operations of a statement. -/
def Stmt.opCount : {Γ : List Ty} → Stmt S Γ → Nat
  | _, .skip => 0
  | _, .seq a b => a.opCount + b.opCount
  | _, .assign _ e => e.opCount
  | _, .setComp _ k e => k.opCount + e.opCount
  | _, .letMut e rest => e.opCount + rest.opCount
  | _, .ite c t e => c.opCount + max t.opCount e.opCount
  | _, .forRange lo hi body => lo.opCount + hi.opCount + lo.tripCount hi * body.opCount
  | _, .store (τ := τ) _ i e => τ.width + i.opCount + e.opCount

/-- The operations of a work-group program, for one work item. -/
def Prog.opCount {shared : List Ty} : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Nat
  | _, _, .skip => 0
  | _, _, .seq a b => a.opCount + b.opCount
  | _, _, .step s => s.opCount
  | _, _, .letMut e rest => e.opCount + rest.opCount
  | _, _, .forRange lo hi body => lo.opCount + hi.opCount + lo.tripCount hi * body.opCount

/-- **The operations of one group of a kernel** (see the module documentation). -/
def Kernel.opCount (k : Kernel) : Nat := k.groupSize * k.body.opCount

end NumLean.KernelLang
