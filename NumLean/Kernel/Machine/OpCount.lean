/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.Machine.Poly

/-!
# How much work a launch of a kernel does: a count of the operations of its tree

`Kernel.work k` is the number of operations of one group of the kernel `k`, read off its tree: one for an arithmetic
operation on reals, for a load of a scalar from a buffer and for a store, `2` for a fused multiply-add, `10` for an elementary function and for a call
of a primitive, the number of components times that for small arrays, nothing for the integers of the indices. It is an expression
(`Work`) in the numbers of a launch (`Bound.Atom`, `Machine/Poly.lean`): a loop counts as often as it runs when its end is made of
literals, `int` parameters and extents (`Expr.size?`); a loop whose length depends on the data or on the work item counts once.

**An entry counts at least `Work.entryOps`**, the operations of an entry of `y := a x + y`: a work item, and an iteration of a loop
whose ends are not both literals. The time of a launch that does little per entry is that of its memory, so a copy or a scaling of `n`
entries is worth as many threads as an update of `n` entries. The loops between literals (the rows and columns of a tile) are
the arithmetic of one entry and count as they are.

It is a guess for the speed only: the host decides by its value at a launch how many threads the launch is worth
(`Host.Jit.launchTeam`). No value depends on it, and there are no theorems.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {S : Sig}

/-! ### Expressions in the numbers of a launch -/

/-- An expression in the numbers of a launch. -/
inductive Work where
  | lit (n : Nat)
  | atom (a : Bound.Atom)
  | add (a b : Work)
  | mul (a b : Work)
  /-- The quotient by a literal that is not zero. -/
  | div (a : Work) (c : Nat)
  deriving Repr, DecidableEq

namespace Work

/-- The sum, literals added. -/
def plus : Work → Work → Work
  | .lit 0, b => b
  | a, .lit 0 => a
  | .lit a, .lit b => .lit (a + b)
  | .add a (.lit b), .lit c => .add a (.lit (b + c))
  | .lit a, b => .add b (.lit a)
  | a, b => .add a b

/-- The product, literals multiplied. -/
def times : Work → Work → Work
  | .lit 0, _ | _, .lit 0 => .lit 0
  | .lit 1, b => b
  | a, .lit 1 => a
  | .lit a, .lit b => .lit (a * b)
  | a, b => .mul a b

/-- The quotient by a literal. -/
def quot : Work → Nat → Work
  | a, 0 | a, 1 => a
  | .lit a, c => .lit (a / c)
  | a, c => .div a c

/-- The sum of a list. -/
def sum (l : List Work) : Work := l.foldl plus (.lit 0)

/-- **The operations of an entry of `y := a x + y`**: two loads, two operations, a store. The unit in which the host compares the
work of a launch with the entries of an element-wise call (`Host.Jit.launchTeam`, `Host.teamWorth`), and the least that an entry
of any kernel counts. -/
def entryOps : Nat := 5

/-- What an entry of `w` operations counts: at least `entryOps`. An expression that is not a literal has a loop, and is left as
it is: the iterations of the loop count that much already, unless there are none at a launch. -/
def entry : Work → Work
  | .lit n => .lit (max n entryOps)
  | w => w

end Work

/-! ### The count -/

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

/-- **About how large an index expression is**, in the numbers of a launch; `ρ` the same of the locals, by position, `np` and `nb` the
numbers of parameters and buffers of the code that stand before those of the kernel (`stepSig`, `uniformSig`). An index of the work
item, a counter of a loop too, counts as `0`, what is subtracted is left out, and of two alternatives the first one counts. -/
def Expr.size? {Γ : List Ty} (np nb : Nat) (ρ : List (Option Work)) : {τ : Ty} → Expr S Γ τ → Option Work
  | _, .litInt n => some (.lit n.toNat)
  | _, .var v => ρ.getD v.idx none
  | .int, .param v => some (if v.idx < np then .lit 0 else .atom (.param (v.idx - np)))
  | _, .gid | _, .gaxis _ _ => some (.lit 0)
  | _, .len b => if b.idx < nb then none else some (.atom (.size (b.idx - nb)))
  | _, .dim b a => if b.idx < nb then none else some (.atom (.dim (b.idx - nb) a))
  | _, .odim a => some (.atom (.gdim a))
  | _, .ibin .add a b => do return (← a.size? np nb ρ).plus (← b.size? np nb ρ)
  | _, .ibin .sub a _ => a.size? np nb ρ
  | _, .ibin .mul a b => do return (← a.size? np nb ρ).times (← b.size? np nb ρ)
  | _, .ibin .div a b => do return (← a.size? np nb ρ).quot (← b.literal?).toNat
  | _, .ibin .min a b => if b.literal?.isSome then b.size? np nb ρ else a.size? np nb ρ
  | _, .ibin .max a _ => a.size? np nb ρ
  | .int, .select _ a _ => a.size? np nb ρ
  | _, _ => none

/-- How often a loop from `lo` to `hi` counts. -/
def Expr.tripCount {Γ : List Ty} (np nb : Nat) (ρ : List (Option Work)) (lo hi : Expr S Γ .int) : Work :=
  match lo.literal?, hi.literal? with
  | some a, some b => .lit (b - a).toNat
  | _, _ => match hi.size? np nb ρ with
    | none | some (.lit 0) => .lit 1
    | some w => w

/-- The work of a loop from `lo` to `hi` whose body is the work `w`: an iteration is an entry (`Work.entry`) unless both ends are
literals. -/
def Expr.loopWork {Γ : List Ty} (np nb : Nat) (ρ : List (Option Work)) (lo hi : Expr S Γ .int) (w : Work) : Work :=
  (Expr.tripCount np nb ρ lo hi).times (if lo.literal?.isSome && hi.literal?.isSome then w else w.entry)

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
  | _, .call f xs => (if f.name == "fma" then 2 else callCount) + ((List.finRange _).map fun j => (xs j).opCount).sum

/-- The operations of a statement, and the sizes of the locals after it; `ρ` those before it, `np`, `nb` as in `Expr.size?`. -/
def Stmt.work (np nb : Nat) : {Γ : List Ty} → List (Option Work) → Stmt S Γ → Work × List (Option Work)
  | _, ρ, .skip => (.lit 0, ρ)
  | _, ρ, .seq a b =>
    let (wa, ρ) := a.work np nb ρ
    let (wb, ρ) := b.work np nb ρ
    (wa.plus wb, ρ)
  | _, ρ, .assign v e => (.lit e.opCount, ρ.set v.idx (e.size? np nb ρ))
  | _, ρ, .setComp _ k e => (.lit (k.opCount + e.opCount), ρ)
  | _, ρ, .letMut e rest =>
    let (w, ρ') := rest.work np nb (e.size? np nb ρ :: ρ)
    (w.plus (.lit e.opCount), ρ'.tail)
  | _, ρ, .ite c t e =>
    let (wt, ρt) := t.work np nb ρ
    ((wt.plus (e.work np nb ρ).1).plus (.lit c.opCount), ρt)
  | _, ρ, .forRange lo hi body =>
    let (w, ρ') := body.work np nb (none :: ρ)
    ((Expr.loopWork np nb ρ lo hi w).plus (.lit (lo.opCount + hi.opCount)), ρ'.tail)
  | _, ρ, .store (τ := τ) _ i e => (.lit (τ.width + i.opCount + e.opCount), ρ)

/-- The operations of a work-group program, for one work item, as `Stmt.work`. -/
def Prog.work {shared : List Ty} : {d : Nat} → {Γ : List Ty} → List (Option Work) → Prog S shared d Γ →
    Work × List (Option Work)
  | _, _, ρ, .skip => (.lit 0, ρ)
  | _, _, ρ, .seq a b =>
    let (wa, ρ) := a.work ρ
    let (wb, ρ) := b.work ρ
    (wa.plus wb, ρ)
  | d, _, ρ, .step s => s.work (d + 1) shared.length ρ
  | d, _, ρ, .letMut e rest =>
    let (w, ρ') := rest.work (e.size? (d + 1) shared.length ρ :: ρ)
    (w.plus (.lit e.opCount), ρ'.tail)
  | d, _, ρ, .forRange lo hi body =>
    let (w, ρ') := body.work (none :: ρ)
    ((Expr.loopWork d 0 [] lo hi w).plus (.lit (lo.opCount + hi.opCount)), ρ'.tail)

/-- **The operations of one group of a kernel** (see the module documentation). -/
def Kernel.work (k : Kernel) : Work := (Work.lit k.groupSize).times (k.body.work []).1.entry

end NumLean.KernelLang
