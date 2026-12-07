/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog

/-!
# The semantics on machine integers

The integers of the kernel language are the mathematical integers. A backend computes with machine integers of
32 or 64 bits. This file is what it computes:

* `IntW` (`i32`, `i64`): the machine integer a kernel is run with; `IntW.lo`, `IntW.hi` its least and greatest
  value, `IntW.limit` the magnitudes it holds, `IntW.ofMag` the narrowest width for a bound of the magnitudes,
  and `IntW.wrap` two's complement wrap-around to the width;
* `Expr.evalW nrm`, `Stmt.evalW nrm`, `Stmt.writesW nrm`: the semantics of `IR/Eval.lean` on a machine whose
  integers are normalised by `nrm : Int → Int` after every integer operation;
* `Prog.evalW nrm`, `Kernel.evalGroupW nrm`, `Kernel.storesW nrm`: the semantics of `IR/Prog.lean` on that
  machine.

With `nrm = IntW.wrap w` this is the kernel on integers of the width `w`:

* an `int` parameter, the position of the group (`gid`, `gaxis`), a buffer size, an extent and an integer literal
  arrive as machine integers: `nrm` of them;
* `+ - *` and unary `-` wrap: `nrm` of the exact result; `/` and `%` are `nrm` of `Int.tdiv`/`Int.tmod`; `min`,
  `max`, the comparisons and `select` act on the machine values;
* a load compares the machine index with the machine size (`BufView.readW`); a vector load computes its scalar
  positions `n * i + k` on the machine;
* a loop runs from the machine `lo` to the machine `hi`, and its variable is a machine integer; so is the
  counter of a loop of the group;
* the result of a primitive is the primitive's (`Prim.spec`) of the machine values of the arguments.

Everything else is `eval`. A store is issued with its machine index; whether the index is inside the output is
decided as in the semantics, where the stores take effect.

The theorems: `IntW.Lemmas.wrap_eq` in `Machine/IntLemmas.lean`; that this semantics is the semantics on `Int`
for a launch that the bound of the kernel accepts, `Kernel.Lemmas.evalGroupW_eq_evalGroup`, in
`Machine/BoundLemmas.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The machine integer a kernel is run with. -/
inductive IntW where
  | i32
  | i64
  deriving DecidableEq, Repr

namespace IntW

/-- The least machine integer. -/
def lo : IntW → Int
  | .i32 => -(2 ^ 31)
  | .i64 => -(2 ^ 63)

/-- The greatest machine integer. -/
def hi : IntW → Int
  | .i32 => 2 ^ 31 - 1
  | .i64 => 2 ^ 63 - 1

/-- Two's complement: the representative in `[lo, hi]` modulo `2^32` or `2^64`. -/
def wrap : IntW → Int → Int
  | .i32, x => Int.bmod x (2 ^ 32)
  | .i64, x => Int.bmod x (2 ^ 64)

/-- The magnitudes a width holds: below `2^31` for `i32`, below `2^63` for `i64`. -/
def limit : IntW → Nat
  | .i32 => 2 ^ 31
  | .i64 => 2 ^ 63

/-- **The narrowest width for the magnitude bound `m`**: `i32` when `m < 2 ^ 31`, `i64` when `m < 2 ^ 63`, else
none (`IntW.Lemmas.lt_limit_of_ofMag`). -/
def ofMag (m : Nat) : Option IntW :=
  if m < 2 ^ 31 then some .i32 else if m < 2 ^ 63 then some .i64 else none

end IntW

/-- A load on the machine: the index against the machine size. -/
@[nospecialize] def BufView.readW {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [Zero R]
    {τ : Ty} (nrm : Int → Int) (b : BufView R τ) (i : Int) : τ.denote R :=
  if 0 ≤ i ∧ i < nrm b.size then b.get i.toNat else τ.zero

section

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} (nrm : Int → Int)

/-- The value of an expression on the machine: `Expr.eval` with every integer normalised by `nrm`. -/
@[nospecialize] def Expr.evalW {Γ : List Ty} (c : Ctx R S) (ρ : Env R Γ) : {τ : Ty} → Expr S Γ τ → τ.denote R
  | _, .var v => ρ.get v
  | .int, .param v => nrm (c.params.get v)
  | _, .param v => c.params.get v
  | _, .gid => nrm (c.gid : Int)
  | _, .len b => nrm ((c.bufs.get b).size : Int)
  | _, .dim b k => nrm (((c.bufs.get b).dims.getD k 1 : Nat) : Int)
  | _, .odim k => nrm ((c.odims.getD k 1 : Nat) : Int)
  | _, .gaxis r k => nrm ((axisIndex c.odims c.gid r k : Nat) : Int)
  | _, .load b i => (c.bufs.get b).readW nrm (i.evalW c ρ)
  | _, .loadv b n i =>
    SmallTensor.ofFlat fun k => (c.bufs.get b).readW nrm (nrm (nrm ((n : Int) * i.evalW c ρ) + (k.val : Int)))
  | _, .litInt n => nrm n
  | _, .litNat n => litNatVal n
  | _, .litSci m s e => litSciVal m s e
  | _, .litBool b => b
  | _, .runa op a => op.eval (a.evalW c ρ)
  | _, .rbin op a b => op.eval (a.evalW c ρ) (b.evalW c ρ)
  | _, .ineg a => nrm (-(a.evalW c ρ))
  | _, .ibin op a b => nrm (op.eval (a.evalW c ρ) (b.evalW c ρ))
  | _, .rcmp op a b => op.evalReal (a.evalW c ρ) (b.evalW c ρ)
  | _, .icmp op a b => op.evalInt (a.evalW c ρ) (b.evalW c ρ)
  | _, .not a => !(a.evalW c ρ)
  | _, .and a b => (a.evalW c ρ) && (b.evalW c ρ)
  | _, .or a b => (a.evalW c ρ) || (b.evalW c ρ)
  | _, .select k a b => bif k.evalW c ρ then a.evalW c ρ else b.evalW c ρ
  | _, .toReal a => intToReal (a.evalW c ρ)
  | _, .vofFn f => SmallTensor.ofFlat fun j => (f j).evalW c ρ
  | _, .vconst a => SmallTensor.const (a.evalW c ρ)
  | _, .vuna op a => vmap op.eval (a.evalW c ρ)
  | _, .vbin op a b => vzip op.eval (a.evalW c ρ) (b.evalW c ρ)
  | _, .comp a k => vcomp (a.evalW c ρ) (k.evalW c ρ)
  | _, .dot a b => vdot (a.evalW c ρ) (b.evalW c ρ)
  | _, .call f xs => f.spec (Env.ofFn _ fun i => (xs i).evalW c ρ)

/-- The locals after a statement on the machine: `Stmt.eval` with the integers of the machine. -/
@[nospecialize] def Stmt.evalW (c : Ctx R S) : {Γ : List Ty} → Stmt S Γ → Env R Γ → Env R Γ
  | _, .skip, ρ => ρ
  | _, .seq a b, ρ => b.evalW c (a.evalW c ρ)
  | _, .assign v e, ρ => ρ.set v (e.evalW nrm c ρ)
  | _, .setComp v k e, ρ => ρ.set v (vset (ρ.get v) (k.evalW nrm c ρ) (e.evalW nrm c ρ))
  | _, .letMut e rest, ρ => (rest.evalW c (e.evalW nrm c ρ, ρ)).2
  | _, .ite k t e, ρ => bif k.evalW nrm c ρ then t.evalW c ρ else e.evalW c ρ
  | _, .forRange lo hi body, ρ =>
    let l : Int := lo.evalW nrm c ρ
    let h : Int := hi.evalW nrm c ρ
    forLoop l (h - l).toNat (fun i ρ => (body.evalW c (nrm i, ρ)).2) ρ
  | _, .store _ _ _, ρ => ρ

/-- The stores a statement issues on the machine: `Stmt.writes` with the integers of the machine. -/
@[nospecialize] def Stmt.writesW (c : Ctx R S) : {Γ : List Ty} → Stmt S Γ → Env R Γ → List (Write R S.outs)
  | _, .skip, _ => []
  | _, .seq a b, ρ => a.writesW c ρ ++ b.writesW c (a.evalW nrm c ρ)
  | _, .assign _ _, _ => []
  | _, .setComp _ _ _, _ => []
  | _, .letMut e rest, ρ => rest.writesW c (e.evalW nrm c ρ, ρ)
  | _, .ite k t e, ρ => bif k.evalW nrm c ρ then t.writesW c ρ else e.writesW c ρ
  | _, .forRange lo hi body, ρ =>
    let l : Int := lo.evalW nrm c ρ
    let h : Int := hi.evalW nrm c ρ
    (forLoop l (h - l).toNat
      (fun i (st : Env R _ × List (Write R S.outs)) =>
        ((body.evalW nrm c (nrm i, st.1)).2, st.2 ++ body.writesW c (nrm i, st.1)))
      (ρ, [])).2
  | _, .store b i e, ρ => [{ target := b, idx := i.evalW nrm c ρ, val := e.evalW nrm c ρ }]

variable {shared : List Ty}

/-- **The synchronised statements on the machine**, for the group `g` of a grid of `gdims` groups: `Prog.eval`
in which the code of a step is `Stmt.evalW` and `Stmt.writesW`, an initialiser `Expr.evalW`, the bounds of a loop
of the group `Expr.evalW` and its counter a machine integer. -/
@[nospecialize] def Prog.evalW (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs)
    (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs groupSize Γ →
      GroupState R shared S.outs groupSize Γ
  | _, _, .skip, _, st => st
  | _, _, .seq a b, δ, st => b.evalW groupSize gdims params bufs g δ (a.evalW groupSize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    let ws := Vector.ofFn fun lid : Fin groupSize => s.writesW nrm (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid]
    { sh := ((List.finRange groupSize).foldl (fun sh lid => Write.applyShared sh ws[lid]) st.sh).freeze
      pv := Vector.ofFn fun lid : Fin groupSize => s.evalW nrm (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid]
      out := st.out ++ (List.finRange groupSize).flatMap fun lid => Write.toOuts ws[lid] }
  | _, _, .letMut e rest, δ, st =>
    let pv := Vector.ofFn fun lid : Fin groupSize =>
      (e.evalW nrm (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid])
    let st' := rest.evalW groupSize gdims params bufs g δ { st with pv := pv }
    { st' with pv := st'.pv.map (·.2) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.evalW nrm (uniformCtx gdims params bufs g δ) ()
    let h : Int := hi.evalW nrm (uniformCtx gdims params bufs g δ) ()
    forLoop l (h - l).toNat (fun i st => body.evalW groupSize gdims params bufs g (nrm i, δ) st) st

/-- **The stores of the group `g`** of a grid of `gdims` groups to the outputs, on the machine. -/
@[nospecialize] def Kernel.evalGroupW (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (g : Nat) : List (Write R k.sig.outs) :=
  (k.body.evalW nrm k.groupSize gdims params bufs g () k.initState).out

/-- The stores of a launch over a grid of `gdims` groups on the machine, in the sequential order: by group
(row-major), then as `evalGroupW`. -/
@[nospecialize] def Kernel.storesW (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) : List (Write R k.sig.outs) :=
  (List.range (axesSize gdims)).flatMap fun g => k.evalGroupW nrm params bufs gdims g

end

end NumLean.KernelLang
