/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.IR.Index
public import NumLean.Kernel.IR.Subst
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.Launch

/-!
# Store kernels: work items that store to computed locations

A `StoreKernel out P` lets the work item `gid` perform a list of **stores** `out[dest] := value` into an output
that starts from given contents. It is given by three bodies, the number of slots of a work item and the
destination and the value of a slot, and, when `P = some τ`, a fourth one, the **prelude** `pre`: a value of the
type `τ` that the work item computes once, before its slots, and that the value of every slot sees.

```
cnt := count;  [t := pre;]  for s in [0 : cnt] do  out[dest s] := val s (dest s) [t]
```

The element type `out` is a real (`StoreKernel` is `StoreKernel .real none`) or a small array of reals
(`real[n]`, `arr s`). An output is a flat buffer of scalars: the element `d` of an output of elements of `w`
scalars (`w = out.outWidth`) is the scalars `w d, …, w d + w - 1`, and a store of a small array is the stores of
its components (`Write.scalarsAt`).

**Why a prelude.** The slots of a work item are a loop of the generated code. A load whose location does not depend
on the slot (the entry `x[i]` of the row `i` of a rank-one update) is, inside that loop, a load at a fixed address
next to a store through another pointer: a C compiler then vectorises the loop only under the test that the
buffers do not overlap, and an update in place fails that test, because the buffer it reads is the buffer it
stores into. A value in a local before the loop has no such load.

This is a way to *write* and to *specify* a kernel; what runs is its `Kernel`:

* `StoreKernel.countAt`, `preAt`, `destAt`, `valAt`: what a work item and a slot compute, in every model;
* `StoreKernel.slotStores`, `stores`, `evalSeq`: **the specification**, the stores of scalars of the work items
  `0, 1, …` in this order, each work item's slots in order, the scalars of a value in order. A store whose
  destination is outside the output does nothing;
* `StoreKernel.Independent`: no two stores of scalars inside the output have the same destination. It is the
  proposition a launch demands; a kernel whose destinations are given by a formula proves it from the formula
  (`StoreKernel.Lemmas.independent_of_inj`, `Run/StoreKernelLemmas.lean`);
* `StoreKernel.InPlaceW`, `InPlace`: **the launch may store into its input buffer `j`** of elements of `w`
  scalars (`InPlace`: of reals): the count, the prelude and the destination load no element of which a scalar is
  stored to, and the value of a slot loads such an element only at the slot's own scalars;
* `StoreKernel.toKernel`: **the kernel of a store kernel**, a work-group of one work item with the one step
  above. `Run/Internal/StoreKernel.lean` proves that its launch issues exactly `StoreKernel.stores`, so a backend,
  an analysis and a printer know `Kernel` only.

The bodies are ordinary `Body`s: `count`, `dest` and `pre` over the signature `ssig S`, whose first two `int`
parameters are the slot and the destination; `val` over `vsig S P`, the same with the prelude after them. The
launch has axes (`Grid`): the work item `gid` is the row-major position on them, and the bodies read its index
along an axis by `Expr.gaxis`.

The launches are in `Run/StoreKernel/Run.lean`; the theorems in `Run/StoreKernelLemmas.lean`, proved in
`Run/Internal/StoreKernel.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### The kernel shape -/

/-- The signature of the bodies `count`, `dest` and `pre` of a store kernel: the slot and the destination, then
the kernel's parameters; the kernel's buffers. -/
@[reducible] def ssig (S : Sig) : Sig := { params := .int :: .int :: S.params, bufs := S.bufs }

/-- The types `Γ` behind the prelude `P`: `Γ`, or `τ :: Γ`. It is reducible and a recursor, so that it reduces
whenever `P` is known. -/
@[reducible] def withPre (P : Option Ty) (Γ : List Ty) : List Ty := Option.rec Γ (fun τ => τ :: Γ) P

/-- The signature of the value body of a store kernel with the prelude `P`: the slot, the destination and the
prelude (if any), then the kernel's parameters; the kernel's buffers. For `P = none` it is `ssig S`. -/
@[reducible] def vsig (S : Sig) (P : Option Ty) : Sig :=
  { params := .int :: .int :: withPre P S.params, bufs := S.bufs }

/-- The prelude of a store kernel: nothing, or a body of the type `τ` over `ssig S`. -/
@[reducible] def PreBody (S : Sig) (P : Option Ty) : Type 2 :=
  Option.rec (motive := fun _ => Type 2) PUnit (fun τ => Body (ssig S) [] τ) P

/-- **A store kernel with an output of elements of the type `out`** (a real, a small array of reals) **and the
prelude `P`**. The work item `gid` computes the prelude `pre` once (when `P = some τ`), has the slots
`0 … count - 1`, and in the slot `s` stores the value `val` at the element `dest` of the output. The first two
`int` parameters of a body are the slot and the destination: `val` sees both and the prelude, `dest` sees the slot
(the destination is `0`), `count` and `pre` see `0` for both. -/
structure StoreKernel (out : Ty := .real) (P : Option Ty := none) where
  sig : Sig
  count : Body (ssig sig) [] .int
  dest : Body (ssig sig) [] .int
  val : Body (vsig sig P) [] out
  pre : PreBody sig P := by exact ⟨⟩

/-- **The work items of a launch**: all the positions of axes with the extents `dims`, `n` of them. The work item
`i` is the row-major position on the axes (the last axis runs fastest), and a body reads its index along the axis
`k` of `r` by `Expr.gaxis r k`; a device launches over the axes and gives the indices itself. A number of work
items is the launch over one axis (a coercion). The number `n` is a field, so that a launch over the indices of a
shape has `shape.numel` work items by definition, whatever axes it is given on. -/
structure Grid where
  n : Nat
  dims : List Nat
  n_eq : n = axesSize dims

/-- One axis of `n` work items. -/
instance : Coe Nat Grid := ⟨fun n => ⟨n, [n], rfl⟩⟩

/-- The launch over one axis of `n` work items has `n` work items. -/
@[simp] theorem Grid.Lemmas.n_natCast (n : Nat) : ((n : Nat) : Grid).n = n := rfl

/-- The launch over one axis of `n` work items has the one extent `n`. -/
@[simp] theorem Grid.Lemmas.dims_natCast (n : Nat) : ((n : Nat) : Grid).dims = [n] := rfl

/-- All the positions of the axes `dims`. -/
def Grid.ofDims (dims : List Nat) : Grid := ⟨axesSize dims, dims, rfl⟩

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The value of a prelude: nothing, or a value of the type `τ`. -/
@[reducible] def PreVal (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (P : Option Ty) :
    Type :=
  Option.rec (motive := fun _ => Type) Unit (fun τ => τ.denote R) P

/-- The prelude value `t` (if any) in front of the values `ρ`. -/
@[simp] def Env.pre {Γ : List Ty} : (P : Option Ty) → PreVal R P → Env R Γ → Env R (withPre P Γ)
  | none, _, ρ => ρ
  | some _, t, ρ => (t, ρ)

/-- What the work item `i` of the launch `n` sees in the slot `s`: the extents of the axes of the launch are
`n.dims`. -/
def sctx {S : Sig} (params : Env R S.params) (bufs : Bufs R S.bufs) (n : Grid) (i s : Nat) (d : Int) :
    Ctx R (ssig S) :=
  { params := ((s : Int), d, params), bufs := bufs, gid := i, odims := n.dims }

/-- What the value of the slot `s` of the work item `i` of the launch `n` sees: the slot, the destination `d` and
the prelude `t`. -/
def vctx {S : Sig} (params : Env R S.params) (bufs : Bufs R S.bufs) (n : Grid) (i s : Nat) (d : Int)
    (P : Option Ty) (t : PreVal R P) : Ctx R (vsig S P) :=
  { params := ((s : Int), d, Env.pre P t params), bufs := bufs, gid := i, odims := n.dims }

/-- The value of a prelude body in a context. -/
@[simp] def PreBody.eval {S : Sig} : {P : Option Ty} → PreBody S P → Ctx R (ssig S) → PreVal R P
  | none, _, _ => ()
  | some _, b, c => Body.eval c b ()

/-- The loads of a prelude body in a context satisfy `Q` (true for no prelude). -/
@[simp] def PreBody.Loads {S : Sig} (Q : {σ : Ty} → Var S.bufs σ → Int → Prop) :
    {P : Option Ty} → PreBody S P → Ctx R (ssig S) → Prop
  | none, _, _ => True
  | some _, b, c => Body.Loads (S := ssig S) Q c b ()

namespace StoreKernel

variable {out : Ty} {P : Option Ty} (k : StoreKernel out P) (params : Env R k.sig.params)
  (bufs : Bufs R k.sig.bufs) (n : Grid) (m : Nat)

/-- The number of slots of the work item `i`. -/
@[nospecialize] def countAt (i : Nat) : Nat := (k.count.eval (sctx params bufs n i 0 0) ()).toNat

/-- The prelude of the work item `i`. -/
@[nospecialize] def preAt (i : Nat) : PreVal R P := k.pre.eval (sctx params bufs n i 0 0)

/-- The destination of the slot `s` of the work item `i`: an element position of the output. -/
@[nospecialize] def destAt (i s : Nat) : Int := k.dest.eval (sctx params bufs n i s 0) ()

/-- The value of the slot `s` of the work item `i`. -/
@[nospecialize] def valAt (i s : Nat) : out.denote R :=
  k.val.eval (vctx params bufs n i s (k.dest.eval (sctx params bufs n i s 0) ()) P (k.preAt params bufs n i)) ()

/-- **The stores of scalars of the slot `s` of the work item `i`**: the scalar `c` of its value at the scalar
`w * dest + c` of the output, `w = out.outWidth`. -/
@[nospecialize] def slotStores (i s : Nat) : List (Int × R) :=
  (List.range out.outWidth).map fun c : Nat =>
    ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int), out.scalar (k.valAt params bufs n i s) c)

/-- The stores of scalars of a launch in the sequential order: by work item, then by slot, then by scalar. -/
@[nospecialize] def stores : List (Int × R) :=
  (List.range n.n).flatMap fun i => (List.range (k.countAt params bufs n i)).flatMap fun s =>
    k.slotStores params bufs n i s

/-- **The specification of a launch**: the output of `m` scalars after the stores of the work items in order,
from the initial contents. -/
def evalSeq (init : Nat → R) : Nat → R := Stores.run m (k.stores params bufs n) init

/-- The launch is independent: no two stores of scalars inside the output of `m` scalars have the same
destination. This is the proposition that the launches demand. -/
def Independent : Prop := Stores.Independent m (k.stores params bufs n)

/-- **The launch may store into its input buffer number `j`, a buffer of elements of `w` scalars** (an update in
place of an output of `m` scalars). The load of the element `p` of that buffer reads the scalars
`w p, …, w p + w - 1`. For every work item: the number of its slots, its prelude and the destination of a slot
are computed without a load of an element of which a scalar is a destination of a store of the launch
(`FreeLoad`); the value of a slot may load such an element when those scalars are the slot's own, and nowhere
else.

The order of the last arguments differs from that of the proposition of a kernel: here it is
`k.InPlaceW params bufs n m w j` (the size of the output, the width, the buffer), and for a kernel
`Kernel.InPlaceW k params bufs gdims w j m` (the width, the buffer, the size). -/
def InPlaceW (w j : Nat) : Prop :=
  ∀ i, i < n.n →
    k.count.Loads (fun {_} b p => FreeLoad w j m ((k.stores params bufs n).map Prod.fst) b p)
      (sctx params bufs n i 0 0) () ∧
    k.pre.Loads (fun {_} b p => FreeLoad w j m ((k.stores params bufs n).map Prod.fst) b p)
      (sctx params bufs n i 0 0) ∧
    ∀ s, s < k.countAt params bufs n i →
      k.dest.Loads (fun {_} b p => FreeLoad w j m ((k.stores params bufs n).map Prod.fst) b p)
        (sctx params bufs n i s 0) () ∧
      k.val.Loads (fun {_} b p => b.idx = j → ∀ c : Nat, c < w → Stores.InB m ((w : Int) * p + (c : Int)) →
          (w : Int) * p + (c : Int) ∈ (k.stores params bufs n).map Prod.fst →
          (w : Int) * p + (c : Int) ∈ (k.slotStores params bufs n i s).map Prod.fst)
        (vctx params bufs n i s (k.destAt params bufs n i s) P (k.preAt params bufs n i)) ()

/-- **The launch may store into its input buffer number `j`, a buffer of reals**: `InPlaceW` with `w = 1`. This
is the proposition that `StoreKernel.runInPlace` demands, next to independence.

The order of the last arguments differs from that of the proposition of a kernel: here it is
`k.InPlace params bufs n m j` (the size of the output, then the buffer), and for a kernel
`Kernel.InPlace k params bufs gdims j m` (the buffer, then the size). -/
def InPlace (j : Nat) : Prop := k.InPlaceW params bufs n m 1 j

end StoreKernel

end Eval

/-! ### The kernel of a store kernel -/

namespace StoreKernel

variable {out : Ty} {P : Option Ty}

/-- The signature of the kernel of a store kernel: its own, with the one output of elements of the type `out`. -/
@[reducible] def ksig (k : StoreKernel out P) : Sig :=
  { params := k.sig.params, bufs := k.sig.bufs, outs := [out] }

/-- A body of `count`, `dest` or `pre` inside the step of the kernel: the slot and the destination are the
expressions `slot` and `dest` over the locals `Δ` of the step, and the kernel's parameters are behind the local
index. -/
def bodySubst (k : StoreKernel out P) {Δ : List Ty} (slot dest : Expr (stepSig k.ksig [] 0) Δ .int) :
    Subst (ssig k.sig) (stepSig k.ksig [] 0) Δ where
  param := Var.cons (motive := fun τ => Expr (stepSig k.ksig [] 0) Δ τ) slot
    (Var.cons (motive := fun τ => Expr (stepSig k.ksig [] 0) Δ τ) dest fun v => .param (.there v))
  buf b := b
  out o := nomatch o

/-- An expression for the prelude: nothing, or an expression of the type `τ`. -/
@[reducible] def PreExpr (S : Sig) (Δ : List Ty) (P : Option Ty) : Type 2 :=
  Option.rec (motive := fun _ => Type 2) PUnit (fun τ => Expr S Δ τ) P

/-- A function on the variables of `withPre P Γ` from its value at the prelude (if any) and a function on the
variables of `Γ`. -/
def Var.preCons {S : Sig} {Δ Γ : List Ty} : (P : Option Ty) → PreExpr S Δ P →
    ({τ : Ty} → Var Γ τ → Expr S Δ τ) → {τ : Ty} → Var (withPre P Γ) τ → Expr S Δ τ
  | none, _, tail => tail
  | some _, pre, tail => Var.cons (motive := fun τ => Expr S Δ τ) pre tail

/-- The value body inside the step of the kernel: the slot, the destination and the prelude are the expressions
`slot`, `dest` and `pre` over the locals `Δ` of the step. -/
def valSubst (k : StoreKernel out P) {Δ : List Ty} (slot dest : Expr (stepSig k.ksig [] 0) Δ .int)
    (pre : PreExpr (stepSig k.ksig [] 0) Δ P) : Subst (vsig k.sig P) (stepSig k.ksig [] 0) Δ where
  param := Var.cons (motive := fun τ => Expr (stepSig k.ksig [] 0) Δ τ) slot
    (Var.cons (motive := fun τ => Expr (stepSig k.ksig [] 0) Δ τ) dest
      (Var.preCons P pre fun v => .param (.there v)))
  buf b := b
  out o := nomatch o

/-- The local of the prelude (if any) in the statement of a slot, behind the value, the destination and the
slot. -/
def preVar {S : Sig} : (P : Option Ty) → PreExpr S (out :: .int :: .int :: (withPre P [.int])) P
  | none => ⟨⟩
  | some _ => .var (.there (.there (.there .here)))

/-- The local of the number of slots, behind the prelude (if any). -/
def cntVar : (P : Option Ty) → Var (withPre P [.int]) .int
  | none => .here
  | some _ => .there .here

/-- The statement of one slot, with the locals `s` (the slot), `t` (the prelude, if any) and `cnt`: with the
destination `d` and the value `v` as further locals, `d := dest s; v := val s d t; out[d] := v`. -/
def slotStmt (k : StoreKernel out P) : Stmt (stepSig k.ksig [] 0) (.int :: (withPre P [.int])) :=
  .letMut (.litInt 0) <|
  .seq (k.dest.toAssign (k.bodySubst (.var (.there .here)) (.litInt 0))
    (.here : Var (.int :: .int :: (withPre P [.int])) .int)) <|
  .letMut (Expr.zeroOf out) <|
  .seq (k.val.toAssign (k.valSubst (.var (.there (.there .here))) (.var (.there .here)) (preVar P))
    (.here : Var (out :: .int :: .int :: (withPre P [.int])) out)) <|
  .store .here (.var (.there .here)) (.var .here)

/-- The loop over the slots, with the locals `t` (the prelude, if any) and `cnt`:
`for s in [0 : cnt] do (the statement of the slot s)`. -/
def loopStmt (k : StoreKernel out P) : Stmt (stepSig k.ksig [] 0) (withPre P [.int]) :=
  .forRange (.litInt 0) (.var (cntVar P)) k.slotStmt

/-- The prelude and the loop, with the local `cnt`: `t := pre; (the loop)`, or the loop when there is no
prelude. -/
def preStmt : (P : Option Ty) → (k : StoreKernel out P) → Stmt (stepSig k.ksig [] 0) [.int]
  | none, k => k.loopStmt
  | some τ, k => .letMut (Expr.zeroOf τ) <|
    .seq (k.pre.toAssign (k.bodySubst (.litInt 0) (.litInt 0)) (.here : Var [τ, .int] τ)) k.loopStmt

/-- The one step of the kernel of a store kernel, with the local `cnt`:
`cnt := count; [t := pre;] for s in [0 : cnt] do (the statement of the slot s)`. -/
def stepStmt (k : StoreKernel out P) : Stmt (stepSig k.ksig [] 0) [] :=
  .letMut (.litInt 0) <|
  .seq (k.count.toAssign (k.bodySubst (.litInt 0) (.litInt 0)) (.here : Var [.int] .int)) <|
  preStmt P k

/-- **The kernel of a store kernel**: one work item per group, and one step that computes the prelude, then runs
the slots of the work item in order and stores the value of each at its destination. It is reducible, so that its
signature is seen to be the signature of `k` with the output. -/
@[reducible] def toKernel (k : StoreKernel out P) : Kernel where
  sig := k.ksig
  shared := []
  sharedSizes := []
  groupAxes := []
  body := .step k.stepStmt

end StoreKernel

end NumLean.KernelLang
