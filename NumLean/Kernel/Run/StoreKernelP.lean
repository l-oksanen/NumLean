module

public import NumLean.Kernel.IR.Internal.Subst
public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.Tensor

/-!
# Store kernels with a value computed once per work item

A `StoreKernelP` is a `StoreKernel` (`Run/StoreKernel.lean`) with a fourth body, the **prelude** `pre`: a real
that the work item computes once, before its slots, and that the value of every slot sees as a parameter. The
work item `gid` has the slots `0 … count - 1`, and in the slot `s` it stores `val` at the location `dest` of the
output.

```
cnt := count;  t := pre;  for s in [0 : cnt] do  out[dest s] := val s (dest s) t
```

**Why.** The slots of a work item are a loop of the generated code. A load whose location does not depend on the
slot (the entry `x[i]` of the row `i` of a rank-one update) is, inside that loop, a load at a fixed address next
to a store through another pointer: a C compiler then vectorises the loop only under the test that the buffers
do not overlap, and an update in place fails that test, because the buffer it reads is the buffer it stores into.
A value in a local before the loop has no such load.

* `psig S`: the signature of the value body: the slot, the destination and the prelude, then the parameters;
  `pctx`: what the value of a slot sees;
* `StoreKernelP.countAt`, `preAt`, `destAt`, `valAt`, `stores`, `evalSeq`: the specification, as for
  `StoreKernel`: the stores of the work items in order, each work item's stores in the order of its slots;
* `StoreKernelP.Independent`: no two stores inside the output have the same destination;
* `StoreKernelP.toKernel`: **the kernel**, a work-group of one work item with the one step above;
* `StoreKernelP.InPlace`: the launch may store into its input buffer `j`: the count, the prelude and the
  destination load from that buffer only where no store of the launch goes, and the value of a slot may also load
  from the slot's own destination.

The launches are in `Run/StoreKernelP/Run.lean`; the theorems in `Run/StoreKernelPLemmas.lean`, proved in
`Run/Internal/StoreKernelP.lean`.

Proof obligation kept here: `StoreKernelP.Lemmas.independent_of_inj`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The signature of the value body of a store kernel with a prelude: the slot, the destination and the prelude,
then the kernel's parameters; the kernel's buffers. -/
@[reducible] def psig (S : Sig) : Sig := { params := .int :: .int :: .real :: S.params, bufs := S.bufs }

/-- **A store kernel with a prelude.** The work item `gid` computes the real `pre` once, has the slots
`0 … count - 1`, and in the slot `s` stores the value `val` at the location `dest` of the output. `count`, `pre`
and `dest` have the parameters of the bodies of a `StoreKernel` (the slot and the destination first; `count` and
`pre` see `0` for both, `dest` sees the slot); `val` sees the slot, the destination and the prelude. -/
structure StoreKernelP where
  sig : Sig
  count : Body (ssig sig) [] .int
  pre : Body (ssig sig) [] .real
  dest : Body (ssig sig) [] .int
  val : Body (psig sig) [] .real

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- What the value of the slot `s` of the work item `i` of the launch `n` sees: the slot, the destination `d` and
the prelude `t`. -/
def pctx {S : Sig} (params : Env R S.params) (bufs : Bufs R S.bufs) (n : Grid) (i s : Nat) (d : Int) (t : R) :
    Ctx R (psig S) :=
  { params := ((s : Int), d, t, params), bufs := bufs, gid := i, odims := n.dims }

namespace StoreKernelP

variable (k : StoreKernelP) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid) (m : Nat)

/-- The number of slots of the work item `i`. -/
@[nospecialize] def countAt (i : Nat) : Nat := (k.count.eval (sctx params bufs n i 0 0) ()).toNat

/-- The prelude of the work item `i`. -/
@[nospecialize] def preAt (i : Nat) : R := k.pre.eval (sctx params bufs n i 0 0) ()

/-- The destination of the slot `s` of the work item `i`. -/
@[nospecialize] def destAt (i s : Nat) : Int := k.dest.eval (sctx params bufs n i s 0) ()

/-- The value of the slot `s` of the work item `i`. -/
@[nospecialize] def valAt (i s : Nat) : R :=
  k.val.eval (pctx params bufs n i s (k.dest.eval (sctx params bufs n i s 0) ())
    (k.pre.eval (sctx params bufs n i 0 0) ())) ()

/-- The stores of a launch in the sequential order: by work item, then by slot. -/
@[nospecialize] def stores : List (Int × R) :=
  (List.range n.n).flatMap fun i => (List.range (k.countAt params bufs n i)).map fun s =>
    (k.destAt params bufs n i s, k.valAt params bufs n i s)

/-- **The specification of a launch**: the output of `m` elements after the stores of the work items in order,
from the initial contents. -/
def evalSeq (init : Nat → R) : Nat → R := Stores.run m (k.stores params bufs n) init

/-- The launch is independent: no two stores inside the output have the same destination. -/
def Independent : Prop := Stores.Independent m (k.stores params bufs n)

/-- Independence from the destinations: inside the output, the destination determines the work item and the
slot. (Proof obligation of the launches of the kernels of the library.) -/
theorem Lemmas.independent_of_inj
    (h : ∀ i s i' s', i < n.n → s < k.countAt params bufs n i → i' < n.n → s' < k.countAt params bufs n i' →
      Stores.InB m (k.destAt params bufs n i s) → k.destAt params bufs n i s = k.destAt params bufs n i' s' →
      i = i' ∧ s = s') : k.Independent params bufs n m :=
  Stores.Lemmas.independent_of_inj n.n _ _ _ h

/-- **The launch may store into its input buffer number `j`** (an update in place of an output of `m`
elements). For every work item: the number of its slots, its prelude and the destination of a slot are computed
without a load from that buffer at a location that a store of the launch goes to; the value of a slot may load
from it at the slot's own destination, and nowhere else that a store of the launch goes to. -/
def InPlace (j : Nat) : Prop :=
  ∀ i, i < n.n →
    k.count.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
        p ∉ (k.stores params bufs n).map Prod.fst) (sctx params bufs n i 0 0) () ∧
    k.pre.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
        p ∉ (k.stores params bufs n).map Prod.fst) (sctx params bufs n i 0 0) () ∧
    ∀ s, s < k.countAt params bufs n i →
      k.dest.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
          p ∉ (k.stores params bufs n).map Prod.fst) (sctx params bufs n i s 0) () ∧
      k.val.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
          p ∈ (k.stores params bufs n).map Prod.fst → p = k.destAt params bufs n i s)
        (pctx params bufs n i s (k.destAt params bufs n i s) (k.preAt params bufs n i)) ()

end StoreKernelP

end Eval

/-! ### The kernel of a store kernel with a prelude -/

/-- The signature of the kernel: that of the store kernel, with the one output of reals. -/
@[reducible] def StoreKernelP.ksig (k : StoreKernelP) : Sig :=
  { params := k.sig.params, bufs := k.sig.bufs, outs := [.real] }

/-- A body of `count`, `pre` or `dest` inside the step of the kernel: the slot and the destination are the
expressions `slot` and `dest` over the locals `Δ` of the step, and the kernel's parameters are behind the local
index. -/
def StoreKernelP.bodySubst (k : StoreKernelP) {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int) :
    Subst (ssig k.sig) (wsig k.ksig [] 0) Δ where
  param := Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) slot
    (Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) dest fun v => .param (.there v))
  buf b := b
  out o := nomatch o

/-- The value body inside the step of the kernel: the slot, the destination and the prelude are the expressions
`slot`, `dest` and `pre` over the locals `Δ` of the step. -/
def StoreKernelP.valSubst (k : StoreKernelP) {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int)
    (pre : Expr (wsig k.ksig [] 0) Δ .real) : Subst (psig k.sig) (wsig k.ksig [] 0) Δ where
  param := Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) slot
    (Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) dest
      (Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) pre fun v => .param (.there v)))
  buf b := b
  out o := nomatch o

/-- The statement of one slot, with the locals `s` (the slot), `t` (the prelude) and `cnt`: with the destination
`d` and the value `v` as further locals, `d := dest s; v := val s d t; out[d] := v`. -/
def StoreKernelP.slotStmt (k : StoreKernelP) : Stmt (wsig k.ksig [] 0) [.int, .real, .int] :=
  .letMut (.litInt 0) <|
  .seq (k.dest.toAssign (k.bodySubst (.var (.there .here)) (.litInt 0))
    (.here : Var [.int, .int, .real, .int] .int)) <|
  .letMut (.litNat 0) <|
  .seq (k.val.toAssign
    (k.valSubst (.var (.there (.there .here))) (.var (.there .here)) (.var (.there (.there (.there .here)))))
    (.here : Var [.real, .int, .int, .real, .int] .real)) <|
  .store .here (.var (.there .here)) (.var .here)

/-- The one step of the kernel, with the locals `cnt` and `t`:
`cnt := count; t := pre; for s in [0 : cnt] do (the statement of the slot s)`. -/
def StoreKernelP.stepStmt (k : StoreKernelP) : Stmt (wsig k.ksig [] 0) [] :=
  .letMut (.litInt 0) <|
  .seq (k.count.toAssign (k.bodySubst (.litInt 0) (.litInt 0)) (.here : Var [.int] .int)) <|
  .letMut (.litNat 0) <|
  .seq (k.pre.toAssign (k.bodySubst (.litInt 0) (.litInt 0)) (.here : Var [.real, .int] .real)) <|
  .forRange (.litInt 0) (.var (.there .here)) k.slotStmt

/-- **The kernel of a store kernel with a prelude**: one work item per group, and one step that computes the
prelude, then runs the slots of the work item in order and stores the value of each at its destination. It is
reducible, so that its signature is seen to be the signature of `k` with the output. -/
@[reducible] def StoreKernelP.toKernel (k : StoreKernelP) : Kernel where
  sig := k.ksig
  shared := []
  ssize := []
  laxes := []
  body := .step k.stepStmt

end NumLean.KernelLang
