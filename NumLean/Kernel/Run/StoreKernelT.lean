module

public import NumLean.Kernel.IR.ElemKernel
public import NumLean.Kernel.IR.Index
public import NumLean.Kernel.Run.StoreKernel

/-!
# Store kernels of any element type

`StoreKernelT out` is a `StoreKernel` (`Run/StoreKernel.lean`) whose values have the type `out`: a real, or a
small array of reals (`real[n]`, `arr s`). The work item `gid` has the slots `0 … count - 1`, and in the slot `s`
it stores the value `val` at the **element** `dest` of the output.

An output is a flat buffer of scalars: the element `d` of an output of elements of `w` scalars (`w` is
`out.outWidth`: `1` for a real, `s.numel` for a small array) is the scalars `w d, …, w d + w - 1`, and a store of
a small array is the stores of its components (`Write.scalarsAt`). So the specification is a list of stores of
scalars, as for `StoreKernel`:

* `StoreKernelT.countAt`, `destAt`, `valAt`: what a slot of a work item computes, in every model;
* `StoreKernelT.slotStores`, `stores`, `evalSeq`: **the specification**, the stores of scalars of the work items
  `0, 1, …` in order, each work item's slots in order, the scalars of a value in order;
* `StoreKernelT.Independent`: no two stores of scalars inside the output have the same destination; it follows
  when the element destination determines the work item and the slot
  (`StoreKernelT.Lemmas.independent_of_inj`, `Run/StoreKernelTLemmas.lean`);
* `StoreKernelT.toKernel`: **the kernel**, a work-group of one work item with one step,
  `for s in [0 : count] do out[dest s] := val s`;
* `StoreKernelT.InPlace`: **the launch may store into its input buffer `j` of elements of the same type**. The
  load of the element `p` of that buffer reads the scalars `w p + c`: the count and the destination load no
  element of which a scalar is stored to, and the value of a slot loads such an element only at the slot's own
  destination.

`StoreKernel` is the case `out = real` with its own definitions: `StoreKernel.toT` is the same kernel as a
`StoreKernelT .real`, with the same kernel and the same stores
(`StoreKernel.Lemmas.toKernel_toT`, `stores_toT`). The local that holds the value of a slot starts as
`Expr.zeroOf out` (`IR/Index.lean`).

The launches are in `Run/StoreKernelT/Run.lean`; the theorems in `Run/StoreKernelTLemmas.lean`, proved in
`Run/Internal/StoreKernelT.lean`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- **A store kernel with an output of elements of the type `out`** (a real, a small array of reals). The work
item `gid` has the slots `0 … count - 1`; in the slot `s` it stores the value `val` at the element `dest` of the
output. The first two `int` parameters of a body are the slot and the destination, as for `StoreKernel`. -/
structure StoreKernelT (out : Ty) where
  sig : Sig
  count : Body (ssig sig) [] .int
  dest : Body (ssig sig) [] .int
  val : Body (ssig sig) [] out

/-- A store kernel of reals as a store kernel of the element type `real`. It is reducible, so that its signature
is seen to be that of `k`. -/
@[reducible] def StoreKernel.toT (k : StoreKernel) : StoreKernelT .real where
  sig := k.sig
  count := k.count
  dest := k.dest
  val := k.val

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace StoreKernelT

variable {out : Ty} (k : StoreKernelT out) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid)
  (m : Nat)

/-- The number of slots of the work item `i`. -/
@[nospecialize] def countAt (i : Nat) : Nat := (k.count.eval (sctx params bufs n i 0 0) ()).toNat

/-- The destination of the slot `s` of the work item `i`: an element position of the output. -/
@[nospecialize] def destAt (i s : Nat) : Int := k.dest.eval (sctx params bufs n i s 0) ()

/-- The value of the slot `s` of the work item `i`. -/
@[nospecialize] def valAt (i s : Nat) : out.denote R :=
  k.val.eval (sctx params bufs n i s (k.dest.eval (sctx params bufs n i s 0) ())) ()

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
destination. This is the proposition that `StoreKernelT.run` demands. -/
def Independent : Prop := Stores.Independent m (k.stores params bufs n)

/-- **The launch may store into its input buffer number `j`, a buffer of elements of the type `out`** (an update
in place of an output of `m` scalars). The load of the element `p` of that buffer reads the scalars
`w p, …, w p + w - 1`, `w = out.outWidth`. For every work item: the number of its slots and the destination of a
slot are computed without a load of an element of which a scalar is a destination of a store of the launch
(`FreeLoadW`); the value of a slot may load such an element at the slot's own destination, and nowhere else.
This is the proposition that `StoreKernelT.runInPlaceArr` demands, next to independence. -/
def InPlace (j : Nat) : Prop :=
  ∀ i, i < n.n →
    k.count.Loads (fun {_} b p => FreeLoadW out.outWidth j m ((k.stores params bufs n).map Prod.fst) b p)
      (sctx params bufs n i 0 0) () ∧
    ∀ s, s < k.countAt params bufs n i →
      k.dest.Loads (fun {_} b p => FreeLoadW out.outWidth j m ((k.stores params bufs n).map Prod.fst) b p)
        (sctx params bufs n i s 0) () ∧
      k.val.Loads (fun {_} b p => b.idx = j → ∀ c : Nat, c < out.outWidth →
          Stores.InB m ((out.outWidth : Int) * p + (c : Int)) →
          (out.outWidth : Int) * p + (c : Int) ∈ (k.stores params bufs n).map Prod.fst →
          p = k.destAt params bufs n i s)
        (sctx params bufs n i s (k.destAt params bufs n i s)) ()

end StoreKernelT

end Eval

/-! ### The kernel -/

namespace StoreKernelT

variable {out : Ty}

/-- The signature of the kernel of a store kernel: its own, with the one output of elements of the type `out`. -/
@[reducible] def ksig (k : StoreKernelT out) : Sig :=
  { params := k.sig.params, bufs := k.sig.bufs, outs := [out] }

/-- A body of a store kernel inside the step of its kernel: the slot and the destination are the expressions
`slot` and `dest` over the locals `Δ` of the step, and the kernel's parameters are behind the local index. -/
def bodySubst (k : StoreKernelT out) {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int) :
    Subst (ssig k.sig) (wsig k.ksig [] 0) Δ where
  param := Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) slot
    (Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) dest fun v => .param (.there v))
  buf b := b
  out o := nomatch o

/-- The statement of one slot, with the locals `s` (the slot) and `cnt`: with the destination `d` and the value
`v` as further locals, `d := dest s; v := val s d; out[d] := v`. -/
def slotStmt (k : StoreKernelT out) : Stmt (wsig k.ksig [] 0) [.int, .int] :=
  .letMut (.litInt 0) <|
  .seq (k.dest.toAssign (k.bodySubst (.var (.there .here)) (.litInt 0)) (.here : Var [.int, .int, .int] .int)) <|
  .letMut (Expr.zeroOf out) <|
  .seq (k.val.toAssign (k.bodySubst (.var (.there (.there .here))) (.var (.there .here)))
    (.here : Var [out, .int, .int, .int] out)) <|
  .store .here (.var (.there .here)) (.var .here)

/-- The one step of the kernel of a store kernel, with the local `cnt`:
`cnt := count; for s in [0 : cnt] do (the statement of the slot s)`. -/
def stepStmt (k : StoreKernelT out) : Stmt (wsig k.ksig [] 0) [] :=
  .letMut (.litInt 0) <|
  .seq (k.count.toAssign (k.bodySubst (.litInt 0) (.litInt 0)) (.here : Var [.int] .int)) <|
  .forRange (.litInt 0) (.var .here) k.slotStmt

/-- **The kernel of a store kernel**: one work item per group, and one step that runs the slots of the work item
in order and stores the value of each at its destination. It is reducible, so that its signature is seen to be the
signature of `k` with the output. For `k.toT` it is `k.toKernel` (`StoreKernel.Lemmas.toKernel_toT`). -/
@[reducible] def toKernel (k : StoreKernelT out) : Kernel where
  sig := k.ksig
  shared := []
  ssize := []
  laxes := []
  body := .step k.stepStmt

end StoreKernelT

end NumLean.KernelLang
