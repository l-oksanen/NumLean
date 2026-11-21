module

public import NumLean.Kernel.IR.Internal.Subst
public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.Tensor

/-!
# Store kernels: work items that store to computed locations

A `StoreKernel` lets the work item `gid` perform a list of **stores** `out[dest] := value` into an output that
starts from given contents. It is given by three bodies: the number of slots of a work item, and the destination
and the value of a slot. This is a way to *write* and to *specify* a kernel; what runs is its `Kernel`:

* `StoreKernel.countAt`, `destAt`, `valAt`, `stores`: the specification. The stores of the work items
  `0, 1, …` in this order, each work item's stores in the order of its slots. A store whose destination is
  outside the output does nothing.
* `StoreKernel.Independent`: no two stores inside the output have the same destination. It is the proposition
  a launch demands; a kernel whose destinations are given by a formula proves it from the formula
  (`StoreKernel.Lemmas.independent_of_inj`).
* `StoreKernel.toKernel`: **the kernel of a store kernel**, a work-group of one work item with one step:
  `for s in [0 : count] do out[dest s] := val s`. `Run/StoreKernelLemmas.lean` proves that its launch issues
  exactly `StoreKernel.stores`, so a backend, an analysis and a printer know `Kernel` only.
* `StoreKernel.InPlace`: the launch may store into its input buffer `j`. The bodies load from that buffer only
  where no store of the launch goes, and the value of a slot may also load from the slot's own destination.

The bodies are ordinary `Body`s over the signature `ssig S`, whose first two `int` parameters are the slot and
the destination. The launch has axes (`Grid`): the work item `gid` is the row-major position on them, and the
bodies read its index along an axis by `Expr.gaxis`.

Proof obligation kept here: `StoreKernel.Lemmas.independent_of_inj`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-! ### The kernel shape -/

/-- The signature of the bodies of a store kernel: the slot and the destination, then the kernel's parameters; the
kernel's buffers. -/
@[reducible] def ssig (S : Sig) : Sig := { params := .int :: .int :: S.params, bufs := S.bufs }

/-- A store kernel with an output of reals. The work item `gid` has the slots `0 … count - 1`; in the slot `s` it
stores the value `val` at the location `dest` of the output. The first two `int` parameters of a body are the slot
and the destination: `val` sees both, `dest` sees the slot (the destination is `0`), `count` sees `0` for both. -/
structure StoreKernel where
  sig : Sig
  count : Body (ssig sig) [] .int
  dest : Body (ssig sig) [] .int
  val : Body (ssig sig) [] .real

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

/-- What the work item `i` of the launch `n` sees in the slot `s`: the extents of the axes of the launch are
`n.dims`. -/
def sctx {S : Sig} (params : Env R S.params) (bufs : Bufs R S.bufs) (n : Grid) (i s : Nat) (d : Int) :
    Ctx R (ssig S) :=
  { params := ((s : Int), d, params), bufs := bufs, gid := i, odims := n.dims }

namespace StoreKernel

variable (k : StoreKernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid) (m : Nat)

/-- The number of slots of the work item `i`. -/
@[nospecialize] def countAt (i : Nat) : Nat := (k.count.eval (sctx params bufs n i 0 0) ()).toNat

/-- The destination of the slot `s` of the work item `i`. -/
@[nospecialize] def destAt (i s : Nat) : Int := k.dest.eval (sctx params bufs n i s 0) ()

/-- The value of the slot `s` of the work item `i`. -/
@[nospecialize] def valAt (i s : Nat) : R :=
  k.val.eval (sctx params bufs n i s (k.dest.eval (sctx params bufs n i s 0) ())) ()

/-- The stores of a launch in the sequential order: by work item, then by slot. -/
@[nospecialize] def stores : List (Int × R) :=
  (List.range n.n).flatMap fun i => (List.range (k.countAt params bufs n i)).map fun s =>
    (k.destAt params bufs n i s, k.valAt params bufs n i s)

/-- **The specification of a launch**: the output of `m` elements after the stores of the work items in order,
from the initial contents. -/
def evalSeq (init : Nat → R) : Nat → R := Stores.run m (k.stores params bufs n) init

/-- The launch is independent: no two stores inside the output have the same destination. This is the
proposition that `StoreKernel.run` demands. -/
def Independent : Prop := Stores.Independent m (k.stores params bufs n)

/-- Independence from the destinations: inside the output, the destination determines the work item and the
slot. -/
theorem Lemmas.independent_of_inj
    (h : ∀ i s i' s', i < n.n → s < k.countAt params bufs n i → i' < n.n → s' < k.countAt params bufs n i' →
      Stores.InB m (k.destAt params bufs n i s) → k.destAt params bufs n i s = k.destAt params bufs n i' s' →
      i = i' ∧ s = s') : k.Independent params bufs n m :=
  Stores.Lemmas.independent_of_inj n.n _ _ _ h

/-- The slots of a launch in the sequential order: the work item and the slot. -/
@[nospecialize] def slots : List (Nat × Nat) :=
  (List.range n.n).flatMap fun i => (List.range (k.countAt params bufs n i)).map fun s => (i, s)

/-- **The launch may store into its input buffer number `j`** (an update in place of an output of `m`
elements). For every work item: the number of its slots and the destination of a slot are computed without a
load from that buffer at a location that a store of the launch goes to; the value of a slot may load from it at
the slot's own destination, and nowhere else that a store of the launch goes to. This is the proposition that
`StoreKernel.runInPlace` demands, next to independence. -/
def InPlace (j : Nat) : Prop :=
  ∀ i, i < n.n →
    k.count.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
        p ∉ (k.stores params bufs n).map Prod.fst) (sctx params bufs n i 0 0) () ∧
    ∀ s, s < k.countAt params bufs n i →
      k.dest.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
          p ∉ (k.stores params bufs n).map Prod.fst) (sctx params bufs n i s 0) () ∧
      k.val.Loads (fun {_} b p => b.idx = j → Stores.InB m p →
          p ∈ (k.stores params bufs n).map Prod.fst → p = k.destAt params bufs n i s)
        (sctx params bufs n i s (k.destAt params bufs n i s)) ()

end StoreKernel

end Eval

/-! ### The kernel of a store kernel -/

/-- The signature of the kernel of a store kernel: its own, with the one output of reals. -/
@[reducible] def StoreKernel.ksig (k : StoreKernel) : Sig :=
  { params := k.sig.params, bufs := k.sig.bufs, outs := [.real] }

/-- A function on the variables of `σ :: Γ` from its value at the first variable and a function on the variables
of `Γ`. -/
def Var.cons {σ : Ty} {Γ : List Ty} {motive : Ty → Type 2} (head : motive σ)
    (tail : {τ : Ty} → Var Γ τ → motive τ) : {τ : Ty} → Var (σ :: Γ) τ → motive τ
  | _, .here => head
  | _, .there v => tail v

/-- A body of a store kernel inside the step of its kernel: the slot and the destination are the expressions
`slot` and `dest` over the locals `Δ` of the step, and the kernel's parameters are behind the local index. -/
def StoreKernel.bodySubst (k : StoreKernel) {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int) :
    Subst (ssig k.sig) (wsig k.ksig [] 0) Δ where
  param := Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) slot
    (Var.cons (motive := fun τ => Expr (wsig k.ksig [] 0) Δ τ) dest fun v => .param (.there v))
  buf b := b
  out o := nomatch o

/-- The statement of one slot, with the locals `s` (the slot) and `cnt`: with the destination `d` and the value
`v` as further locals, `d := dest s; v := val s d; out[d] := v`. -/
def StoreKernel.slotStmt (k : StoreKernel) : Stmt (wsig k.ksig [] 0) [.int, .int] :=
  .letMut (.litInt 0) <|
  .seq (k.dest.toAssign (k.bodySubst (.var (.there .here)) (.litInt 0)) (.here : Var [.int, .int, .int] .int)) <|
  .letMut (.litNat 0) <|
  .seq (k.val.toAssign (k.bodySubst (.var (.there (.there .here))) (.var (.there .here)))
    (.here : Var [.real, .int, .int, .int] .real)) <|
  .store .here (.var (.there .here)) (.var .here)

/-- The one step of the kernel of a store kernel, with the local `cnt`:
`cnt := count; for s in [0 : cnt] do (the statement of the slot s)`. -/
def StoreKernel.stepStmt (k : StoreKernel) : Stmt (wsig k.ksig [] 0) [] :=
  .letMut (.litInt 0) <|
  .seq (k.count.toAssign (k.bodySubst (.litInt 0) (.litInt 0)) (.here : Var [.int] .int)) <|
  .forRange (.litInt 0) (.var .here) k.slotStmt

/-- **The kernel of a store kernel**: one work item per group, and one step that runs the slots of the work item
in order and stores the value of each at its destination. It is reducible, so that its signature is seen to be the
signature of `k` with the output. -/
@[reducible] def StoreKernel.toKernel (k : StoreKernel) : Kernel where
  sig := k.ksig
  shared := []
  ssize := []
  laxes := []
  body := .step k.stepStmt

end NumLean.KernelLang
