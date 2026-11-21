module

public import NumLean.Kernel.IR.Eval

/-!
# `Kernel`: the program of a work item of a work-group

A `Kernel` is the program of **one work item** of a work-group, in the bulk-synchronous model. The work-group is
a line, a rectangle or a box of work items (`Kernel.laxes`), and a launch is a grid of groups with as many axes:

* a work item has **private variables** (registers), which live for the whole program;
* the group has **shared arrays** (work-group local memory) of fixed sizes, zero at the start;
* the program is a sequence of **steps**, with loops around them. A step is an ordinary statement (`Stmt`) that
  every work item runs on its private variables. It reads the shared arrays **as they were when the step began**,
  and it may issue stores (`Stmt.store`, anywhere in the statement: in a loop, under a condition) to the shared
  arrays and to the outputs of the launch. The stores to shared arrays of all work items take effect together
  when the step ends;
* a loop around steps (`Prog.forRange`) is run by the whole group together, so its bounds are **uniform**: they
  are expressions of the group index, the enclosing loop counters and the parameters, and cannot mention a private
  variable, the local index or a shared array.

This is the model of an OpenCL kernel with `__local` arrays and `barrier`s, and nothing in it is specific to one
algorithm: a tree reduction, a tiled stencil and a tiled matrix product are all such programs. A kernel with
one work item per group, no shared array and one step that stores to its own position is a per-element kernel.

**The semantics is sequential and deterministic** (`Kernel.evalGroup`): within a step the work items run in the
order of their local index, and so do their stores. A device runs them concurrently and stores at once. The two
agree when

1. the stores of a step go to different locations (a proposition about the kernel, discharged by structural rules
   where possible), and
2. no work item reads a location that another may store to in the same step: a step does not read a shared array
   that it stores to (a syntactic check; a program that needs both uses two arrays alternately), and steps are
   separated by barriers, which the printer places.

So the kernel's author chooses the algorithm and the memory, never the placement of barriers.

**Nothing new below the steps.** The statement of a step is an ordinary `Stmt` over the signature `wsig`: the
parameters `lid`, the loop counters and the kernel's parameters; the shared arrays, then the kernel's buffers, to
read; the shared arrays, then the kernel's outputs, to store to. The position of the group in the launch is read
as in every statement (`Expr.gid`, `Expr.gaxis`, `Expr.odim`).

`Run/Tensor.lean` builds on this file: the launch on tensors, the proposition of independence it demands, the
class `KernelOps`. `IR/Steps.lean` gives the steps of a kernel names (`derive_steps`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

/-- The counters of the enclosing uniform loops: `d` integers, the innermost first. -/
@[reducible] def counters : Nat → List Ty
  | 0 => []
  | d + 1 => .int :: counters d

/-- The signature of the code of a work item inside `d` uniform loops: the local index, the loop counters, then
the kernel's parameters; the shared arrays, then the kernel's buffers, to read; the shared arrays, then the
kernel's outputs, to store to. The position of the group in the launch is not a parameter: it is `Expr.gid`, and
along an axis `Expr.gaxis`. -/
@[reducible] def wsig (S : Sig) (shared : List Ty) (d : Nat) : Sig :=
  { params := .int :: (counters d ++ S.params), bufs := shared ++ S.bufs, outs := shared ++ S.outs }

/-- The signature of a uniform expression (the bounds of a loop around steps): the loop counters and the kernel's
parameters; the kernel's buffers only. It may read the position of the group (`Expr.gid`, `Expr.gaxis`). -/
@[reducible] def usig (S : Sig) (d : Nat) : Sig :=
  { params := counters d ++ S.params, bufs := S.bufs }

/-- The synchronised part of a work-group program, inside `d` uniform loops and with the private variables `Γ`. -/
inductive Prog (S : Sig) (shared : List Ty) : Nat → List Ty → Type 2 where
  | skip {d : Nat} {Γ : List Ty} : Prog S shared d Γ
  | seq {d : Nat} {Γ : List Ty} (a b : Prog S shared d Γ) : Prog S shared d Γ
  /-- One step: every work item runs `s`. It reads the shared arrays as they are before the step; its stores to
  shared arrays take effect, for all work items together, when the step ends. -/
  | step {d : Nat} {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) : Prog S shared d Γ
  /-- A private variable in scope in `rest` only. -/
  | letMut {d : Nat} {Γ : List Ty} {τ : Ty} (e : Expr (wsig S shared d) Γ τ) (rest : Prog S shared d (τ :: Γ)) :
      Prog S shared d Γ
  /-- A loop that the group runs together: the counter takes the values `lo, …, hi - 1` and is the innermost
  counter of `body`. The bounds are uniform. -/
  | forRange {d : Nat} {Γ : List Ty} (lo hi : Expr (usig S d) [] .int) (body : Prog S shared (d + 1) Γ) :
      Prog S shared d Γ

/-- The programs of a list one after the other: what a staged loop that contains a `syncgroup` expands to (the
levels of a tree, with a step of the group in each). -/
def Prog.seqOf {S : Sig} {shared : List Ty} {d : Nat} {Γ : List Ty} : List (Prog S shared d Γ) → Prog S shared d Γ
  | [] => .skip
  | [s] => s
  | s :: ss => .seq s (Prog.seqOf ss)

section Steps

variable {S : Sig} {shared : List Ty}

/-! ### Which shared arrays a step touches -/

/-- The shared arrays (by position) a step reads. -/
def Stmt.sharedReads {d : Nat} {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) : List Nat :=
  (s.loads.filter (· < shared.length)).eraseDups

/-- The shared arrays (by position) a step stores to. -/
def Stmt.sharedStores {d : Nat} {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) : List Nat :=
  (s.storesTo.filter (· < shared.length)).eraseDups

/-- No step reads a shared array that it stores to. -/
def Prog.stepsOK : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Bool
  | _, _, .skip => true
  | _, _, .seq a b => a.stepsOK && b.stepsOK
  | _, _, .step s => s.sharedReads.all fun a => !s.sharedStores.contains a
  | _, _, .letMut _ rest => rest.stepsOK
  | _, _, .forRange _ _ body => body.stepsOK

end Steps

/-- The product of the extents of a list of axes (one extent is itself, by definition). -/
def axesSize : List Nat → Nat
  | [] => 1
  | [a] => a
  | a :: rest => a * axesSize rest

/-- A kernel: the program of one work item of a group.

**The launch.** A launch is a grid of groups, with any number of axes. The position of a group in the grid is
what a statement reads from its context: `Expr.gid` is the row-major position of the group (the last axis runs
fastest), `Expr.gaxis r j` its index along the axis `j` of `r`, `Expr.odim j` the extent of the axis `j`. A kernel
with one work item per group (`laxes = []`) is a per-element kernel, and for it these are the position of the work
item, as in `ElemKernel`.

**The work-group.** The work-group has the shape `laxes` (a line, a rectangle or a box of work items; none for a
single work item). A work item knows its position in its group: its local indices along the axes are its first
private variables (the variable number `j` is the index along the axis `j`), and its row-major position `lid` is
the first parameter of a step (`wsig`).

On a device the axes are the device's own (`get_group_id`, `get_local_id`), so no index is recovered by a
division. -/
structure Kernel where
  sig : Sig
  /-- The element types of the shared arrays. -/
  shared : List Ty
  /-- The number of elements of each shared array (`0` for a missing entry). -/
  ssize : List Nat
  /-- The extents of the axes of a work-group. -/
  laxes : List Nat
  body : Prog sig shared 0 (counters laxes.length)

/-- The number of work items of a group. -/
def Kernel.lsize (k : Kernel) : Nat := axesSize k.laxes

/-! ### The semantics -/

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- Two lists of buffer views, one after the other. -/
def Bufs.append : {Γ Δ : List Ty} → Bufs R Γ → Bufs R Δ → Bufs R (Γ ++ Δ)
  | [], _, _, d => d
  | _ :: _, _, g, d => (g.1, Bufs.append g.2 d)

/-- The views with the view of `v` replaced. -/
def Bufs.set : {Γ : List Ty} → {τ : Ty} → Var Γ τ → BufView R τ → Bufs R Γ → Bufs R Γ
  | _, _, .here, x, b => (x, b.2)
  | _, _, .there v, x, b => (b.1, Bufs.set v x b.2)


/-- The number of elements of the buffer at a position (`0` beyond the buffers). -/
def Bufs.sizeAt : {Γ : List Ty} → Bufs R Γ → Nat → Nat
  | [], _, _ => 0
  | _ :: _, b, 0 => b.1.size
  | _ :: _, b, j + 1 => Bufs.sizeAt b.2 j

/-- The extent of an axis of the buffer at a position (`1` for an axis or a buffer that is not there). -/
def Bufs.dimAt : {Γ : List Ty} → Bufs R Γ → Nat → Nat → Nat
  | [], _, _, _ => 1
  | _ :: _, b, 0, a => b.1.dims.getD a 1
  | _ :: _, b, j + 1, a => Bufs.dimAt b.2 j a

/-- Two environments, one after the other. -/
def Env.append : {Γ Δ : List Ty} → Env R Γ → Env R Δ → Env R (Γ ++ Δ)
  | [], _, _, d => d
  | _ :: _, _, g, d => (g.1, Env.append g.2 d)

/-- The shared arrays before the first step: zeros, of the given sizes. -/
@[nospecialize] def Bufs.zerosN : (Γ : List Ty) → (sizes : List Nat) → Bufs R Γ
  | [], _ => ()
  | τ :: Γ, sizes => ({ size := sizes.headD 0, get := fun _ => τ.zero }, Bufs.zerosN Γ sizes.tail)

/-- The view with one element replaced (nothing outside the view). -/
def BufView.write {τ : Ty} (b : BufView R τ) (i : Int) (v : τ.denote R) : BufView R τ :=
  if 0 ≤ i ∧ i.toNat < b.size then { b with get := fun j => if j = i.toNat then v else b.get j } else b

/-- The same view with its elements computed once. -/
@[nospecialize] def BufView.freeze {τ : Ty} (b : BufView R τ) : BufView R τ :=
  let vals : Array (τ.denote R) := Array.ofFn fun j : Fin b.size => b.get j.val
  { b with get := fun j => if h : j < vals.size then vals[j] else b.get j }

/-- All views with their elements computed once. -/
@[nospecialize] def Bufs.freeze : {Γ : List Ty} → Bufs R Γ → Bufs R Γ
  | [], _ => ()
  | _ :: _, b => (b.1.freeze, Bufs.freeze b.2)

/-- A variable of the first of two lists. -/
def Var.inl : {Γ Δ : List Ty} → {τ : Ty} → Var Γ τ → Var (Γ ++ Δ) τ
  | _ :: _, _, _, .here => .here
  | _ :: _, _, _, .there v => .there (Var.inl v)

/-- A variable of the second of two lists. -/
def Var.inr : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → Var Δ τ → Var (Γ ++ Δ) τ
  | [], _, _, v => v
  | _ :: Γ, _, _, v => .there (Var.inr Γ v)

/-- A variable of two lists, one after the other, as a variable of one of them. -/
def Var.split : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → Var (Γ ++ Δ) τ → Var Γ τ ⊕ Var Δ τ
  | [], _, _, v => .inr v
  | _ :: _, _, _, .here => .inl .here
  | _ :: Γ, _, _, .there v =>
    match Var.split Γ v with
    | .inl u => .inl (.there u)
    | .inr u => .inr u

/-- The state of a group: the shared arrays, the private variables of every work item, and the stores to the
outputs issued so far. -/
structure GroupState (R : Type) {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] (shared outs : List Ty)
    (lsize : Nat) (Γ : List Ty) where
  sh : Bufs R shared
  pv : Vector (Env R Γ) lsize
  out : List (Write R outs)

variable {S : Sig} {shared : List Ty}

/-- What the work item `lid` of the group `g` of a grid of `gdims` groups sees, inside the loops with the counters
`δ`: its position in the launch is the position of its group. -/
def wctx {d : Nat} (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (δ : Env R (counters d)) (sh : Bufs R shared) (lid : Nat) : Ctx R (wsig S shared d) :=
  { params := ((lid : Int), Env.append δ params), bufs := Bufs.append sh bufs, gid := g, odims := gdims }

/-- What a uniform expression sees. -/
def uctx {d : Nat} (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (δ : Env R (counters d)) : Ctx R (usig S d) :=
  { params := Env.append δ params, bufs := bufs, gid := g, odims := gdims }

/-- The shared arrays after the stores of a list that go to shared arrays, in their order. -/
def Write.applyShared (sh : Bufs R shared) : List (Write R (shared ++ S.outs)) → Bufs R shared
  | [] => sh
  | w :: ws =>
    match Var.split shared w.target with
    | .inl v => Write.applyShared (Bufs.set v ((Bufs.get v sh).write w.idx w.val) sh) ws
    | .inr _ => Write.applyShared sh ws

/-- The stores of a list that go to the outputs of the launch. -/
def Write.toOuts (ws : List (Write R (shared ++ S.outs))) : List (Write R S.outs) :=
  ws.filterMap fun w =>
    match Var.split shared w.target with
    | .inl _ => none
    | .inr v => some { τ := w.τ, target := v, idx := w.idx, val := w.val }

/-- The value `x` of the type of the variable `u`, as a value of the type of the variable `v` when they are the
same variable. -/
def Var.castTo? : {Γ : List Ty} → {σ τ : Ty} → Var Γ σ → Var Γ τ → σ.denote R → Option (τ.denote R)
  | _, _, _, .here, .here, x => some x
  | _, _, _, .there u, .there v, x => Var.castTo? u v x
  | _, _, _, _, _, _ => none

/-- What a store puts at the position `p` of the shared array `v`, if it goes there. -/
def Write.at? {τ : Ty} (v : Var shared τ) (p : Nat) (w : Write R (shared ++ S.outs)) : Option (τ.denote R) :=
  match Var.split shared w.target with
  | .inl u => if w.idx = (p : Int) then Var.castTo? u v w.val else none
  | .inr _ => none

/-- **The value at the position `p` of the shared array `v` after the stores of a list**, from the value `old`
before them: the value of the last store that goes there. -/
def Write.valueAt {τ : Ty} (v : Var shared τ) (p : Nat) (old : τ.denote R)
    (ws : List (Write R (shared ++ S.outs))) : τ.denote R :=
  ws.foldl (fun acc w => (Write.at? v p w).getD acc) old

/-- **The semantics of the synchronised statements**, for the group `g` of a grid of `gdims` groups. In a step
all work items compute from the shared arrays of the beginning of the step; then their stores are applied, in the
order of the local index. -/
@[nospecialize] def Prog.eval (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs)
    (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ →
      GroupState R shared S.outs lsize Γ
  | _, _, .skip, _, st => st
  | _, _, .seq a b, δ, st => b.eval lsize gdims params bufs g δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    -- every work item runs on the shared arrays of the beginning of the step
    let ws := Vector.ofFn fun lid : Fin lsize => s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]
    { sh := ((List.finRange lsize).foldl (fun sh lid => Write.applyShared sh ws[lid]) st.sh).freeze
      pv := Vector.ofFn fun lid : Fin lsize => s.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]
      out := st.out ++ (List.finRange lsize).flatMap fun lid => Write.toOuts ws[lid] }
  | _, _, .letMut e rest, δ, st =>
    let pv := Vector.ofFn fun lid : Fin lsize =>
      (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid])
    let st' := rest.eval lsize gdims params bufs g δ { st with pv := pv }
    { st' with pv := st'.pv.map (·.2) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    forLoop l (h - l).toNat (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st

/-- The indices along `n` axes with the extents `dims` of the row-major position `i`, from the axis `j` on: the
index along the axis `j` is `(i / (the product of the later extents)) % (the extent of the axis j)`. -/
def axisEnvFrom (dims : List Nat) (i : Nat) : (n j : Nat) → Env R (counters n)
  | 0, _ => ()
  | n + 1, j => ((((i / axesSize (dims.drop (j + 1))) % dims.getD j 1 : Nat) : Int), axisEnvFrom dims i n (j + 1))

/-- The indices along `n` axes with the extents `dims` of the row-major position `i`. -/
def axisEnv (n : Nat) (dims : List Nat) (i : Nat) : Env R (counters n) := axisEnvFrom dims i n 0

/-- The state of a group before its program runs: zeroed shared arrays, and every work item with its local
indices. -/
def Kernel.initState (k : Kernel) : GroupState R k.shared k.sig.outs k.lsize (counters k.laxes.length) :=
  { sh := Bufs.zerosN k.shared k.ssize
    pv := Vector.ofFn fun lid : Fin k.lsize => axisEnv k.laxes.length k.laxes lid.val
    out := [] }

/-- **The stores of the group `g`** of a grid of `gdims` groups to the outputs: by step, by work item, then in the
order of the program. -/
@[nospecialize] def Kernel.evalGroup (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (g : Nat) : List (Write R k.sig.outs) :=
  (k.body.eval k.lsize gdims params bufs g () k.initState).out

/-- The stores of a launch over a grid of `gdims` groups, in the sequential order: by group (row-major), then as
`evalGroup`. -/
@[nospecialize] def Kernel.stores (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) : List (Write R k.sig.outs) :=
  (List.range (axesSize gdims)).flatMap fun g => k.evalGroup params bufs gdims g

end Eval

end NumLean.KernelLang
