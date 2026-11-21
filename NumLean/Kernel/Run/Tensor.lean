module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.IR.Loads
public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.Stores

/-!
# Work-group programs on tensors

`Kernel.run k params ins gdims init h` runs a grid of `gdims` work-groups of the kernel on NumLean tensors: the output
starts as `init` and receives the stores of all work items to the first output buffer of the kernel. An output is
the flat storage of a tensor: a buffer of reals, into which a store of a small array is the stores of its
components (`Write.scalarsAt`).

* `Kernel.evalTensor`: the reference, the stores in the sequential order of the semantics;
* `Kernel.Independent`: **the proposition a launch demands**. In every step the stores to shared arrays go to
  different locations (`Prog.RaceFree`), and so do the stores to the output. Then the result does not depend on
  the order in which a device runs the work items. It is an argument of `run`, erased at run time; nothing is
  checked by a launch;
* `Stmt.StepSafe`, `Prog.AllSteps`: the way to prove it: a program whose steps are all safe is race-free
  (`Prog.Lemmas.raceFree_of_allSteps`);
* `Kernel.InPlace`, `Kernel.runInPlace`: **an update in place**. An input buffer is the storage of the output,
  under the proposition that every work item loads from it only where nobody stores, or at its own destination
  before it stores there (`Stmt.Loads`, `IR/Loads.lean`). No expression reads an output: the kernel is the one
  that `Kernel.run` takes, with the buffer as an input and as the initial contents;
* the class `KernelOps` with the law that every instance computes the reference.

The theorems are in `Run/TensorLemmas.lean`, in the namespaces `Prog.Lemmas` and `Kernel.Lemmas`.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-- The destinations (shared array, index) of the stores of a list that go to shared arrays, in or out of
bounds. -/
def Write.sharedKeysAll (ws : List (Write R (shared ++ S.outs))) : List (Nat × Int) :=
  ws.filterMap fun w =>
    match Var.split shared w.target with
    | .inl v => some (v.idx, w.idx)
    | .inr _ => none

/-- The locations (shared array, index) of the stores of a list that reach a shared array. -/
def Write.sharedKeys (sh : Bufs R shared) (ws : List (Write R (shared ++ S.outs))) : List (Nat × Int) :=
  (Write.sharedKeysAll ws).filter fun k => decide (0 ≤ k.2 ∧ k.2.toNat < Bufs.sizeAt sh k.1)

/-- **In every step of the run, the stores to shared arrays go to different locations.** -/
def Prog.RaceFree (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.RaceFree lsize gdims params bufs g δ st ∧ b.RaceFree lsize gdims params bufs g δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ((List.finRange lsize).flatMap fun lid =>
      Write.sharedKeys st.sh (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])).Nodup
  | _, _, .letMut e rest, δ, st =>
    rest.RaceFree lsize gdims params bufs g δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    ∀ k : Nat, k < (h - l).toNat →
      body.RaceFree lsize gdims params bufs g (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

/-- **A step is safe**: whatever the state, the stores of its work items to shared arrays go to different
destinations. For most programs this does not depend on the state at all, because the index of a store is a
function of the local index. -/
def Stmt.StepSafe (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (s : Stmt (wsig S shared d) Γ) : Prop :=
  ∀ (δ : Env R (counters d)) (sh : Bufs R shared) (pv : Vector (Env R Γ) lsize),
    ((List.finRange lsize).flatMap fun lid =>
      Write.sharedKeysAll (s.writes (wctx gdims params bufs g δ sh lid.val) pv[lid])).Nodup

/-- A property of every step of a program. -/
def Prog.AllSteps (P : {d : Nat} → {Γ : List Ty} → Stmt (wsig S shared d) Γ → Prop) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Prop
  | _, _, .skip => True
  | _, _, .seq a b => a.AllSteps P ∧ b.AllSteps P
  | _, _, .step s => P s
  | _, _, .letMut _ rest => rest.AllSteps P
  | _, _, .forRange _ _ body => body.AllSteps P

/-- **The stores of scalars that a store is**, to the output buffer number `j` read as a flat buffer of reals. A
store of a real at `i` is itself. A store of a small array of `n` reals at `i` is the stores of its components at
`n i, …, n i + n - 1` (row-major): the element `i` of a tensor of small arrays is these scalars of its storage, and
an element outside the tensor is scalars outside its storage. A store of another type is none: outputs of
integers are not tensors yet. -/
def Write.scalarsAt {outs : List Ty} (j : Nat) : Write R outs → List (Int × R)
  | { τ := .real, target := t, idx := i, val := v } => if t.idx = j then [(i, v)] else []
  | { τ := .arr s, target := t, idx := i, val := v } =>
    if t.idx = j then
      (List.finRange s.numel).map fun c => ((s.numel : Int) * i + (c.val : Int), SmallTensor.getFlat v c)
    else []
  | _ => []

/-- **The stores of a launch to the output buffer number `j`**, as stores of scalars to its flat storage, in the
order of the launch. -/
def Kernel.outStores (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (j : Nat) : List (Int × R) :=
  (k.stores params bufs gdims).flatMap (Write.scalarsAt j)

/-- No step of the program stores to an output of the launch. -/
def Prog.noOut : {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Bool
  | _, _, .skip => true
  | _, _, .seq a b => a.noOut && b.noOut
  | _, _, .step s => s.storesTo.all (· < shared.length)
  | _, _, .letMut _ rest => rest.noOut
  | _, _, .forRange _ _ body => body.noOut

/-- **The launch is independent**: in every group and every step the stores to shared arrays go to different
locations, and no two stores inside the output of `m` elements have the same destination. -/
def Kernel.Independent (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (m : Nat) : Prop :=
  (∀ g, g < axesSize gdims →
    k.body.RaceFree k.lsize gdims params bufs g () k.initState) ∧
  Stores.Independent m (k.outStores params bufs gdims 0)

/-- **The launch is independent, for every output**: in every group and every step the stores to shared arrays
go to different locations, and for every output `j`, of `ms[j]` elements, no two stores inside it have the same
destination. A conjunction over the outputs: it is proved, and transferred, one output at a time. -/
def Kernel.IndependentAll (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) : Prop :=
  (∀ g, g < axesSize gdims →
    k.body.RaceFree k.lsize gdims params bufs g () k.initState) ∧
  ∀ (j : Nat) (h : j < ms.length), Stores.Independent ms[j] (k.outStores params bufs gdims j)

/-! ### Storing into a buffer that the launch reads -/

/-- The destinations of the stores of scalars of a list of stores to the output number `0`. -/
def Write.outDests {outs : List Ty} (ws : List (Write R outs)) : List Int :=
  (ws.flatMap (Write.scalarsAt 0)).map Prod.fst

/-- **The condition of a load when the input buffer number `j` is the storage of the output** of `m` scalars. A
load from that buffer at a location that some store of the launch goes to (`dests`: the destinations of all the
stores of the launch) must be at a destination of the work item's own stores of this step (`own`), which it has
not issued yet (`ws`: its stores so far). Loads from other buffers, loads outside the output and loads from
locations that nobody stores to are free. -/
def InPlaceLoad (shared : List Ty) (j m : Nat) (dests own : List Int) (ws : List (Write R (shared ++ S.outs)))
    {σ : Ty} (b : Var (shared ++ S.bufs) σ) (i : Int) : Prop :=
  b.idx = shared.length + j → Stores.InB m i → i ∈ dests →
    i ∈ own ∧ i ∉ Write.outDests (Write.toOuts (S := S) ws)

/-- **In every step of the run of a group, the loads from the input buffer number `j` are compatible with
storing into it**: a work item loads from it only where nobody stores, or at a destination of its own stores of
the step before it issues them. A private variable is not initialised, and a bound of a loop of the group is not
computed, from a location that the launch stores to. -/
def Prog.InPlace (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (j m : Nat) (dests : List Int) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.InPlace lsize gdims params bufs g j m dests δ st ∧
      b.InPlace lsize gdims params bufs g j m dests δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin lsize,
      s.Loads (fun ws {_} b i => InPlaceLoad (S := S) shared j m dests
          (Write.outDests (Write.toOuts (S := S) (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])))
          ws b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] []
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin lsize,
      e.Loads (fun {_} b i => InPlaceLoad (R := R) (S := S) shared j m dests [] [] b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.InPlace lsize gdims params bufs g j m dests δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    lo.Loads (fun {_} b i => b.idx = j → Stores.InB m i → i ∉ dests) (uctx gdims params bufs g δ) () ∧
    hi.Loads (fun {_} b i => b.idx = j → Stores.InB m i → i ∉ dests) (uctx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.InPlace lsize gdims params bufs g j m dests (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

/-- **The launch may store into its input buffer number `j`** (an update in place of an output of `m` scalars):
every work item loads from that buffer only where no store of the launch goes, or at a destination of its own
stores of the step, before it issues them. Then no work item ever loads a scalar that another has stored, or
that it has stored itself, and reading the buffer while the launch stores into it gives what reading its
contents before the launch gives (`Stmt.Lemmas.congr_of_loads`). It is the proposition that
`Kernel.runInPlace` demands, next to independence. -/
def Kernel.InPlace (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (j m : Nat) : Prop :=
  ∀ g, g < axesSize gdims →
    k.body.InPlace k.lsize gdims params bufs g j m ((k.outStores params bufs gdims 0).map Prod.fst) () k.initState

end Eval

section Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The elements of a tensor by position (zero beyond its length). -/
def initFn {m : Nat} (init : Tensor R (Fin m)) : Nat → R := fun j => if h : j < m then init[(⟨j, h⟩ : Fin m)] else 0

/-- The reference: the output after the stores of the launch in the sequential order, from `init`. -/
@[nospecialize] def Kernel.evalTensor (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  let a := Stores.runArray (k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
    (Array.ofFn fun j : Fin m => init[j])
  Tensor.ofFn fun j : Fin m => a.getD j.val init[j]

/-- **The reference for the output number `j`**: that output after the stores of the launch to it in the
sequential order, from its contents `init` (`evalTensor` is the output number `0`). -/
@[nospecialize] def Kernel.evalTensorAt (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  let a := Stores.runArray (k.outStores params (Ins.views k.sig.bufs ins) gdims j)
    (Array.ofFn fun i : Fin m => init[i])
  Tensor.ofFn fun i : Fin m => a.getD i.val init[i]

/-- **The tensors of the outputs of a launch**: one tensor of reals per output, of `ms[j]` elements for the
output number `j`. -/
@[reducible] def Outs (R : Type) {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] : List Nat → Type
  | [] => Unit
  | m :: ms => Tensor R (Fin m) × Outs R ms

/-- The tensor of the output number `j`. -/
def Outs.get : {ms : List Nat} → Outs R ms → (j : Fin ms.length) → Tensor R (Fin ms[j.val])
  | _ :: _, (t, _), ⟨0, _⟩ => t
  | _ :: _, (_, ts), ⟨j + 1, h⟩ => Outs.get ts ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- The reference for the outputs `j, j + 1, …`, from their contents. -/
@[nospecialize] def Kernel.evalFrom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : (j : Nat) → {ms : List Nat} → Outs R ms → Outs R ms
  | _, [], _ => ()
  | j, _ :: _, (t, ts) => (k.evalTensorAt params ins gdims j t, k.evalFrom params ins gdims (j + 1) ts)

/-- **The reference for every output**: each output after the stores of the launch to it, from its own contents.
The outputs may have different sizes. -/
@[nospecialize] def Kernel.evalAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms) : Outs R ms :=
  k.evalFrom params ins gdims 0 inits

/-- Running work-group programs on the tensors of `R`. Every instance computes the reference (`run_eq`,
`runAll_eq`). -/
class KernelOps (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  run (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat}
    (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m)
  run_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat}
    (init : Tensor R (Fin m)) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    run k params ins gdims init h = k.evalTensor params ins gdims init
  /-- The launch that stores into its input buffer `j`: an update in place. -/
  runInPlace (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    Tensor R (Fin (ins.get j).size)
  runInPlace_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    runInPlace k params ins gdims j h hs = k.evalTensor params ins gdims (ins.get j).tensor
  /-- The launch that returns every output. -/
  runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {ms : List Nat}
    (inits : Outs R ms) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms
  runAll_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {ms : List Nat} (inits : Outs R ms) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    runAll k params ins gdims inits h = k.evalAll params ins gdims inits

/-- Without a backend the kernel is interpreted: the reference itself. -/
instance (priority := low) instKernelOpsDefault : KernelOps R where
  run k params ins gdims _ init _ := k.evalTensor params ins gdims init
  run_eq _ _ _ _ _ _ _ := rfl
  runInPlace k params ins gdims j _ _ := k.evalTensor params ins gdims (ins.get j).tensor
  runInPlace_eq _ _ _ _ _ _ _ := rfl
  runAll k params ins gdims _ inits _ := k.evalAll params ins gdims inits
  runAll_eq _ _ _ _ _ _ _ := rfl

/-- **The work-group program on tensors**: a grid of `gdims` groups (one number per axis of the work-group) store
into the output that starts as `init`. It takes the proof that the launch is independent; nothing is checked when
it runs. On device tensors this is one launch that stores into the buffer of `init`. -/
def Kernel.run [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  KernelOps.run k params ins gdims init h

/-- **An update in place**: the input buffer `j` of the kernel is the output. The launch stores into the tensor
of that input, and a work item may read it. Logically the stores are computed from the contents of the tensor
before the launch (`Kernel.run` with the tensor as an input and as the initial contents); on device tensors this
is one launch that reads and stores into the one buffer, without a copy. It takes the proof of independence and
the proof that the launch may store into the buffer it reads (`Kernel.InPlace`). Nothing is checked when it
runs. -/
def Kernel.runInPlace [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    Tensor R (Fin (ins.get j).size) :=
  KernelOps.runInPlace k params ins gdims j h hs

/-- **The work-group program on tensors, every output**: one launch stores into all the outputs, each starting as
its tensor of `inits` (the outputs may have different sizes), and returns them all. It takes the proof that the
launch is independent for every output; nothing is checked when it runs. On device tensors this is one launch
that stores into the buffers of `inits`. -/
def Kernel.runAll [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  KernelOps.runAll k params ins gdims inits h

end Tensor

end NumLean.KernelLang
