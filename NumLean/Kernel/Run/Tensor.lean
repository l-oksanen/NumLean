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
* `Kernel.InPlaceW`, `Kernel.runInPlaceArr`: **an update in place of a tensor of small arrays**. The input
  buffer is a buffer of elements of `w` scalars, and the load of the element `i` reads the scalars `w i + c` of
  the storage: each of them is subject to the condition of `Kernel.InPlace` (`InPlaceLoadW`, `FreeLoadW`,
  `Prog.InPlaceW`);
* `Kernel.InPlaceAt`, `Kernel.InPlaceAll`, `OutDecl`, `Kernel.runAllInPlace`: **the update in place for every
  output**. Each output is declared (`OutDecl`) to be a tensor of its own or the storage of an input buffer;
  `Kernel.InPlaceAt … o j m` is `Kernel.InPlace` for the output number `o` in place of the output `0`
  (`Kernel.Lemmas.inPlace_iff_inPlaceAt_zero`), and `Kernel.InPlaceAll` is it for every output that is the
  storage of a buffer, with the destinations of that output. The rules that prove these propositions step by
  step are in `Run/InPlace.lean` and `Run/InPlaceLemmas.lean`;
* the class `KernelOps` with the law that every instance computes the reference;
* `Kernel.built spec K h`: **a kernel by an object built once**: logically `spec`, compiled as the object `K`
  (a constant or a table entry), so that a backend that keys its tables by the kernel object finds it;
* `Kernel.runNew`, `Kernel.runAllNew`: **the launch into a fresh output**, without initial contents. Logically
  it is `Kernel.run` (`Kernel.runAll`) from the tensor of zeros (`Tensor.replicate 0`, `Outs.zeros`); a backend
  allocates the output, and fills it with zeros only if it cannot tell that the launch stores to every location;
* `Kernel.runNewCovered`: **the launch into a fresh output with the proof that it stores to every location**:
  logically `Kernel.runNew`, and a backend never fills the output.

The theorems are in `Run/TensorLemmas.lean`, in the namespaces `Prog.Lemmas` and `Kernel.Lemmas`. Proof
obligation kept here: `Kernel.Lemmas.built_eq_impl` (the `@[csimp]` equation of `Kernel.built`).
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

/-! ### Storing into a buffer that the launch reads, for any output

The same three definitions with the number `o` of the output whose storage the buffer is. For `o = 0` they are
the ones above (`Write.Lemmas.outDestsAt_zero`, `Lemmas.inPlaceLoadAt_zero`, `Prog.Lemmas.inPlaceAt_zero`,
`Kernel.Lemmas.inPlace_iff_inPlaceAt_zero` in `Run/InPlaceLemmas.lean`). -/

/-- The destinations of the stores of scalars of a list of stores to the output number `o`. -/
def Write.outDestsAt {outs : List Ty} (o : Nat) (ws : List (Write R outs)) : List Int :=
  (ws.flatMap (Write.scalarsAt o)).map Prod.fst

/-- **The condition of a load when the input buffer number `j` is the storage of the output number `o`**, of `m`
scalars: `InPlaceLoad` with the stores to the output `o` in place of the stores to the output `0`. A load from
that buffer at a location that some store of the launch to the output `o` goes to (`dests`) must be at a
destination of the work item's own stores of this step to that output (`own`), which it has not issued yet
(`ws`: its stores so far). -/
def InPlaceLoadAt (shared : List Ty) (o j m : Nat) (dests own : List Int) (ws : List (Write R (shared ++ S.outs)))
    {σ : Ty} (b : Var (shared ++ S.bufs) σ) (i : Int) : Prop :=
  b.idx = shared.length + j → Stores.InB m i → i ∈ dests →
    i ∈ own ∧ i ∉ Write.outDestsAt o (Write.toOuts (S := S) ws)

/-- **In every step of the run of a group, the loads from the input buffer number `j` are compatible with
storing the output number `o` into it**: `Prog.InPlace` for the output `o`. -/
def Prog.InPlaceAt (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (o j m : Nat) (dests : List Int) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.InPlaceAt lsize gdims params bufs g o j m dests δ st ∧
      b.InPlaceAt lsize gdims params bufs g o j m dests δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin lsize,
      s.Loads (fun ws {_} b i => InPlaceLoadAt (S := S) shared o j m dests
          (Write.outDestsAt o
            (Write.toOuts (S := S) (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])))
          ws b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] []
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin lsize,
      e.Loads (fun {_} b i => InPlaceLoadAt (R := R) (S := S) shared o j m dests [] [] b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.InPlaceAt lsize gdims params bufs g o j m dests δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    lo.Loads (fun {_} b i => b.idx = j → Stores.InB m i → i ∉ dests) (uctx gdims params bufs g δ) () ∧
    hi.Loads (fun {_} b i => b.idx = j → Stores.InB m i → i ∉ dests) (uctx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.InPlaceAt lsize gdims params bufs g o j m dests (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

/-- **The launch may store its output number `o` into its input buffer number `j`** (of `m` scalars):
`Kernel.InPlace` for the output `o`. Every work item loads from that buffer only where no store of the launch to
the output `o` goes, or at a destination of its own stores of the step to that output, before it issues them. -/
def Kernel.InPlaceAt (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (o j m : Nat) : Prop :=
  ∀ g, g < axesSize gdims →
    k.body.InPlaceAt k.lsize gdims params bufs g o j m ((k.outStores params bufs gdims o).map Prod.fst) ()
      k.initState

/-! ### Storing into a buffer of small arrays that the launch reads

The same three definitions for an input buffer whose elements are `w` scalars each (a buffer of `real[n]`,
`w = n`; of small arrays of the shape `s`, `w = s.numel`): the load of the element `i` of the buffer reads the
scalars `w i, …, w i + w - 1` of its storage, and each of them is subject to the condition of `InPlaceLoad`. For
`w = 1` these are the definitions above. -/

/-- **The load of the element `i` of a buffer of elements of `w` scalars touches no destination**: when the
buffer is the input number `j`, the storage of an output of `m` scalars, none of the scalars `w i + c` of the
element inside the output is in `dests`. -/
def FreeLoadW (w j m : Nat) (dests : List Int) {Δ : List Ty} {σ : Ty} (b : Var Δ σ) (i : Int) : Prop :=
  b.idx = j → ∀ c : Nat, c < w → Stores.InB m ((w : Int) * i + (c : Int)) → (w : Int) * i + (c : Int) ∉ dests

/-- **The condition of a load when the input buffer number `j`, of elements of `w` scalars, is the storage of
the output** of `m` scalars: `InPlaceLoad` for each of the `w` scalars of the element loaded. A scalar of the
element at a location that some store of the launch goes to must be at a destination of the work item's own
stores of this step, which it has not issued yet. -/
def InPlaceLoadW (shared : List Ty) (w j m : Nat) (dests own : List Int) (ws : List (Write R (shared ++ S.outs)))
    {σ : Ty} (b : Var (shared ++ S.bufs) σ) (i : Int) : Prop :=
  b.idx = shared.length + j → ∀ c : Nat, c < w → Stores.InB m ((w : Int) * i + (c : Int)) →
    (w : Int) * i + (c : Int) ∈ dests →
      (w : Int) * i + (c : Int) ∈ own ∧ (w : Int) * i + (c : Int) ∉ Write.outDests (Write.toOuts (S := S) ws)

/-- **In every step of the run of a group, the loads from the input buffer number `j`, of elements of `w`
scalars, are compatible with storing into it**: `Prog.InPlace` with the condition `InPlaceLoadW` on a load. -/
def Prog.InPlaceW (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (w j m : Nat) (dests : List Int) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.InPlaceW lsize gdims params bufs g w j m dests δ st ∧
      b.InPlaceW lsize gdims params bufs g w j m dests δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin lsize,
      s.Loads (fun ws {_} b i => InPlaceLoadW (S := S) shared w j m dests
          (Write.outDests (Write.toOuts (S := S) (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])))
          ws b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] []
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin lsize,
      e.Loads (fun {_} b i => InPlaceLoadW (R := R) (S := S) shared w j m dests [] [] b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.InPlaceW lsize gdims params bufs g w j m dests δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    lo.Loads (fun {_} b i => FreeLoadW w j m dests b i) (uctx gdims params bufs g δ) () ∧
    hi.Loads (fun {_} b i => FreeLoadW w j m dests b i) (uctx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.InPlaceW lsize gdims params bufs g w j m dests (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

/-- **The launch may store into its input buffer number `j`, a buffer of elements of `w` scalars** (an update
in place of an output of `m` scalars: a tensor of small arrays): every work item loads from that buffer only
elements none of whose scalars a store of the launch goes to, or whose scalars that some store goes to are
destinations of its own stores of the step, before it issues them. It is the proposition that
`Kernel.runInPlaceArr` demands, next to independence; for `w = 1` it is `Kernel.InPlace`. -/
def Kernel.InPlaceW (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (w j m : Nat) : Prop :=
  ∀ g, g < axesSize gdims →
    k.body.InPlaceW k.lsize gdims params bufs g w j m ((k.outStores params bufs gdims 0).map Prod.fst) ()
      k.initState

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

/-- **The outputs of zeros**: every output is `Tensor.replicate 0`, one fill each. What a launch into fresh
outputs starts from, logically (`Kernel.runAllNew`). -/
def Outs.zeros : (ms : List Nat) → Outs R ms
  | [] => ()
  | _ :: ms => (Tensor.replicate 0, Outs.zeros ms)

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

/-! ### Outputs that are the storage of input buffers -/

/-- **Where an output of a launch is stored**: in a tensor of its own of `m` scalars (`fresh m`), which the
launch is given with its initial contents, or in the storage of the input buffer `v` (`buf v`), whose contents
before the launch are the initial contents of the output. -/
inductive OutDecl (Γ : List Ty) : Type where
  | fresh (m : Nat) : OutDecl Γ
  | buf (v : Var Γ .real) : OutDecl Γ

/-- The number of scalars of a declared output. -/
def OutDecl.size {Γ : List Ty} (ins : Ins R Γ) : OutDecl Γ → Nat
  | .fresh m => m
  | .buf v => (ins.get v).size

/-- The numbers of scalars of the declared outputs. -/
def OutDecl.sizes {Γ : List Ty} (ins : Ins R Γ) : List (OutDecl Γ) → List Nat
  | [] => []
  | d :: ds => d.size ins :: OutDecl.sizes ins ds

/-- **The tensors a launch is given for its declared outputs**: the initial contents of every output that has a
tensor of its own, in order. An output that is the storage of a buffer has none: its buffer is among the
inputs. -/
@[reducible] def OutDecl.Inits (R : Type) {Rs : Type} [HasDefaultFlatRepr R Rs] [ArrayType Rs R] {Γ : List Ty} :
    List (OutDecl Γ) → Type
  | [] => Unit
  | .fresh m :: ds => Tensor R (Fin m) × OutDecl.Inits R ds
  | .buf _ :: ds => OutDecl.Inits R ds

/-- **The initial contents of every declared output**: the given tensor, or the tensor of the buffer. -/
def OutDecl.outs {Γ : List Ty} (ins : Ins R Γ) :
    (ds : List (OutDecl Γ)) → OutDecl.Inits R ds → Outs R (OutDecl.sizes ins ds)
  | [], _ => ()
  | .fresh _ :: ds, (t, ts) => (t, OutDecl.outs ins ds ts)
  | .buf v :: ds, ts => ((ins.get v).tensor, OutDecl.outs ins ds ts)

/-- The positions of the input buffers that are the storage of an output. -/
def OutDecl.bufIdxs {Γ : List Ty} : List (OutDecl Γ) → List Nat
  | [] => []
  | .fresh _ :: ds => OutDecl.bufIdxs ds
  | .buf v :: ds => v.idx :: OutDecl.bufIdxs ds

/-- The launch may store the outputs `o, o + 1, …` as declared: `Kernel.InPlaceAt` for each of them that is the
storage of an input buffer. -/
def Kernel.InPlaceFrom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) :
    (o : Nat) → List (OutDecl k.sig.bufs) → Prop
  | _, [] => True
  | o, .fresh _ :: ds => k.InPlaceFrom params ins gdims (o + 1) ds
  | o, .buf v :: ds =>
    k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims o v.idx (ins.get v).size ∧
      k.InPlaceFrom params ins gdims (o + 1) ds

/-- **The launch may store its outputs as declared.** For every output `o` that is declared to be the storage of
an input buffer `v`, the launch may store that output into that buffer (`Kernel.InPlaceAt`, with the
destinations of the stores to the output `o`); and no buffer is the storage of two outputs. A conjunction over
the outputs: for a list of declarations that is written out it is one `Kernel.InPlaceAt` per buffer, and the
second part is decided (`by decide`); `Kernel.Lemmas.inPlaceAll_iff` states it by the output number. It is the
proposition that `Kernel.runAllInPlace` demands, next to independence for every output. -/
def Kernel.InPlaceAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) : Prop :=
  k.InPlaceFrom params ins gdims 0 ds ∧ (OutDecl.bufIdxs ds).Nodup

/-- Running work-group programs on the tensors of `R`. Every instance computes the reference (`run_eq`,
`runAll_eq`).

The fields `runNew` and `runAllNew` (a launch into fresh outputs) and `runInPlaceArr` (an update in place of a
tensor of small arrays) hold the result together with its law (a subtype), so that they have default values in
terms of `run` and `runAll`: an instance that does not give them keeps compiling, and pays one fill per fresh
output and one copy of the buffer updated. An instance that gives its own `runNew` (an allocation without
contents) or `runInPlaceArr` (the stores into the one buffer) gives the proof with it, `⟨result, proof⟩`. A
subtype is its value at run time. -/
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
  /-- The launch that returns every output, each stored as declared: in a tensor of its own or in the storage
  of an input buffer. -/
  runAllInPlace (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds)
  runAllInPlace_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) :
    runAllInPlace k params ins gdims ds inits h hs = k.evalAll params ins gdims (OutDecl.outs ins ds inits)
  /-- The launch that stores into its input buffer `j` of small arrays: an update in place of a tensor of
  small arrays, with its law. The result is the reference from the flat storage of the buffer, read as small
  arrays again. The default is `run` from the storage of the buffer (which a backend copies, since the launch
  also reads it); a backend that stores into the one buffer gives its own. -/
  runInPlaceArr (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    {r : Rank} {s : Shape r} (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims ((ins.get j).size * s.numel))
    (_hs : k.InPlaceW params (Ins.views k.sig.bufs ins) gdims s.numel j.idx ((ins.get j).size * s.numel)) :
    { t : Tensor (SmallTensor R s) (Fin (ins.get j).size) //
      t = Tensor.ofFlat (k.evalTensor params ins gdims (ins.get j).flat) } :=
    ⟨Tensor.ofFlat (run k params ins gdims (ins.get j).flat h),
      congrArg Tensor.ofFlat (run_eq k params ins gdims (ins.get j).flat h)⟩
  /-- The launch into a fresh output of `m` scalars, without initial contents, with its law: the result is the
  reference from the tensor of zeros. A backend allocates the output and may leave it uninitialised where it
  knows that the launch stores to every location. The default is `run` from `Tensor.replicate 0` (one fill). -/
  runNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (m : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    { t : Tensor R (Fin m) // t = k.evalTensor params ins gdims (Tensor.replicate 0) } :=
    ⟨run k params ins gdims (Tensor.replicate 0) h, run_eq k params ins gdims (Tensor.replicate 0) h⟩
  /-- The launch into a fresh output of `m` scalars **that stores to every position of it** (`hc`, the hypothesis
  of `Kernel.Lemmas.run_eq_runNew_of_covers`), with its law: the result is the reference from the tensor of
  zeros. A backend allocates the output and never fills it: by `hc` no position keeps its initial contents. The
  default is `runNew`. -/
  runNewCovered (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (m : Nat)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (_hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    { t : Tensor R (Fin m) // t = k.evalTensor params ins gdims (Tensor.replicate 0) } :=
    runNew k params ins gdims m h
  /-- The launch that returns every output, into fresh outputs of `ms[j]` scalars, without initial contents,
  with its law: the result is the reference from tensors of zeros. The default is `runAll` from `Outs.zeros ms`
  (one fill per output). -/
  runAllNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) (ms : List Nat)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    { ts : Outs R ms // ts = k.evalAll params ins gdims (Outs.zeros ms) } :=
    ⟨runAll k params ins gdims (Outs.zeros ms) h, runAll_eq k params ins gdims (Outs.zeros ms) h⟩

/-- Without a backend the kernel is interpreted: the reference itself. -/
instance (priority := low) instKernelOpsDefault : KernelOps R where
  run k params ins gdims _ init _ := k.evalTensor params ins gdims init
  run_eq _ _ _ _ _ _ _ := rfl
  runInPlace k params ins gdims j _ _ := k.evalTensor params ins gdims (ins.get j).tensor
  runInPlace_eq _ _ _ _ _ _ _ := rfl
  runAll k params ins gdims _ inits _ := k.evalAll params ins gdims inits
  runAll_eq _ _ _ _ _ _ _ := rfl
  runAllInPlace k params ins gdims ds inits _ _ := k.evalAll params ins gdims (OutDecl.outs ins ds inits)
  runAllInPlace_eq _ _ _ _ _ _ _ _ := rfl
  runInPlaceArr k params ins gdims _ _ j _ _ := ⟨Tensor.ofFlat (k.evalTensor params ins gdims (ins.get j).flat), rfl⟩
  runNew k params ins gdims _ _ := ⟨k.evalTensor params ins gdims (Tensor.replicate 0), rfl⟩
  runNewCovered k params ins gdims _ _ _ := ⟨k.evalTensor params ins gdims (Tensor.replicate 0), rfl⟩
  runAllNew k params ins gdims ms _ := ⟨k.evalAll params ins gdims (Outs.zeros ms), rfl⟩

/-! ### A kernel that is built once

A backend keeps what it knows about a kernel (its bound, its text, its compiled code) by the kernel object, so a
launch should hand it the same object every time. A kernel that is the value of a function (`StoreKernel.toKernel`,
`ElemKernel.toKernel`, a member of a family) is a new object at every call. `Kernel.built spec K h` is the way to
launch `spec` with an object `K` that was built once (a constant, an entry of a table): logically it is `spec`,
and its type is that of `spec` by reduction, so nothing changes in a statement or a proof; the compiled code is
`K`, and `spec` is not computed.

Proof obligation kept here: `Kernel.Lemmas.built_eq_impl`, the `@[csimp]` equation. -/

/-- **A kernel by an object built before**: the kernel `spec`, for which the compiled code takes the object `K`
that the caller proves to be `spec` (`rfl` when `K` is a constant or a table entry defined as `spec`). It is
reducible: its signature is seen to be that of `spec`, and a launch of it is the launch of `spec` by `rfl`. -/
@[reducible] def Kernel.built (spec K : Kernel) (_h : K = spec) : Kernel := spec

/-- The compiled `Kernel.built`: the object given. -/
@[inline] def Kernel.built.impl (_spec K : Kernel) (_h : K = _spec) : Kernel := K

/-- The compiled `Kernel.built` is the object given (`@[csimp]`). -/
@[csimp] theorem Kernel.Lemmas.built_eq_impl : @Kernel.built = @Kernel.built.impl := by
  funext spec K h
  exact h.symm

/-- **The work-group program on tensors**: a grid of `gdims` groups (one number per axis of the work-group) store
into the output that starts as `init`. It takes the proof that the launch is independent; nothing is checked when
it runs. On device tensors this is one launch that stores into the buffer of `init`. -/
def Kernel.run [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  KernelOps.run k params ins gdims init h

/-- **The work-group program on tensors, into a fresh output**: the launch has no initial contents. A grid of
`gdims` groups store into an output of `m` scalars that the launch makes; logically it starts as the tensor of
zeros, so this is `Kernel.run` from `Tensor.replicate 0` (`Kernel.Lemmas.runNew_eq_run`) and every theorem about
`Kernel.run` is one about it. On device tensors this is one allocation and one launch: no contents are uploaded,
and the backend fills the output with zeros only if it cannot tell that the launch stores to every location. -/
def Kernel.runNew [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    Tensor R (Fin m) :=
  (KernelOps.runNew k params ins gdims m h).1

/-- **The work-group program on tensors, into a fresh output that it stores entirely**: `Kernel.runNew` with the
proof `hc` that the launch stores to every position of the output. Logically it is `Kernel.runNew`
(`Kernel.Lemmas.runNewCovered_eq_runNew`); on device tensors the output is allocated and never filled, whatever
the backend can tell about the kernel by itself. -/
def Kernel.runNewCovered [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    Tensor R (Fin m) :=
  (KernelOps.runNewCovered k params ins gdims m h hc).1

/-- **The work-group program on tensors, every output, into fresh outputs**: one launch stores into outputs of
`ms[j]` scalars that the launch makes, and returns them all. Logically they start as tensors of zeros: this is
`Kernel.runAll` from `Outs.zeros ms` (`Kernel.Lemmas.runAllNew_eq_runAll`). -/
def Kernel.runAllNew [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    Outs R ms :=
  (KernelOps.runAllNew k params ins gdims ms h).1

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

/-- **An update in place of a tensor of small arrays**: the input buffer `j` of the kernel, a buffer of small
arrays of the shape `s`, is the output. The launch stores into the storage of that input (the element `i` is the
scalars `s.numel * i + c`), and a work item may read it. Logically the stores are computed from the contents of
the buffer before the launch: the result is `Kernel.run` from its flat storage, read as small arrays again
(`Kernel.Lemmas.runInPlaceArr_eq`). On device tensors this is one launch that reads and stores into the one
buffer, without a copy. It takes the proof of independence and the proof that the launch may store into the
buffer it reads (`Kernel.InPlaceW` with `w = s.numel`). Nothing is checked when it runs. -/
def Kernel.runInPlaceArr [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {r : Rank} {s : Shape r} (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims ((ins.get j).size * s.numel))
    (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) gdims s.numel j.idx ((ins.get j).size * s.numel)) :
    Tensor (SmallTensor R s) (Fin (ins.get j).size) :=
  (KernelOps.runInPlaceArr k params ins gdims j h hs).1

/-- **The work-group program on tensors, every output**: one launch stores into all the outputs, each starting as
its tensor of `inits` (the outputs may have different sizes), and returns them all. It takes the proof that the
launch is independent for every output; nothing is checked when it runs. On device tensors this is one launch
that stores into the buffers of `inits`. -/
def Kernel.runAll [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  KernelOps.runAll k params ins gdims inits h

/-- **The work-group program on tensors, every output, in place**: one launch stores into all the outputs and
returns them all, where each output is stored as `ds` declares: `OutDecl.fresh m` is a tensor of its own, which
starts as its tensor of `inits`; `OutDecl.buf v` is the storage of the input buffer `v`, which a work item may
also read. Logically the stores are computed from the contents of the buffers before the launch (`Kernel.runAll`
with the tensors of these buffers as initial contents); on device tensors this is one launch that reads and
stores into the buffers, without a copy. It takes the proof of independence for every output and the proof that
the launch may store as declared (`Kernel.InPlaceAll`). Nothing is checked when it runs. -/
def Kernel.runAllInPlace [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds) :=
  KernelOps.runAllInPlace k params ins gdims ds inits h hs

end Tensor

end NumLean.KernelLang
