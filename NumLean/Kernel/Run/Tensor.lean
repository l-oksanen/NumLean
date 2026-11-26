module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.Machine.CallsPre
public import NumLean.Kernel.IR.Loads
public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.Stores
public import NumLean.Kernel.Run.Semantics

/-!
# Work-group programs on tensors

`Kernel.run k params ins gdims init h` runs a grid of `gdims` work-groups of the kernel on NumLean tensors: the output
starts as `init` and receives the stores of all work items to the first output buffer of the kernel. An output is
the flat storage of a tensor: a buffer of reals, into which a store of a small array is the stores of its
components (`Write.scalarsAt`).

* `Kernel.evalTensorAt`, `Kernel.evalAll`: the reference, the stores in the sequential order of the semantics
  (`Kernel.evalTensor` is the output `0`);
* `Kernel.IndependentAll`: **the proposition a launch demands**. In every step the stores to shared arrays go to
  different locations (`Prog.RaceFree`), and so do the stores to every output. Then the result does not depend on
  the order in which a device runs the work items. It is an argument of a launch, erased at run time; nothing is
  checked by a launch. `Kernel.Independent` is the case of the one output `0`;
* `Stmt.StepSafe`, `Prog.AllSteps`: the way to prove it: a program whose steps are all safe is race-free
  (`Prog.Lemmas.raceFree_of_allSteps`);
* `Kernel.InPlaceAt … o w j m`: **the proposition of an update in place**. The input buffer `j`, of elements of
  `w` scalars, is the storage of the output `o`, under the proposition that every work item loads a scalar of it
  only where nobody stores, or at its own destination before it stores there (`InPlaceLoadAt`, `FreeLoad`,
  `Prog.InPlaceAt`; `Stmt.Loads`, `IR/Loads.lean`). No expression reads an output: the kernel is the one that
  `Kernel.run` takes, with the buffer as an input and as the initial contents. `Kernel.InPlace` (the output `0`,
  a buffer of reals) and `Kernel.InPlaceW` (the output `0`) are its special cases, and `Kernel.InPlaceAll` is it
  for every output that is declared (`OutDecl`) to be the storage of a buffer. The rules that prove these
  propositions step by step are in `Run/InPlace.lean` and `Run/InPlaceLemmas.lean`;
* the class `KernelOps`: **the two launches that a backend implements**, `launch` (every output stored as
  declared: a tensor of its own, or the storage of an input buffer) and `launchNew` (into fresh outputs, with or
  without the proof `Kernel.Covers` that the launch stores to every position), with the law that every instance
  computes the reference;
* the launches, definitions over the two: `Kernel.run` (one output from `init`), `Kernel.runInPlace` (**an update
  in place**: the output is the storage of an input buffer), `Kernel.runInPlaceArr` (**an update in place of a
  tensor of small arrays**), `Kernel.runAll`, `Kernel.runAllInPlace` (every output); `Kernel.runNew`,
  `Kernel.runAllNew` (**the launch into a fresh output**, without initial contents: logically `Kernel.run`,
  `Kernel.runAll` from the tensor of zeros; a backend allocates the output, and fills it with zeros only if it
  cannot tell that the launch stores to every location), `Kernel.runNewCovered` (with the proof that it stores to
  every location: a backend never fills the output);
* `Kernel.built spec K h`: **a kernel by an object built once**: logically `spec`, compiled as the object `K`
  (a constant or a table entry), so that a backend that keys its tables by the kernel object finds it.

The theorems are in `Run/TensorLemmas.lean` (the laws of the launches: `Kernel.Lemmas.run_eq`, `runAll_eq`,
`runNew_eq`, …) and `Run/InPlaceLemmas.lean` (`runInPlace_eq`, `runAllInPlace_eq`, `runInPlaceArr_eq`), in the
namespaces `Prog.Lemmas` and `Kernel.Lemmas`. Proof obligations kept here: `Kernel.Lemmas.built_eq_impl` (the
`@[csimp]` equation of `Kernel.built`), `OutDecl.Lemmas.sizes_map_fresh`, `Kernel.Lemmas.inPlaceAll_fresh`
(`Kernel.runAll`), `Kernel.Lemmas.covers_single` (`Kernel.runNewCovered`).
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

/-- **The launch is independent, for every output**: in every group and every step the stores to shared arrays
go to different locations, and for every output `j`, of `ms[j]` elements, no two stores inside it have the same
destination. A conjunction over the outputs: it is proved, and transferred, one output at a time. -/
def Kernel.IndependentAll (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) : Prop :=
  (∀ g, g < axesSize gdims →
    k.body.RaceFree k.lsize gdims params bufs g () k.initState) ∧
  ∀ (j : Nat) (h : j < ms.length), Stores.Independent ms[j] (k.outStores params bufs gdims j)

/-- **The launch is independent**: `Kernel.IndependentAll` for the one output `0` of `m` elements. In every group
and every step the stores to shared arrays go to different locations, and no two stores inside the output have
the same destination (`Kernel.Lemmas.independent_of`, `Kernel.Lemmas.independent_out`). -/
def Kernel.Independent (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (m : Nat) : Prop :=
  k.IndependentAll params bufs gdims [m]

/-- **Every output has a store at every position**: for every output `j`, of `ms[j]` elements, every position
`d` of it is the destination of a store of the launch. Then the result does not depend on the initial contents
of the outputs (`Kernel.Lemmas.run_eq_runNew_of_covers`). -/
def Kernel.Covers (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (ms : List Nat) : Prop :=
  ∀ (j : Nat) (h : j < ms.length) (d : Fin ms[j]), ∃ x : R, ((d.val : Int), x) ∈ k.outStores params bufs gdims j

/-! ### Storing into a buffer that the launch reads

One condition, for an output number `o` stored into the input buffer number `j` whose elements are `w` scalars
each (a buffer of reals, `w = 1`; of small arrays of the shape `s`, `w = s.numel`): the load of the element `i`
of the buffer reads the scalars `w i, …, w i + w - 1` of its storage, and each of them is subject to the
condition. `Kernel.InPlace` (the output `0`, `w = 1`) and `Kernel.InPlaceW` (the output `0`) are its special
cases. -/

/-- The destinations of the stores of scalars of a list of stores to the output number `o`. -/
def Write.outDestsAt {outs : List Ty} (o : Nat) (ws : List (Write R outs)) : List Int :=
  (ws.flatMap (Write.scalarsAt o)).map Prod.fst

/-- The destinations of the stores of scalars of a list of stores to the output number `0`. -/
def Write.outDests {outs : List Ty} (ws : List (Write R outs)) : List Int :=
  Write.outDestsAt 0 ws

/-- **The load of the element `i` of a buffer of elements of `w` scalars touches no destination**: when the
buffer is the one numbered `j`, the storage of an output of `m` scalars, none of the scalars `w i + c` of the
element inside the output is in `dests`. -/
def FreeLoad (w j m : Nat) (dests : List Int) {Δ : List Ty} {σ : Ty} (b : Var Δ σ) (i : Int) : Prop :=
  b.idx = j → ∀ c : Nat, c < w → Stores.InB m ((w : Int) * i + (c : Int)) → (w : Int) * i + (c : Int) ∉ dests

/-- **The condition of a load when the input buffer number `j`, of elements of `w` scalars, is the storage of
the output number `o`**, of `m` scalars. A scalar of the element loaded at a location that some store of the
launch to the output `o` goes to (`dests`) must be at a destination of the work item's own stores of this step
to that output (`own`), which it has not issued yet (`ws`: its stores so far). Loads from other buffers, scalars
outside the output and scalars at locations that nobody stores to are free. -/
def InPlaceLoadAt (shared : List Ty) (o w j m : Nat) (dests own : List Int)
    (ws : List (Write R (shared ++ S.outs))) {σ : Ty} (b : Var (shared ++ S.bufs) σ) (i : Int) : Prop :=
  b.idx = shared.length + j → ∀ c : Nat, c < w → Stores.InB m ((w : Int) * i + (c : Int)) →
    (w : Int) * i + (c : Int) ∈ dests →
      (w : Int) * i + (c : Int) ∈ own ∧ (w : Int) * i + (c : Int) ∉ Write.outDestsAt o (Write.toOuts (S := S) ws)

/-- **In every step of the run of a group, the loads from the input buffer number `j`, of elements of `w`
scalars, are compatible with storing the output number `o` into it**: a work item loads from it only where
nobody stores, or at a destination of its own stores of the step before it issues them (`InPlaceLoadAt`). A
private variable is not initialised, and a bound of a loop of the group is not computed, from a location that
the launch stores to. -/
def Prog.InPlaceAt (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (o w j m : Nat) (dests : List Int) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs lsize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.InPlaceAt lsize gdims params bufs g o w j m dests δ st ∧
      b.InPlaceAt lsize gdims params bufs g o w j m dests δ (a.eval lsize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin lsize,
      s.Loads (fun ws {_} b i => InPlaceLoadAt (S := S) shared o w j m dests
          (Write.outDestsAt o
            (Write.toOuts (S := S) (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])))
          ws b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid] []
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin lsize,
      e.Loads (fun {_} b i => InPlaceLoadAt (R := R) (S := S) shared o w j m dests [] [] b i)
        (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.InPlaceAt lsize gdims params bufs g o w j m dests δ
      { st with pv := Vector.ofFn fun lid : Fin lsize =>
          (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uctx gdims params bufs g δ) ()
    let h : Int := hi.eval (uctx gdims params bufs g δ) ()
    lo.Loads (fun {_} b i => FreeLoad w j m dests b i) (uctx gdims params bufs g δ) () ∧
    hi.Loads (fun {_} b i => FreeLoad w j m dests b i) (uctx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.InPlaceAt lsize gdims params bufs g o w j m dests (l + k, δ)
        (forLoop l k (fun i st => body.eval lsize gdims params bufs g (i, δ) st) st)

/-- **The launch may store its output number `o` into its input buffer number `j`, a buffer of elements of `w`
scalars** (an update in place of an output of `m` scalars): every work item loads from that buffer only elements
none of whose scalars a store of the launch to the output `o` goes to, or whose scalars that some store goes to
are destinations of its own stores of the step to that output, before it issues them. Then no work item ever
loads a scalar that another has stored, or that it has stored itself, and reading the buffer while the launch
stores into it gives what reading its contents before the launch gives (`Stmt.Lemmas.congr_of_loads`). -/
def Kernel.InPlaceAt (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (o w j m : Nat) : Prop :=
  ∀ g, g < axesSize gdims →
    k.body.InPlaceAt k.lsize gdims params bufs g o w j m ((k.outStores params bufs gdims o).map Prod.fst) ()
      k.initState

/-- **The launch may store into its input buffer number `j`** (an update in place of its output `0`, of `m`
scalars): `Kernel.InPlaceAt` for the output `0` and a buffer of reals. It is the proposition that
`Kernel.runInPlace` demands, next to independence. -/
def Kernel.InPlace (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (j m : Nat) : Prop :=
  k.InPlaceAt params bufs gdims 0 1 j m

/-- **The launch may store into its input buffer number `j`, a buffer of elements of `w` scalars** (an update
in place of its output `0`, of `m` scalars: a tensor of small arrays): `Kernel.InPlaceAt` for the output `0`. It
is the proposition that `Kernel.runInPlaceArr` demands, next to independence. -/
def Kernel.InPlaceW (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (w j m : Nat) : Prop :=
  k.InPlaceAt params bufs gdims 0 w j m

end Eval

section Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

/-- The elements of a tensor by position (zero beyond its length). -/
def initFn {m : Nat} (init : Tensor R (Fin m)) : Nat → R := fun j => if h : j < m then init[(⟨j, h⟩ : Fin m)] else 0

/-- **The reference for the output number `j`**: that output after the stores of the launch to it in the
sequential order, from its contents `init`. -/
@[nospecialize] def Kernel.evalTensorAt (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  let a := Stores.runArray (k.outStores params (Ins.views k.sig.bufs ins) gdims j)
    (Array.ofFn fun i : Fin m => init[i])
  Tensor.ofFn fun i : Fin m => a.getD i.val init[i]

/-- The reference: the output number `0` after the stores of the launch in the sequential order, from
`init`. -/
def Kernel.evalTensor (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) : Tensor R (Fin m) :=
  k.evalTensorAt params ins gdims 0 init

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
launch is given with its initial contents; in the storage of the input buffer `v` of reals (`buf v`); or in the
flat storage of the input buffer `v` of small arrays of the shape `s` (`bufArr v`: an output of
`s.numel` scalars per element, the element `i` is the scalars `s.numel * i + c`). The contents of a buffer before
the launch are the initial contents of the output. -/
inductive OutDecl (Γ : List Ty) : Type where
  | fresh (m : Nat) : OutDecl Γ
  | buf (v : Var Γ .real) : OutDecl Γ
  | bufArr {r : Rank} {s : Shape r} (v : Var Γ (.arr s)) : OutDecl Γ

/-- The number of scalars of a declared output. -/
def OutDecl.size {Γ : List Ty} (ins : Ins R Γ) : OutDecl Γ → Nat
  | .fresh m => m
  | .buf v => (ins.get v).size
  | @OutDecl.bufArr _ _ s v => (ins.get v).size * s.numel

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
  | .bufArr _ :: ds => OutDecl.Inits R ds

/-- **The initial contents of every declared output**: the given tensor, the tensor of the buffer, or the flat
storage of the buffer of small arrays. -/
def OutDecl.outs {Γ : List Ty} (ins : Ins R Γ) :
    (ds : List (OutDecl Γ)) → OutDecl.Inits R ds → Outs R (OutDecl.sizes ins ds)
  | [], _ => ()
  | .fresh _ :: ds, (t, ts) => (t, OutDecl.outs ins ds ts)
  | .buf v :: ds, ts => ((ins.get v).tensor, OutDecl.outs ins ds ts)
  | .bufArr v :: ds, ts => ((ins.get v).flat, OutDecl.outs ins ds ts)

/-- The positions of the input buffers that are the storage of an output. -/
def OutDecl.bufIdxs {Γ : List Ty} : List (OutDecl Γ) → List Nat
  | [] => []
  | .fresh _ :: ds => OutDecl.bufIdxs ds
  | .buf v :: ds => v.idx :: OutDecl.bufIdxs ds
  | .bufArr v :: ds => v.idx :: OutDecl.bufIdxs ds

/-- The launch may store the outputs `o, o + 1, …` as declared: `Kernel.InPlaceAt` for each of them that is the
storage of an input buffer, with the number of scalars of an element of that buffer. -/
def Kernel.InPlaceFrom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) :
    (o : Nat) → List (OutDecl k.sig.bufs) → Prop
  | _, [] => True
  | o, .fresh _ :: ds => k.InPlaceFrom params ins gdims (o + 1) ds
  | o, .buf v :: ds =>
    k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims o 1 v.idx (ins.get v).size ∧
      k.InPlaceFrom params ins gdims (o + 1) ds
  | o, @OutDecl.bufArr _ _ s v :: ds =>
    k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims o s.numel v.idx ((ins.get v).size * s.numel) ∧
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

/-- The initial contents of outputs that all have a tensor of their own, as the tensors given for the
declarations `OutDecl.fresh`. -/
def OutDecl.freshInits {Γ : List Ty} : {ms : List Nat} → Outs R ms → OutDecl.Inits R (ms.map (OutDecl.fresh (Γ := Γ)))
  | [], _ => ()
  | _ :: _, (t, ts) => (t, OutDecl.freshInits ts)

/-- The outputs of the declarations `OutDecl.fresh`, as outputs of their sizes. -/
def OutDecl.ofFresh {Γ : List Ty} (ins : Ins R Γ) :
    {ms : List Nat} → Outs R (OutDecl.sizes ins (ms.map (OutDecl.fresh (Γ := Γ)))) → Outs R ms
  | [], _ => ()
  | _ :: _, (t, ts) => (t, OutDecl.ofFresh ins ts)

/-- Running work-group programs on the tensors of `R`: **the two launches** that a backend implements, each with
its law (the reference). Every other launch (`Kernel.run`, `Kernel.runInPlace`, `Kernel.runInPlaceArr`,
`Kernel.runAll`, `Kernel.runAllInPlace`, `Kernel.runNew`, `Kernel.runNewCovered`, `Kernel.runAllNew`) is a
definition over them, with its law a theorem (`Run/TensorLemmas.lean`, `Run/InPlaceLemmas.lean`).

* `launch`: one launch that returns every output, each stored as declared (`OutDecl`): in a tensor of its own,
  given with its initial contents, or in the storage of an input buffer (of reals or of small arrays), which a
  work item may also read;
* `launchNew`: one launch into fresh outputs, without initial contents. Logically they start as tensors of
  zeros. With `covered = true` the caller proves that the launch stores to every position of every output
  (`Kernel.Covers`), so that a backend may leave them uninitialised; with `covered = false` a backend fills them
  with zeros unless it can tell by itself that the launch stores everywhere.

**Kernels that call primitives with preconditions** (`Kernel.hasPre`, `Machine/CallsPre.lean`): the text of a
library operation is trusted only under the precondition of its call, so **`launch` and `launchNew` must not run
compiled code for such a kernel** (a backend checks `k.hasPre`, once per kernel it caches, and runs the semantics
with a message). `launchPre` and `launchNewPre` take a proof of the launch obligation (`Kernel.CallsPre`); by
default they are `launch` and `launchNew`, and a backend overrides them to run its compiled code. The interpreter
(`instKernelOpsDefault`) runs no compiled code and keeps the defaults. -/
class KernelOps (R : Type) {Rs : Type} {Rt : {r : Rank} → Shape r → Type} [ROps R] [SmallTensorOps R Rt]
    [HasDefaultFlatRepr R Rs] [ArrayType Rs R] where
  /-- The launch that returns every output, each stored as declared. -/
  launch (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds)
  launch_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) :
    launch k params ins gdims ds inits h hs = k.evalAll params ins gdims (OutDecl.outs ins ds inits)
  /-- The launch that returns every output, into fresh outputs of `ms[j]` scalars without initial contents. -/
  launchNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ms : List Nat) (covered : Bool) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms
  launchNew_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ms : List Nat) (covered : Bool) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms) :
    launchNew k params ins gdims ms covered h hc = k.evalAll params ins gdims (Outs.zeros ms)
  /-- `launch` with a proof of the launch obligation (`Kernel.CallsPre`: every call of a primitive with a
  precondition satisfies it), with its law (the value is the reference: a subtype, so that the default can be
  `launch` with the law of `launch`; erased at run time). By default `launch`, which must not run compiled code
  for a kernel with `Kernel.hasPre` (it runs the semantics); a backend whose compiled code is trusted under the
  preconditions overrides it to run that code. -/
  launchPre (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) (_hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    { o : Outs R (OutDecl.sizes ins ds) // o = k.evalAll params ins gdims (OutDecl.outs ins ds inits) } :=
    ⟨launch k params ins gdims ds inits h hs, launch_eq k params ins gdims ds inits h hs⟩
  /-- `launchNew` with a proof of the launch obligation, with its law; by default `launchNew` (as `launchPre`). -/
  launchNewPre (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat)
    (ms : List Nat) (covered : Bool) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (hc : covered = true → k.Covers params (Ins.views k.sig.bufs ins) gdims ms)
    (_hp : k.CallsPre params (Ins.views k.sig.bufs ins) gdims) :
    { o : Outs R ms // o = k.evalAll params ins gdims (Outs.zeros ms) } :=
    ⟨launchNew k params ins gdims ms covered h hc, launchNew_eq k params ins gdims ms covered h hc⟩

/-- The message of a large launch by the interpreter as a backend (`instKernelOpsDefault`). -/
def defaultWhy (k : Kernel) (gdims : List Nat) : Unit → String := fun _ =>
  s!"there is no backend for this scalar (no instance of `KernelOps` but the default, the interpreter), and the " ++
    s!"launch has {axesSize gdims * k.lsize} work items, more than {semanticsSmall} (`semanticsSmall`), which " ++
    "the interpreter runs silently"

/-- **Without a backend the kernel is interpreted**: the reference itself. A launch of more than `semanticsSmall`
work items stops the program unless `NUMLEAN_ALLOW_SEMANTICS=1` (`runSemanticsLarge`, `Kernel/Run/Semantics.lean`):
the interpreter is slow, and a program that runs it at a large size looks hung. -/
instance (priority := low) instKernelOpsDefault : KernelOps R where
  launch k params ins gdims ds inits _ _ :=
    runSemanticsLarge (axesSize gdims * k.lsize) (fun _ => "a launch of a kernel by the default `KernelOps`")
      (defaultWhy k gdims) fun _ => k.evalAll params ins gdims (OutDecl.outs ins ds inits)
  launch_eq _ _ _ _ _ _ _ _ := by simp only [runSemanticsLarge, runSemantics, ite_self]
  launchNew k params ins gdims ms _ _ _ :=
    runSemanticsLarge (axesSize gdims * k.lsize) (fun _ => "a launch of a kernel by the default `KernelOps`")
      (defaultWhy k gdims) fun _ => k.evalAll params ins gdims (Outs.zeros ms)
  launchNew_eq _ _ _ _ _ _ _ _ := by simp only [runSemanticsLarge, runSemantics, ite_self]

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

/-! ### Proof obligations of the launches

`OutDecl.Lemmas.sizes_map_fresh` and `Kernel.Lemmas.inPlaceAll_fresh` (`Kernel.runAll`: outputs that all have a
tensor of their own), `Kernel.Lemmas.covers_single` (`Kernel.runNewCovered`: the one output is covered). -/

omit [ROps R] in
/-- The sizes of the declarations `OutDecl.fresh` are the sizes they declare (needed by `Kernel.runAll`). -/
theorem OutDecl.Lemmas.sizes_map_fresh {Γ : List Ty} (ins : Ins R Γ) :
    ∀ ms : List Nat, OutDecl.sizes ins (ms.map (OutDecl.fresh (Γ := Γ))) = ms
  | [] => rfl
  | m :: ms => congrArg (m :: ·) (OutDecl.Lemmas.sizes_map_fresh ins ms)

/-- Outputs that all have a tensor of their own may be stored as declared (needed by `Kernel.runAll`). -/
theorem Kernel.Lemmas.inPlaceAll_fresh (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) : k.InPlaceAll params ins gdims (ms.map OutDecl.fresh) := by
  have h : ∀ (o : Nat) (ms : List Nat), k.InPlaceFrom params ins gdims o (ms.map OutDecl.fresh) ∧
      (OutDecl.bufIdxs (ms.map (OutDecl.fresh (Γ := k.sig.bufs)))) = [] := by
    intro o ms
    induction ms generalizing o with
    | nil => exact ⟨trivial, rfl⟩
    | cons m ms ih => exact ⟨(ih (o + 1)).1, (ih (o + 1)).2⟩
  exact ⟨(h 0 ms).1, (h 0 ms).2 ▸ List.nodup_nil⟩

/-- A store at every position of the one output covers it (needed by `Kernel.runNewCovered`). -/
theorem Kernel.Lemmas.covers_single (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) {m : Nat}
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params bufs gdims 0) :
    k.Covers params bufs gdims [m] := by
  intro j hj d
  have : j = 0 := by simpa using hj
  subst this
  exact hc d

/-! ### The launches -/

/-- **The work-group program on tensors**: a grid of `gdims` groups (one number per axis of the work-group) store
into the output that starts as `init`. It takes the proof that the launch is independent; nothing is checked when
it runs. On device tensors this is one launch that stores into the buffer of `init`. -/
def Kernel.run [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) : Tensor R (Fin m) :=
  (KernelOps.launch k params ins gdims [.fresh m] (init, ()) h ⟨trivial, List.nodup_nil⟩).1

/-- **The work-group program on tensors, into a fresh output**: the launch has no initial contents. A grid of
`gdims` groups store into an output of `m` scalars that the launch makes; logically it starts as the tensor of
zeros, so this is `Kernel.run` from `Tensor.replicate 0` (`Kernel.Lemmas.runNew_eq_run`) and every theorem about
`Kernel.run` is one about it. On device tensors this is one allocation and one launch: no contents are uploaded,
and the backend fills the output with zeros only if it cannot tell that the launch stores to every location. -/
def Kernel.runNew [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    Tensor R (Fin m) :=
  (KernelOps.launchNew k params ins gdims [m] false h (fun e => absurd e Bool.false_ne_true)).1

/-- **The work-group program on tensors, into a fresh output that it stores entirely**: `Kernel.runNew` with the
proof `hc` that the launch stores to every position of the output. Logically it is `Kernel.runNew`
(`Kernel.Lemmas.runNewCovered_eq_runNew`); on device tensors the output is allocated and never filled, whatever
the backend can tell about the kernel by itself. -/
def Kernel.runNewCovered [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    Tensor R (Fin m) :=
  (KernelOps.launchNew k params ins gdims [m] true h
    (fun _ => Kernel.Lemmas.covers_single k params _ gdims hc)).1

/-- **The work-group program on tensors, every output, into fresh outputs**: one launch stores into outputs of
`ms[j]` scalars that the launch makes, and returns them all. Logically they start as tensors of zeros: this is
`Kernel.runAll` from `Outs.zeros ms` (`Kernel.Lemmas.runAllNew_eq_runAll`). -/
def Kernel.runAllNew [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    Outs R ms :=
  KernelOps.launchNew k params ins gdims ms false h (fun e => absurd e Bool.false_ne_true)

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
  (KernelOps.launch k params ins gdims [.buf j] () h ⟨⟨hs, trivial⟩, List.nodup_singleton _⟩).1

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
  Tensor.ofFlat (KernelOps.launch k params ins gdims [.bufArr j] () h
    ⟨⟨hs, trivial⟩, List.nodup_singleton _⟩).1

/-- **The work-group program on tensors, every output**: one launch stores into all the outputs, each starting as
its tensor of `inits` (the outputs may have different sizes), and returns them all. It takes the proof that the
launch is independent for every output; nothing is checked when it runs. On device tensors this is one launch
that stores into the buffers of `inits`. -/
def Kernel.runAll [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) : Outs R ms :=
  OutDecl.ofFresh ins (KernelOps.launch k params ins gdims (ms.map .fresh) (OutDecl.freshInits inits)
    ((OutDecl.Lemmas.sizes_map_fresh ins ms).symm ▸ h) (Kernel.Lemmas.inPlaceAll_fresh k params ins gdims ms))

/-- **The work-group program on tensors, every output, in place**: one launch stores into all the outputs and
returns them all, where each output is stored as `ds` declares: `OutDecl.fresh m` is a tensor of its own, which
starts as its tensor of `inits`; `OutDecl.buf v` (`OutDecl.bufArr v`) is the storage of the input buffer `v`,
which a work item may also read. Logically the stores are computed from the contents of the buffers before the
launch (`Kernel.runAll` with the tensors of these buffers as initial contents); on device tensors this is one
launch that reads and stores into the buffers, without a copy. It takes the proof of independence for every
output and the proof that the launch may store as declared (`Kernel.InPlaceAll`). Nothing is checked when it
runs. -/
def Kernel.runAllInPlace [KernelOps R] (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) : Outs R (OutDecl.sizes ins ds) :=
  KernelOps.launch k params ins gdims ds inits h hs

end Tensor

end NumLean.KernelLang
