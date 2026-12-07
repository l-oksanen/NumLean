/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Prog
public import NumLean.Kernel.Machine.CallsPre
public import NumLean.Kernel.IR.Loads
public import NumLean.Kernel.Run.Buffers
public import NumLean.Kernel.Run.Stores

/-!
# What a launch demands: independent stores, and loads that an update in place allows

The propositions a caller proves to launch a kernel. They are arguments of a launch (`Run/Launch.lean`), erased
at run time; a launch checks nothing.

* `Kernel.IndependentAll`: the proposition every launch demands. In every step the stores to shared arrays go to
  different locations (`Prog.RaceFree`), and so do the stores to every output (`Kernel.outStores`,
  `Write.scalarsAt`). Then the result does not depend on the order in which a device runs the work items.
  `Kernel.Independent` is the case of the one output `0`.
* `Stmt.StepSafe`, `Prog.AllSteps`: the way to prove it: a program whose steps are all safe is race-free
  (`Prog.Lemmas.raceFree_of_allSteps`).
* `Kernel.Covers`: the launch stores to every position of an output, so a fresh output needs no fill.
* `Kernel.InPlaceAt … o w j m`: the proposition of an update in place. The input buffer `j`, of elements of `w`
  scalars, is the storage of the output `o`, when every work item loads a scalar of it only where nobody stores,
  or at its own destination before it stores there (`InPlaceLoadAt`, `FreeLoad`, `Prog.InPlaceAt`; `Stmt.Loads`,
  `IR/Loads.lean`). `Kernel.InPlace` (the output `0`, a buffer of reals) and `Kernel.InPlaceW` (the output `0`)
  are its special cases. The rules that prove them step by step are in `Run/InPlace.lean`.

The theorems are in `Run/IndependentLemmas.lean`, in the namespaces `Prog.Lemmas` and `Kernel.Lemmas`.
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

/-- In every step of the run, the stores to shared arrays go to different locations. -/
def Prog.RaceFree (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs groupSize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.RaceFree groupSize gdims params bufs g δ st ∧ b.RaceFree groupSize gdims params bufs g δ (a.eval groupSize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ((List.finRange groupSize).flatMap fun lid =>
      Write.sharedKeys st.sh (s.writes (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid])).Nodup
  | _, _, .letMut e rest, δ, st =>
    rest.RaceFree groupSize gdims params bufs g δ
      { st with pv := Vector.ofFn fun lid : Fin groupSize =>
          (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uniformCtx gdims params bufs g δ) ()
    let h : Int := hi.eval (uniformCtx gdims params bufs g δ) ()
    ∀ k : Nat, k < (h - l).toNat →
      body.RaceFree groupSize gdims params bufs g (l + k, δ)
        (forLoop l k (fun i st => body.eval groupSize gdims params bufs g (i, δ) st) st)

/-- A step is safe: whatever the state, the stores of its work items to shared arrays go to different
destinations. For most programs this does not depend on the state at all, because the index of a store is a
function of the local index. -/
def Stmt.StepSafe (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (s : Stmt (stepSig S shared d) Γ) : Prop :=
  ∀ (δ : Env R (counters d)) (sh : Bufs R shared) (pv : Vector (Env R Γ) groupSize),
    ((List.finRange groupSize).flatMap fun lid =>
      Write.sharedKeysAll (s.writes (stepCtx gdims params bufs g δ sh lid.val) pv[lid])).Nodup

/-- A property of every step of a program. -/
def Prog.AllSteps (P : {d : Nat} → {Γ : List Ty} → Stmt (stepSig S shared d) Γ → Prop) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Prop
  | _, _, .skip => True
  | _, _, .seq a b => a.AllSteps P ∧ b.AllSteps P
  | _, _, .step s => P s
  | _, _, .letMut _ rest => rest.AllSteps P
  | _, _, .forRange _ _ body => body.AllSteps P

/-- The stores of scalars that a store is, to the output buffer number `j` read as a flat buffer of reals. A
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

/-- The stores of a launch to the output buffer number `j`, as stores of scalars to its flat storage, in the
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

/-- The launch is independent, for every output: in every group and every step the stores to shared arrays
go to different locations, and for every output `j`, of `ms[j]` elements, no two stores inside it have the same
destination. A conjunction over the outputs: it is proved, and transferred, one output at a time. -/
def Kernel.IndependentAll (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) : Prop :=
  (∀ g, g < axesSize gdims →
    k.body.RaceFree k.groupSize gdims params bufs g () k.initState) ∧
  ∀ (j : Nat) (h : j < ms.length), Stores.Independent ms[j] (k.outStores params bufs gdims j)

/-- The launch is independent: `Kernel.IndependentAll` for the one output `0` of `m` elements. In every group
and every step the stores to shared arrays go to different locations, and no two stores inside the output have
the same destination (`Kernel.Lemmas.independent_of`, `Kernel.Lemmas.independent_out`). -/
def Kernel.Independent (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (m : Nat) : Prop :=
  k.IndependentAll params bufs gdims [m]

/-- Every output has a store at every position: for every output `j`, of `ms[j]` elements, every position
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

/-- The load of the element `i` of a buffer of elements of `w` scalars touches no destination: when the
buffer is the one numbered `j`, the storage of an output of `m` scalars, none of the scalars `w i + c` of the
element inside the output is in `dests`. -/
def FreeLoad (w j m : Nat) (dests : List Int) {Δ : List Ty} {σ : Ty} (b : Var Δ σ) (i : Int) : Prop :=
  b.idx = j → ∀ c : Nat, c < w → Stores.InB m ((w : Int) * i + (c : Int)) → (w : Int) * i + (c : Int) ∉ dests

/-- The condition of a load when the input buffer number `j`, of elements of `w` scalars, is the storage of
the output number `o`, of `m` scalars. A scalar of the element loaded at a location that some store of the
launch to the output `o` goes to (`dests`) must be at a destination of the work item's own stores of this step
to that output (`own`), which it has not issued yet (`ws`: its stores so far). Loads from other buffers, scalars
outside the output and scalars at locations that nobody stores to are free. -/
def InPlaceLoadAt (shared : List Ty) (o w j m : Nat) (dests own : List Int)
    (ws : List (Write R (shared ++ S.outs))) {σ : Ty} (b : Var (shared ++ S.bufs) σ) (i : Int) : Prop :=
  b.idx = shared.length + j → ∀ c : Nat, c < w → Stores.InB m ((w : Int) * i + (c : Int)) →
    (w : Int) * i + (c : Int) ∈ dests →
      (w : Int) * i + (c : Int) ∈ own ∧ (w : Int) * i + (c : Int) ∉ Write.outDestsAt o (Write.toOuts (S := S) ws)

/-- In every step of the run of a group, the loads from the input buffer number `j`, of elements of `w`
scalars, are compatible with storing the output number `o` into it: a work item loads from it only where
nobody stores, or at a destination of its own stores of the step before it issues them (`InPlaceLoadAt`). A
private variable is not initialised, and a bound of a loop of the group is not computed, from a location that
the launch stores to. -/
def Prog.InPlaceAt (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat)
    (o w j m : Nat) (dests : List Int) :
    {d : Nat} → {Γ : List Ty} → Prog S shared d Γ → Env R (counters d) → GroupState R shared S.outs groupSize Γ → Prop
  | _, _, .skip, _, _ => True
  | _, _, .seq a b, δ, st =>
    a.InPlaceAt groupSize gdims params bufs g o w j m dests δ st ∧
      b.InPlaceAt groupSize gdims params bufs g o w j m dests δ (a.eval groupSize gdims params bufs g δ st)
  | _, _, .step s, δ, st =>
    ∀ lid : Fin groupSize,
      s.Loads (fun ws {_} b i => InPlaceLoadAt (S := S) shared o w j m dests
          (Write.outDestsAt o
            (Write.toOuts (S := S) (s.writes (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid])))
          ws b i)
        (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid] []
  | _, _, .letMut e rest, δ, st =>
    (∀ lid : Fin groupSize,
      e.Loads (fun {_} b i => InPlaceLoadAt (R := R) (S := S) shared o w j m dests [] [] b i)
        (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid]) ∧
    rest.InPlaceAt groupSize gdims params bufs g o w j m dests δ
      { st with pv := Vector.ofFn fun lid : Fin groupSize =>
          (e.eval (stepCtx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }
  | _, _, .forRange lo hi body, δ, st =>
    let l : Int := lo.eval (uniformCtx gdims params bufs g δ) ()
    let h : Int := hi.eval (uniformCtx gdims params bufs g δ) ()
    lo.Loads (fun {_} b i => FreeLoad w j m dests b i) (uniformCtx gdims params bufs g δ) () ∧
    hi.Loads (fun {_} b i => FreeLoad w j m dests b i) (uniformCtx gdims params bufs g δ) () ∧
    ∀ k : Nat, k < (h - l).toNat →
      body.InPlaceAt groupSize gdims params bufs g o w j m dests (l + k, δ)
        (forLoop l k (fun i st => body.eval groupSize gdims params bufs g (i, δ) st) st)

/-- The launch may store its output number `o` into its input buffer number `j`, a buffer of elements of `w`
scalars (an update in place of an output of `m` scalars): every work item loads from that buffer only elements
none of whose scalars a store of the launch to the output `o` goes to, or whose scalars that some store goes to
are destinations of its own stores of the step to that output, before it issues them. Then no work item ever
loads a scalar that another has stored, or that it has stored itself, and reading the buffer while the launch
stores into it gives what reading its contents before the launch gives (`Stmt.Lemmas.congr_of_loads`). -/
def Kernel.InPlaceAt (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (o w j m : Nat) : Prop :=
  ∀ g, g < axesSize gdims →
    k.body.InPlaceAt k.groupSize gdims params bufs g o w j m ((k.outStores params bufs gdims o).map Prod.fst) ()
      k.initState

/-- The launch may store into its input buffer number `j` (an update in place of its output `0`, of `m`
scalars): `Kernel.InPlaceAt` for the output `0` and a buffer of reals. It is the proposition that
`Kernel.runInPlace` demands, next to independence. -/
def Kernel.InPlace (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (j m : Nat) : Prop :=
  k.InPlaceAt params bufs gdims 0 1 j m

/-- The launch may store into its input buffer number `j`, a buffer of elements of `w` scalars (an update
in place of its output `0`, of `m` scalars: a tensor of small arrays): `Kernel.InPlaceAt` for the output `0`. It
is the proposition that `Kernel.runInPlaceArr` demands, next to independence. -/
def Kernel.InPlaceW (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (gdims : List Nat)
    (w j m : Nat) : Prop :=
  k.InPlaceAt params bufs gdims 0 w j m

end Eval

end NumLean.KernelLang
