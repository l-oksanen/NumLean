/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.InPlace
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.SmallTensor.ConvertLemmas

/-!
# Rules for launches that store into a buffer they read

**The launches** (`Kernel.Lemmas`): `runInPlace_eq`, `getElem_runInPlace`, `runAllInPlace_eq`,
`getElem_runAllInPlace`: an entry of the result of an in-place launch is `Stores.run` of the stores of the launch
from the contents of the buffer (or of the given tensor) before the launch, in every instance.

**Small arrays** (`Kernel.runInPlaceArr`): `Kernel.Lemmas.runInPlaceArr_eq`, `runInPlaceArr_eq_run`,
`getFlat_runInPlaceArr`, `getFlat_runInPlaceArr_of_store` (the scalar `c` of the element `i` is the scalar
`s.numel * i + c` of the storage: `Lemmas.getFlat_getElem_ofFlat`).

**The proposition, from the steps.** Each rule is stated once, for the output `o` and a buffer of elements of
`w` scalars; `Kernel.InPlace` is the case `o = 0`, `w = 1` (by definition).

* `Prog.Lemmas.inPlaceAt_of_steps`, `Kernel.Lemmas.inPlaceAt_of_steps`, `Kernel.Lemmas.inPlace_of_steps`: a
  program all of whose steps may run in place (`Prog.InPlaceSteps`) is in place, from every state;
* `Prog.Lemmas.inPlaceSteps_of_allSteps`: `Prog.InPlaceSteps` from `Prog.AllSteps` of `Stmt.StepInPlace`, for a
  program that does not load the buffer outside its steps (`Prog.outerNoLoad`, by `rfl`);
* `Prog.Lemmas.stepInPlace_of_noLoad`: **a step in which the buffer does not occur** may run in place (decided
  from the statement);
* `Prog.Lemmas.stepInPlace_of_loads` (a buffer of reals): **a step in which every work item loads the buffer
  only at destinations of its own stores of the step, not yet issued, or where no store of the launch goes**.
  The hypothesis is `Stmt.Loads` of the step with that condition, so for a step that is written out it is proved
  by unfolding: `intro δ sh ρ lid; simp [Stmt.Loads, Expr.Loads, Stmt.writes, …]`, which leaves one goal per load
  of the buffer;
* `Prog.Lemmas.stepInPlace_of_not_dest`: the case where no load is at a destination of the launch.

**The condition of one load** (`Lemmas.inPlaceLoadAt_…`): `of_idx_ne` (a load from another buffer), and for a
buffer of reals `one_iff` (the condition at the one scalar `i`), `of_not_inB` (outside the output), `of_not_mem`
(where nobody stores), `of_own` (at an own destination, not yet issued); `Write.Lemmas.outDestsAt_nil`,
`outDestsAt_append`, `outDestsAt_cons`, `toOuts_nil`, `toOuts_append` compute the destinations of a list of
stores.

**Every output.** `Kernel.Lemmas.inPlaceAll_iff`: `Kernel.InPlaceAll` by the output number.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

section Eval

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-! ### The condition of one load -/

omit [ROps R] in
/-- A load from another buffer is free. -/
theorem Lemmas.inPlaceLoadAt_of_idx_ne {o w j m : Nat} {dests own : List Int}
    {ws : List (Write R (shared ++ S.outs))} {σ : Ty} {b : Var (shared ++ S.bufs) σ} {i : Int}
    (h : b.idx ≠ shared.length + j) : InPlaceLoadAt (S := S) shared o w j m dests own ws b i :=
  fun hb => absurd hb h

omit [ROps R] in
/-- **The condition of a load from a buffer of reals** (`w = 1`): the condition at the one scalar `i`. -/
theorem Lemmas.inPlaceLoadAt_one_iff {o j m : Nat} {dests own : List Int}
    {ws : List (Write R (shared ++ S.outs))} {σ : Ty} {b : Var (shared ++ S.bufs) σ} {i : Int} :
    InPlaceLoadAt (S := S) shared o 1 j m dests own ws b i ↔
      (b.idx = shared.length + j → Stores.InB m i → i ∈ dests →
        i ∈ own ∧ i ∉ Write.outDestsAt o (Write.toOuts (S := S) ws)) := by
  have e : ∀ c : Nat, c < 1 → ((1 : Nat) : Int) * i + (c : Int) = i := by intro c hc; omega
  constructor
  · intro h hb hin hd
    have := h hb 0 Nat.one_pos
    rw [e 0 Nat.one_pos] at this
    exact this hin hd
  · intro h hb c hc
    rw [e c hc]
    exact h hb

omit [ROps R] in
/-- A load from a buffer of reals outside the output is free. -/
theorem Lemmas.inPlaceLoadAt_of_not_inB {o j m : Nat} {dests own : List Int}
    {ws : List (Write R (shared ++ S.outs))} {σ : Ty} {b : Var (shared ++ S.bufs) σ} {i : Int}
    (h : ¬ Stores.InB m i) : InPlaceLoadAt (S := S) shared o 1 j m dests own ws b i :=
  Lemmas.inPlaceLoadAt_one_iff.mpr fun _ hin => absurd hin h

omit [ROps R] in
/-- A load from a buffer of reals at a location that no store of the launch goes to is free. -/
theorem Lemmas.inPlaceLoadAt_of_not_mem {o j m : Nat} {dests own : List Int}
    {ws : List (Write R (shared ++ S.outs))} {σ : Ty} {b : Var (shared ++ S.bufs) σ} {i : Int}
    (h : i ∉ dests) : InPlaceLoadAt (S := S) shared o 1 j m dests own ws b i :=
  Lemmas.inPlaceLoadAt_one_iff.mpr fun _ _ hd => absurd hd h

omit [ROps R] in
/-- A load from a buffer of reals at a destination of the work item's own stores of the step, before it issues
a store there. -/
theorem Lemmas.inPlaceLoadAt_of_own {o j m : Nat} {dests own : List Int}
    {ws : List (Write R (shared ++ S.outs))} {σ : Ty} {b : Var (shared ++ S.bufs) σ} {i : Int}
    (h : i ∈ own) (h' : i ∉ Write.outDestsAt o (Write.toOuts (S := S) ws)) :
    InPlaceLoadAt (S := S) shared o 1 j m dests own ws b i :=
  Lemmas.inPlaceLoadAt_one_iff.mpr fun _ _ _ => ⟨h, h'⟩

omit [ROps R] in
/-- No store, no destination. -/
@[simp] theorem Write.Lemmas.outDestsAt_nil {outs : List Ty} (o : Nat) :
    Write.outDestsAt o ([] : List (Write R outs)) = [] := rfl

omit [ROps R] in
/-- The destinations of two lists of stores. -/
theorem Write.Lemmas.outDestsAt_append {outs : List Ty} (o : Nat) (ws ws' : List (Write R outs)) :
    Write.outDestsAt o (ws ++ ws') = Write.outDestsAt o ws ++ Write.outDestsAt o ws' := by
  simp [Write.outDestsAt]

omit [ROps R] in
/-- The destinations of a list of stores, by its first store. -/
theorem Write.Lemmas.outDestsAt_cons {outs : List Ty} (o : Nat) (w : Write R outs) (ws : List (Write R outs)) :
    Write.outDestsAt o (w :: ws) = (Write.scalarsAt o w).map Prod.fst ++ Write.outDestsAt o ws := by
  simp [Write.outDestsAt]

omit [ROps R] in
/-- No store, no store to an output. -/
@[simp] theorem Write.Lemmas.toOuts_nil :
    Write.toOuts (S := S) (shared := shared) ([] : List (Write R (shared ++ S.outs))) = [] := rfl

omit [ROps R] in
/-- The stores to the outputs of two lists of stores. -/
theorem Write.Lemmas.toOuts_append (ws ws' : List (Write R (shared ++ S.outs))) :
    Write.toOuts (S := S) (ws ++ ws') = Write.toOuts (S := S) ws ++ Write.toOuts (S := S) ws' := by
  simp [Write.toOuts]

end Eval

namespace Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-! ### A program, from its steps -/

/-- **A program all of whose steps may run in place is in place**, from every state. -/
theorem inPlaceAt_of_steps (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs)
    (g o w j m : Nat) (dests : List Int) {d : Nat} {Γ : List Ty} (p : Prog S shared d Γ)
    (h : p.InPlaceSteps groupSize gdims params bufs g o w j m dests) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs groupSize Γ),
      p.InPlaceAt groupSize gdims params bufs g o w j m dests δ st := by
  induction p with
  | skip => intro δ st; trivial
  | seq a b iha ihb => intro δ st; exact ⟨iha h.1 δ st, ihb h.2 δ _⟩
  | step s => intro δ st lid; exact h δ st.sh st.pv[lid] lid
  | letMut e rest ih =>
    intro δ st
    refine ⟨fun lid => ?_, ih h.2 δ _⟩
    refine Expr.Lemmas.loads_mono (fun {_} b i hp => ?_) _ e (h.1 δ st.sh st.pv[lid] lid)
    intro hb c hc hin hd
    exact absurd hd (hp hb c hc hin)
  | forRange lo hi body ih => intro δ st; exact ⟨h.1 δ, h.2.1 δ, fun k _ => ih h.2.2 _ _⟩

/-- **A program that does not load the buffer outside its steps, and whose steps may all run in place**, has
`Prog.InPlaceSteps`. The first hypothesis is computed from the program (`rfl`). -/
theorem inPlaceSteps_of_allSteps (groupSize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g o w j m : Nat) (dests : List Int) {d : Nat} {Γ : List Ty} (p : Prog S shared d Γ)
    (h0 : p.outerNoLoad j = true)
    (h : p.AllSteps (fun s => Stmt.StepInPlace groupSize gdims params bufs g o w j m dests s)) :
    p.InPlaceSteps groupSize gdims params bufs g o w j m dests := by
  induction p with
  | skip => trivial
  | seq a b iha ihb =>
    simp only [Prog.outerNoLoad, Bool.and_eq_true] at h0
    exact ⟨iha h0.1 h.1, ihb h0.2 h.2⟩
  | step s => exact h
  | letMut e rest ih =>
    simp only [Prog.outerNoLoad, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h0
    refine ⟨fun δ sh ρ lid => Expr.Lemmas.loads_of_mem ρ e fun b i hm => ?_, ih h0.2 h⟩
    intro hb
    exact absurd (hb ▸ hm) h0.1
  | forRange lo hi body ih =>
    simp only [Prog.outerNoLoad, Bool.and_eq_true, Bool.not_eq_true', List.contains_eq_mem,
      decide_eq_false_iff_not] at h0
    refine ⟨fun δ => Expr.Lemmas.loads_of_mem () lo fun b i hm => ?_,
      fun δ => Expr.Lemmas.loads_of_mem () hi fun b i hm => ?_, ih h0.2 h⟩
    · intro hb
      exact absurd (hb ▸ hm) h0.1.1
    · intro hb
      exact absurd (hb ▸ hm) h0.1.2

/-! ### One step -/

/-- **A step in which the buffer does not occur may run in place.** `Stmt.loadBufs` is computed from the
statement, so the hypothesis is proved by `rfl` or `by decide`. -/
theorem stepInPlace_of_noLoad (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs)
    (g o w j m : Nat) (dests : List Int) {d : Nat} {Γ : List Ty} (s : Stmt (stepSig S shared d) Γ)
    (h : s.loadBufs.contains (shared.length + j) = false) :
    Stmt.StepInPlace groupSize gdims params bufs g o w j m dests s := by
  intro δ sh ρ lid
  refine Stmt.Lemmas.loads_of_mem s ρ [] fun ws {_} b i hm => Lemmas.inPlaceLoadAt_of_idx_ne fun hb => ?_
  have : s.loadBufs.contains (shared.length + j) = true := by simpa using hb ▸ hm
  rw [h] at this
  cases this

/-- **A step in which no work item loads the buffer at a destination of a store of the launch** may run in
place. -/
theorem stepInPlace_of_not_dest (groupSize : Nat) (gdims : List Nat) (params : Env R S.params)
    (bufs : Bufs R S.bufs) (g o w j m : Nat) (dests : List Int) {d : Nat} {Γ : List Ty}
    (s : Stmt (stepSig S shared d) Γ)
    (h : ∀ (δ : Env R (counters d)) (sh : Bufs R shared) (ρ : Env R Γ) (lid : Fin groupSize),
      s.Loads (fun _ {_} b i => FreeLoad w (shared.length + j) m dests b i)
        (stepCtx gdims params bufs g δ sh lid.val) ρ []) :
    Stmt.StepInPlace groupSize gdims params bufs g o w j m dests s := by
  intro δ sh ρ lid
  refine Stmt.Lemmas.loads_mono (fun _ {_} _ _ hp => ?_) s ρ [] (h δ sh ρ lid)
  intro hb c hc hin hd
  exact absurd hd (hp hb c hc hin)

/-- **A step in which every work item loads the buffer of reals only at a destination of its own stores of the
step that it has not issued yet, or where no store of the launch goes**, may run in place (`w = 1`). The
hypothesis is about the loads of the step alone (`Stmt.Loads`): `ws` are the stores the work item has issued
before the load. -/
theorem stepInPlace_of_loads (groupSize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs)
    (g o j m : Nat) (dests : List Int) {d : Nat} {Γ : List Ty} (s : Stmt (stepSig S shared d) Γ)
    (h : ∀ (δ : Env R (counters d)) (sh : Bufs R shared) (ρ : Env R Γ) (lid : Fin groupSize),
      s.Loads (fun ws {_} b i => b.idx = shared.length + j → Stores.InB m i →
          (i ∈ Write.outDestsAt o
              (Write.toOuts (S := S) (s.writes (stepCtx gdims params bufs g δ sh lid.val) ρ)) ∧
            i ∉ Write.outDestsAt o (Write.toOuts (S := S) ws)) ∨ i ∉ dests)
        (stepCtx gdims params bufs g δ sh lid.val) ρ []) :
    Stmt.StepInPlace groupSize gdims params bufs g o 1 j m dests s := by
  intro δ sh ρ lid
  refine Stmt.Lemmas.loads_mono (fun ws {_} b i hp => ?_) s ρ [] (h δ sh ρ lid)
  refine Lemmas.inPlaceLoadAt_one_iff.mpr fun hb hin hd => ?_
  rcases hp hb hin with h1 | h2
  · exact h1
  · exact absurd hd h2

end Prog.Lemmas

/-! ### The launches -/

section Tensor

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **A kernel all of whose steps may run in place may store its output `o` into the buffer `j`** of elements of
`w` scalars. -/
theorem Kernel.Lemmas.inPlaceAt_of_steps (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (o w j m : Nat)
    (h : ∀ g, g < axesSize gdims → k.body.InPlaceSteps k.groupSize gdims params bufs g o w j m
      ((k.outStores params bufs gdims o).map Prod.fst)) :
    k.InPlaceAt params bufs gdims o w j m :=
  fun g hg => Prog.Lemmas.inPlaceAt_of_steps _ _ _ _ g o w j m _ k.body (h g hg) () _

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **A kernel all of whose steps may run in place may store its first output into the buffer `j`** of
reals. -/
theorem Kernel.Lemmas.inPlace_of_steps (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (j m : Nat)
    (h : ∀ g, g < axesSize gdims → k.body.InPlaceSteps k.groupSize gdims params bufs g 0 1 j m
      ((k.outStores params bufs gdims 0).map Prod.fst)) :
    k.InPlace params bufs gdims j m :=
  Kernel.Lemmas.inPlaceAt_of_steps k params bufs gdims 0 1 j m h

/-- `Kernel.InPlaceFrom` by the output number. -/
theorem Kernel.Lemmas.inPlaceFrom_iff (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : ∀ (o0 : Nat) (ds : List (OutDecl k.sig.bufs)),
    k.InPlaceFrom params ins gdims o0 ds ↔
      (∀ (o : Nat) (v : Var k.sig.bufs .real), ds[o]? = some (.buf v) →
        k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims (o0 + o) 1 v.idx (ins.get v).size) ∧
      (∀ (o : Nat) {r : Rank} {s : Shape r} (v : Var k.sig.bufs (.arr s)), ds[o]? = some (.bufArr v) →
        k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims (o0 + o) s.numel v.idx ((ins.get v).size * s.numel))
  | _, [] => by simp [Kernel.InPlaceFrom]
  | o0, d :: ds => by
    have ih := inPlaceFrom_iff k params ins gdims (o0 + 1) ds
    have e : ∀ o : Nat, o0 + 1 + o = o0 + (o + 1) := fun o => by omega
    simp only [e] at ih
    -- the declarations after the first, by the output number
    have tail : ((∀ (o : Nat) (v : Var k.sig.bufs .real), (d :: ds)[o + 1]? = some (.buf v) →
          k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims (o0 + (o + 1)) 1 v.idx (ins.get v).size) ∧
        (∀ (o : Nat) {r : Rank} {s : Shape r} (v : Var k.sig.bufs (.arr s)), (d :: ds)[o + 1]? = some (.bufArr v) →
          k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims (o0 + (o + 1)) s.numel v.idx
            ((ins.get v).size * s.numel))) ↔ k.InPlaceFrom params ins gdims (o0 + 1) ds := by
      simp only [List.getElem?_cons_succ]
      exact ih.symm
    -- a statement for every output number is the statement for `0` and for the others
    have split : ∀ (P : Nat → Prop), (∀ o, P o) ↔ P 0 ∧ ∀ o, P (o + 1) :=
      fun P => ⟨fun h => ⟨h 0, fun o => h (o + 1)⟩, fun h o => by cases o with | zero => exact h.1 | succ o => exact h.2 o⟩
    rw [split (fun o => ∀ (v : Var k.sig.bufs .real), (d :: ds)[o]? = some (.buf v) →
        k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims (o0 + o) 1 v.idx (ins.get v).size),
      split (fun o => ∀ {r : Rank} {s : Shape r} (v : Var k.sig.bufs (.arr s)), (d :: ds)[o]? = some (.bufArr v) →
        k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims (o0 + o) s.numel v.idx ((ins.get v).size * s.numel))]
    rw [and_and_and_comm, tail]
    cases d with
    | fresh m => simp [Kernel.InPlaceFrom]
    | buf u =>
      simp only [Kernel.InPlaceFrom, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero, reduceCtorEq,
        false_imp_iff, implies_true, and_true]
      refine and_congr_left' ⟨fun h => ?_, fun h => h u rfl⟩
      intro v hv
      cases hv
      exact h
    | bufArr u =>
      simp only [Kernel.InPlaceFrom, List.getElem?_cons_zero, Option.some.injEq, Nat.add_zero, reduceCtorEq,
        false_imp_iff, implies_true, true_and]
      refine and_congr_left' ⟨fun h => ?_, fun h => h u rfl⟩
      intro r' s' v hv
      cases hv
      exact h

/-- **`Kernel.InPlaceAll` by the output number**: every output `o` that is declared to be the storage of the
buffer `v` may be stored into it, and the buffers of the declarations are different. -/
theorem Kernel.Lemmas.inPlaceAll_iff (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) :
    k.InPlaceAll params ins gdims ds ↔
      ((∀ (o : Nat) (v : Var k.sig.bufs .real), ds[o]? = some (.buf v) →
        k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims o 1 v.idx (ins.get v).size) ∧
      (∀ (o : Nat) {r : Rank} {s : Shape r} (v : Var k.sig.bufs (.arr s)), ds[o]? = some (.bufArr v) →
        k.InPlaceAt params (Ins.views k.sig.bufs ins) gdims o s.numel v.idx ((ins.get v).size * s.numel))) ∧
      (OutDecl.bufIdxs ds).Nodup := by
  unfold Kernel.InPlaceAll
  rw [Kernel.Lemmas.inPlaceFrom_iff]
  simp only [Nat.zero_add]

variable [KernelOps R]

/-- The update in place computes the reference from the contents of the buffer, in every instance. -/
theorem Kernel.Lemmas.runInPlace_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) :
    k.runInPlace params ins gdims j h hs = k.evalTensor params ins gdims (ins.get j).tensor :=
  congrArg Prod.fst
    (KernelOps.launch_eq k params ins gdims [.buf j] () h ⟨⟨hs, trivial⟩, List.nodup_singleton _⟩)

/-- **An entry of an update in place**: the stores of the launch to its first output in the sequential order,
from the contents of the buffer before the launch. -/
theorem Kernel.Lemmas.getElem_runInPlace (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) (i : Fin (ins.get j).size) :
    (k.runInPlace params ins gdims j h hs)[i]
      = Stores.run (ins.get j).size (k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
          (initFn (ins.get j).tensor) i.val := by
  rw [runInPlace_eq, Kernel.Lemmas.getElem_evalTensor]

/-- **An entry of an update in place, at a destination**: a store of the launch to the position `d` of the
buffer gives the entry `d` of the result (the launch is independent, so it is the only store there). -/
theorem Kernel.Lemmas.getElem_runInPlace_of_store (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) (j : Var k.sig.bufs .real)
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims (ins.get j).size)
    (hs : k.InPlace params (Ins.views k.sig.bufs ins) gdims j.idx (ins.get j).size) (d : Nat) (x : R)
    (hd : d < (ins.get j).size)
    (hw : ((d : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    (k.runInPlace params ins gdims j h hs)[(⟨d, hd⟩ : Fin (ins.get j).size)] = x := by
  rw [getElem_runInPlace]
  exact Stores.Lemmas.run_eq_writer (Kernel.Lemmas.independent_out h) _ hw
    ⟨Int.natCast_nonneg _, by show (d : Int) < ((ins.get j).size : Int); exact_mod_cast hd⟩

/-- The launch that returns every output, in place, computes the reference from the contents of the buffers and
of the given tensors, in every instance. -/
theorem Kernel.Lemmas.runAllInPlace_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) :
    k.runAllInPlace params ins gdims ds inits h hs = k.evalAll params ins gdims (OutDecl.outs ins ds inits) :=
  KernelOps.launch_eq k params ins gdims ds inits h hs

/-- **The launch in place is the launch from the contents before it**: `Kernel.runAll` with the tensors of the
buffers as the initial contents of the outputs that are stored in them. -/
theorem Kernel.Lemmas.runAllInPlace_eq_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) :
    k.runAllInPlace params ins gdims ds inits h hs = k.runAll params ins gdims (OutDecl.outs ins ds inits) h := by
  rw [runAllInPlace_eq, Kernel.Lemmas.runAll_eq]

/-- **An entry of an output of a launch that returns every output, in place**: the stores of the launch to that
output in the sequential order, from its contents before the launch (`OutDecl.outs`: the given tensor, or the
tensor of the buffer that is its storage). -/
theorem Kernel.Lemmas.getElem_runAllInPlace (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ds : List (OutDecl k.sig.bufs)) (inits : OutDecl.Inits R ds)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims (OutDecl.sizes ins ds))
    (hs : k.InPlaceAll params ins gdims ds) (j : Fin (OutDecl.sizes ins ds).length)
    (i : Fin (OutDecl.sizes ins ds)[j.val]) :
    ((k.runAllInPlace params ins gdims ds inits h hs).get j)[i]
      = Stores.run (OutDecl.sizes ins ds)[j.val] (k.outStores params (Ins.views k.sig.bufs ins) gdims j.val)
          (initFn ((OutDecl.outs ins ds inits).get j)) i.val := by
  rw [runAllInPlace_eq, Kernel.Lemmas.get_evalAll, Kernel.Lemmas.getElem_evalTensorAt]

/-! ### An update in place of a tensor of small arrays -/

/-- The scalar `c` of the element `i` is inside the flat storage of `m` elements of `w` scalars. -/
theorem Lemmas.scalarPos_lt {w m i c : Nat} (hi : i < m) (hc : c < w) : w * i + c < m * w := by
  rw [Nat.mul_comm w i]
  exact Nat.mul_add_lt_mul_of_lt_of_lt_right hi hc

omit [ROps R] [KernelOps R] in
/-- **The scalar `c` of the element `i` of a tensor of small arrays over a flat storage** is the scalar
`s.numel * i + c` of the storage. -/
theorem Lemmas.getFlat_getElem_ofFlat {m : Nat} {r : Rank} {s : Shape r} (t : Tensor R (Fin (m * s.numel)))
    (i : Fin m) (c : Fin s.numel) :
    SmallTensor.getFlat (Tensor.ofFlat t : Tensor (SmallTensor R s) (Fin m))[i] c
      = t[(⟨s.numel * i.val + c.val, Lemmas.scalarPos_lt i.isLt c.isLt⟩ : Fin (m * s.numel))] := by
  show (Tensor.ofFlat t : Tensor (SmallTensor R s) (Fin m))[i][SmallTensor.unflatten c] = _
  rw [SmallTensor.Lemmas.get_getElem_eq_array_get, Tensor.Lemmas.getElem_fin_eq_getElem_nat]
  refine (Tensor.Lemmas.get_data_eq_getElem_flat (Tensor.ofFlat t : Tensor (SmallTensor R s) (Fin m)) _ _).trans ?_
  exact Tensor.Lemmas.getElem_nat_congr t (by rw [Nat.mul_comm]; rfl) _ _

/-- The update in place of a tensor of small arrays computes the reference from the flat storage of the buffer,
in every instance. -/
theorem Kernel.Lemmas.runInPlaceArr_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {r : Rank} {s : Shape r} (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims ((ins.get j).size * s.numel))
    (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) gdims s.numel j.idx ((ins.get j).size * s.numel)) :
    k.runInPlaceArr params ins gdims j h hs = Tensor.ofFlat (k.evalTensor params ins gdims (ins.get j).flat) :=

  congrArg (fun t : Outs R (OutDecl.sizes ins [.bufArr j]) =>
      (Tensor.ofFlat t.1 : Tensor (SmallTensor R s) (Fin (ins.get j).size)))
    (KernelOps.launch_eq k params ins gdims [.bufArr j] () h ⟨⟨hs, trivial⟩, List.nodup_singleton _⟩)

/-- **The update in place of a tensor of small arrays is the launch from its flat storage**, read as small
arrays again: a theorem about `Kernel.run` is one about `Kernel.runInPlaceArr`. -/
theorem Kernel.Lemmas.runInPlaceArr_eq_run (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {r : Rank} {s : Shape r} (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims ((ins.get j).size * s.numel))
    (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) gdims s.numel j.idx ((ins.get j).size * s.numel)) :
    k.runInPlaceArr params ins gdims j h hs = Tensor.ofFlat (k.run params ins gdims (ins.get j).flat h) := by
  rw [runInPlaceArr_eq, Kernel.Lemmas.run_eq]

/-- **A scalar of an element of an update in place of a tensor of small arrays**: the stores of the launch to
its first output in the sequential order, from the flat storage of the buffer before the launch, at the scalar
`s.numel * i + c`. -/
theorem Kernel.Lemmas.getFlat_runInPlaceArr (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {r : Rank} {s : Shape r} (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims ((ins.get j).size * s.numel))
    (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) gdims s.numel j.idx ((ins.get j).size * s.numel))
    (i : Fin (ins.get j).size) (c : Fin s.numel) :
    SmallTensor.getFlat (k.runInPlaceArr params ins gdims j h hs)[i] c
      = Stores.run ((ins.get j).size * s.numel) (k.outStores params (Ins.views k.sig.bufs ins) gdims 0)
          (initFn (ins.get j).flat) (s.numel * i.val + c.val) := by
  rw [runInPlaceArr_eq, Lemmas.getFlat_getElem_ofFlat, Kernel.Lemmas.getElem_evalTensor]

/-- **A scalar of an element of an update in place of a tensor of small arrays, at a destination**: a store of
the launch to the scalar `s.numel * i + c` of the storage gives the scalar `c` of the element `i`. -/
theorem Kernel.Lemmas.getFlat_runInPlaceArr_of_store (k : Kernel) (params : Env R k.sig.params)
    (ins : Ins R k.sig.bufs) (gdims : List Nat) {r : Rank} {s : Shape r} (j : Var k.sig.bufs (.arr s))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims ((ins.get j).size * s.numel))
    (hs : k.InPlaceW params (Ins.views k.sig.bufs ins) gdims s.numel j.idx ((ins.get j).size * s.numel))
    (i : Fin (ins.get j).size) (c : Fin s.numel) (x : R)
    (hw : (((s.numel * i.val + c.val : Nat) : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    SmallTensor.getFlat (k.runInPlaceArr params ins gdims j h hs)[i] c = x := by
  rw [getFlat_runInPlaceArr]
  exact Stores.Lemmas.run_eq_writer (Kernel.Lemmas.independent_out h) _ hw
    ⟨Int.natCast_nonneg _, by
      show ((s.numel * i.val + c.val : Nat) : Int) < (((ins.get j).size * s.numel : Nat) : Int)
      exact_mod_cast Lemmas.scalarPos_lt i.isLt c.isLt⟩

end Tensor

end NumLean.KernelLang
