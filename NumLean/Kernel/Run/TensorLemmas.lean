module

public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.Tensor
public import NumLean.Kernel.Run.Internal.GroupState
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Lemmas about work-group programs on tensors

In the namespace `Prog.Lemmas`:

* `raceFree_of_allSteps`: **a program whose steps are all safe is race-free**, from any state. So the stores to
  shared arrays are checked step by step, without running the program;
* `sharedKeysAll_eq`: the destinations of the stores to shared arrays, by indices (it computes on a concrete list);
* `stepSafe_of_noShared`: a step that stores to no shared array is safe (decided from the statement);
* `stepSafe_of_disjoint`: a step is safe when the destinations of one work item are different from each other and
  from those of every other work item;
* `out_eval_of_noOut`: a program without stores to the outputs leaves them as they are;
* `eval_forRange_inv`: the invariant of a loop of the group, by the number of iterations; `pv_eval_step`: the
  private variables after a step;
* `size_sh_eval`: a program does not change the size of a shared array;
* `get_sh_step`: **what a shared array holds after a step**, the value of the last store that goes to the location
  (`Write.valueAt`); `valueAt_of_forall` (the unique writer) and `valueAt_of_none` compute it.

In the namespace `Kernel.Lemmas`, for the launch into fresh outputs: `runNew_eq_run`, `runAllNew_eq_runAll` (it is
the launch from zeros), `runNewCovered_eq_runNew` (the launch with the proof that it stores entirely is that
launch), `getElem_runNew_of_store`, `getElem_runAllNew`, `run_eq_runNew_of_covers` (a launch that
stores to every location does not depend on the initial contents).

`Stores.Lemmas.independent_flatMap`: lists of stores indexed by a list (the groups, the work items) are independent
together when each is and a destination determines the index.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-- **A program whose steps are all safe is race-free**, from any state. -/
theorem raceFree_of_allSteps (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (w : Prog S shared d Γ)
    (h : w.AllSteps (fun s => Stmt.StepSafe lsize gdims params bufs g s)) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ), w.RaceFree lsize gdims params bufs g δ st := by
  induction w with
  | skip => intro δ st; trivial
  | seq a b iha ihb => intro δ st; exact ⟨iha h.1 δ st, ihb h.2 δ _⟩
  | step s =>
    intro δ st
    have hs := h δ st.sh st.pv
    simp only [Prog.RaceFree, Write.sharedKeys]
    rw [← List.filter_flatMap]
    exact hs.filter _
  | letMut e rest ih => intro δ st; exact ih h δ _
  | forRange lo hi body ih => intro δ st k _; exact ih h _ _

/-- **A step that stores to no shared array is safe.** `Stmt.sharedStores` is computed from the statement, so the
hypothesis is proved by `rfl` or `by decide`. -/
theorem stepSafe_of_noShared (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (h : s.sharedStores = []) :
    Stmt.StepSafe lsize gdims params bufs g s := by
  intro δ sh pv
  have e : ∀ lid : Fin lsize,
      Write.sharedKeysAll (s.writes (wctx gdims params bufs g δ sh lid.val) pv[lid]) = [] := by
    intro lid
    refine List.filterMap_eq_nil_iff.mpr fun w hw => ?_
    cases hs : Var.split shared w.target with
    | inr _ => rfl
    | inl u =>
      exfalso
      have hlt := Var.Lemmas.split_inl shared w.target u hs
      have hm := Stmt.Lemmas.writes_target_mem _ s _ w hw
      have : w.target.idx ∈ s.sharedStores := by
        unfold Stmt.sharedStores
        rw [List.mem_eraseDups, List.mem_filter]
        exact ⟨hm, by simpa using hlt⟩
      rw [h] at this
      cases this
  have e' : ((List.finRange lsize).flatMap fun lid =>
      Write.sharedKeysAll (s.writes (wctx gdims params bufs g δ sh lid.val) pv[lid])) = [] :=
    List.flatMap_eq_nil_iff.mpr fun lid _ => e lid
  rw [e']
  exact List.nodup_nil

/-- A step is safe when the destinations of one work item are different from each other, and a destination
determines the work item. -/
theorem stepSafe_of_disjoint (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ)
    (h1 : ∀ (δ : Env R (counters d)) (sh : Bufs R shared) (ρ : Env R Γ) (lid : Fin lsize),
      (Write.sharedKeysAll (s.writes (wctx gdims params bufs g δ sh lid.val) ρ)).Nodup)
    (h2 : ∀ (δ : Env R (counters d)) (sh : Bufs R shared) (ρ ρ' : Env R Γ) (lid lid' : Fin lsize) (k : Nat × Int),
      k ∈ Write.sharedKeysAll (s.writes (wctx gdims params bufs g δ sh lid.val) ρ) →
      k ∈ Write.sharedKeysAll (s.writes (wctx gdims params bufs g δ sh lid'.val) ρ') → lid = lid') :
    Stmt.StepSafe lsize gdims params bufs g s := by
  intro δ sh pv
  rw [List.nodup_flatMap]
  refine ⟨fun lid _ => h1 δ sh _ lid, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange lsize) fun lid _ lid' _ hne => ?_
  intro k hk hk'
  exact hne (h2 δ sh _ _ lid lid' k hk hk')

end Prog.Lemmas

/-- Lists of stores, one per element of a list without duplicates, are independent together when each is and a
destination inside the output determines the element. -/
theorem Stores.Lemmas.independent_flatMap {α ι : Type} {m : Nat} (l : List ι) (f : ι → List (Int × α))
    (hl : l.Nodup) (h1 : ∀ i ∈ l, Stores.Independent m (f i))
    (h2 : ∀ i ∈ l, ∀ j ∈ l, ∀ a ∈ f i, ∀ b ∈ f j, Stores.InB m a.1 → a.1 = b.1 → i = j) :
    Stores.Independent m (l.flatMap f) := by
  unfold Stores.Independent
  rw [List.filter_flatMap, List.map_flatMap, List.nodup_flatMap]
  refine ⟨fun i hi => h1 i hi, ?_⟩
  refine List.Nodup.pairwise_of_forall_ne hl fun i hi j hj hne => ?_
  intro d hd hd'
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hd
  obtain ⟨b, hb, hab⟩ := List.mem_map.mp hd'
  have ha' := List.mem_filter.mp ha
  have hb' := List.mem_filter.mp hb
  exact hne (h2 i hi j hj a ha'.1 b hb'.1 (by simpa using ha'.2) hab.symm)

/-- Nested lists of a table, as the list over the pairs. -/
theorem Lemmas.flatMap_flatMap_product {α β γ : Type} (l₁ : List α) (l₂ : List β) (f : α → β → List γ) :
    (l₁.flatMap fun a => l₂.flatMap fun b => f a b) = (l₁ ×ˢ l₂).flatMap fun p => f p.1 p.2 := by
  simp [SProd.sprod, List.product, List.flatMap_assoc, List.flatMap_map]

/-- Stores given one per index under a condition are independent when the destination determines the index. -/
theorem Stores.Lemmas.independent_flatMap_ite {α ι : Type} {m : Nat} (l : List ι) (hl : l.Nodup) (c : ι → Prop)
    [DecidablePred c] (d : ι → Int) (x : ι → α)
    (hinj : ∀ i ∈ l, ∀ j ∈ l, c i → c j → d i = d j → i = j) :
    Stores.Independent m (l.flatMap fun i => if c i then [(d i, x i)] else []) := by
  refine Stores.Lemmas.independent_flatMap l _ hl (fun i _ => ?_) (fun i hi j hj a ha b hb _ hab => ?_)
  · unfold Stores.Independent
    refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
    split <;> simp
  · split at ha
    · split at hb
      · rw [List.mem_singleton.mp ha, List.mem_singleton.mp hb] at hab
        exact hinj i hi j hj ‹_› ‹_› hab
      · cases hb
    · cases ha
/-- A step that stores only to outputs stores to no shared array. -/
theorem Prog.Lemmas.sharedStores_eq_nil {S : Sig} {shared : List Ty} {d : Nat} {Γ : List Ty}
    (s : Stmt (wsig S shared d) Γ) (h : s.storesTo.all (fun x => !decide (x < shared.length)) = true) :
    s.sharedStores = [] := by
  unfold Stmt.sharedStores
  have : s.storesTo.filter (fun x => decide (x < shared.length)) = [] := by
    refine List.filter_eq_nil_iff.mpr fun x hx => ?_
    have := List.all_eq_true.mp h x hx
    simpa using this
  rw [this]
  rfl

/-- **An entry of the result of a launch**: a store of the launch to the position `d` of the output gives the
entry `d` of the result of `Kernel.run` (the launch is independent, so it is the only store there). -/
theorem Kernel.Lemmas.getElem_run_of_store {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type}
    [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs] [ArrayType Rs R] [KernelOps R] (k : Kernel)
    (params : Env R k.sig.params) (ins : Ins R k.sig.bufs) (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) (d : Nat) (x : R) (hd : d < m)
    (hw : ((d : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    (k.run params ins gdims init h)[(⟨d, hd⟩ : Fin m)] = x := by
  unfold Kernel.run
  rw [KernelOps.run_eq]
  unfold Kernel.evalTensor
  rw [Tensor.Lemmas.getElem_ofFn, Stores.Lemmas.runArray_getD]
  have key := Stores.Lemmas.run_eq_writer h.2
    (fun j => (Array.ofFn fun j : Fin m => init[j]).getD j init[(⟨d, hd⟩ : Fin m)]) hw
    ⟨Int.natCast_nonneg _, by show (d : Int) < (m : Int); exact_mod_cast hd⟩
  simpa using key

/-! ### Every output of a launch -/

section AllOutputs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The independence of a launch with one output is the independence for every output of the launch with the one
output. -/
theorem Kernel.Lemmas.independent_iff_independentAll (k : Kernel) (params : Env R k.sig.params)
    (bufs : Bufs R k.sig.bufs) (gdims : List Nat) (m : Nat) :
    k.Independent params bufs gdims m ↔ k.IndependentAll params bufs gdims [m] := by
  refine ⟨fun h => ⟨h.1, fun j hj => ?_⟩, fun h => ⟨h.1, h.2 0 (by simp)⟩⟩
  have : j = 0 := by simpa using hj
  subst this
  exact h.2

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- Independence for every output, from the race-freedom and the independence of each output. -/
theorem Kernel.Lemmas.independentAll_cons (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (ms : List Nat)
    (hrace : ∀ g, g < axesSize gdims →
      k.body.RaceFree k.lsize gdims params bufs g () k.initState)
    (h : ∀ (j : Nat) (hj : j < (m :: ms).length), Stores.Independent (m :: ms)[j] (k.outStores params bufs gdims j)) :
    k.IndependentAll params bufs gdims (m :: ms) := ⟨hrace, h⟩

/-- The output number `0` is the launch with one output. -/
theorem Kernel.Lemmas.evalTensorAt_zero (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) :
    k.evalTensorAt params ins gdims 0 init = k.evalTensor params ins gdims init := rfl

/-- **An entry of the reference for the output number `j`**: the stores of the launch to that output in the
sequential order, from the contents of `init`. -/
theorem Kernel.Lemmas.getElem_evalTensorAt (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (j : Nat) {m : Nat} (init : Tensor R (Fin m)) (i : Fin m) :
    (k.evalTensorAt params ins gdims j init)[i]
      = Stores.run m (k.outStores params (Ins.views k.sig.bufs ins) gdims j) (initFn init) i.val := by
  unfold Kernel.evalTensorAt
  rw [Tensor.Lemmas.getElem_ofFn, Stores.Lemmas.runArray_getD]
  simp only [Array.size_ofFn]
  apply Stores.Lemmas.run_congr_at
  simp [initFn, Array.getD]

/-- The tensor of the output number `j` of the reference from the output `j0` on. -/
theorem Kernel.Lemmas.get_evalFrom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : ∀ (j0 : Nat) {ms : List Nat} (inits : Outs R ms) (j : Fin ms.length),
    (k.evalFrom params ins gdims j0 inits).get j = k.evalTensorAt params ins gdims (j0 + j.val) (inits.get j)
  | _, [], _, j => j.elim0
  | _, _ :: _, (_, _), ⟨0, _⟩ => rfl
  | j0, _ :: _, (_, ts), ⟨j + 1, h⟩ => by
    have := get_evalFrom k params ins gdims (j0 + 1) ts ⟨j, Nat.lt_of_succ_lt_succ h⟩
    show (k.evalFrom params ins gdims (j0 + 1) ts).get ⟨j, _⟩ = _
    rw [this]
    show k.evalTensorAt params ins gdims (j0 + 1 + j) _ = k.evalTensorAt params ins gdims (j0 + (j + 1)) _
    rw [Nat.add_assoc, Nat.add_comm 1 j]
    rfl

/-- **The tensor of the output number `j` of the reference for every output.** -/
theorem Kernel.Lemmas.get_evalAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms) (j : Fin ms.length) :
    (k.evalAll params ins gdims inits).get j = k.evalTensorAt params ins gdims j.val (inits.get j) := by
  unfold Kernel.evalAll
  rw [get_evalFrom, Nat.zero_add]

variable [KernelOps R]

/-- The launch that returns every output computes the reference, in every instance. -/
theorem Kernel.Lemmas.runAll_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAll params ins gdims inits h = k.evalAll params ins gdims inits :=
  KernelOps.runAll_eq k params ins gdims inits h

/-- **An entry of an output of a launch that returns every output**: the stores of the launch to that output in
the sequential order, from the contents of its initial tensor. -/
theorem Kernel.Lemmas.getElem_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) (j : Fin ms.length) (i : Fin ms[j.val]) :
    ((k.runAll params ins gdims inits h).get j)[i]
      = Stores.run ms[j.val] (k.outStores params (Ins.views k.sig.bufs ins) gdims j.val) (initFn (inits.get j)) i.val := by
  rw [runAll_eq, get_evalAll, getElem_evalTensorAt]

/-- **The launch with one output is the first output of the launch that returns every output.** -/
theorem Kernel.Lemmas.run_eq_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.run params ins gdims init h
      = (k.runAll params ins gdims (ms := [m]) (init, ())
          ((independent_iff_independentAll k params _ gdims m).mp h)).1 := by
  rw [runAll_eq]
  exact KernelOps.run_eq k params ins gdims init h

/-! ### A launch into fresh outputs -/

/-- **The launch into a fresh output is the launch from the tensor of zeros**, in every instance. A theorem about
`Kernel.run` (for every initial tensor) is a theorem about `Kernel.runNew` by this rewrite. -/
theorem Kernel.Lemmas.runNew_eq_run (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.runNew params ins gdims m h = k.run params ins gdims (Tensor.replicate 0) h :=
  (KernelOps.runNew k params ins gdims m h).2.trans (KernelOps.run_eq k params ins gdims _ h).symm

/-- The launch into a fresh output computes the reference from the tensor of zeros, in every instance. -/
theorem Kernel.Lemmas.runNew_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.runNew params ins gdims m h = k.evalTensor params ins gdims (Tensor.replicate 0) :=
  (KernelOps.runNew k params ins gdims m h).2

/-- **The launch into a fresh output that it stores entirely is the launch into a fresh output**, in every
instance: both compute the reference from the tensor of zeros. -/
theorem Kernel.Lemmas.runNewCovered_eq_runNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    k.runNewCovered params ins gdims m h hc = k.runNew params ins gdims m h :=
  (KernelOps.runNewCovered k params ins gdims m h hc).2.trans (KernelOps.runNew k params ins gdims m h).2.symm

/-- **An entry of the result of a launch into a fresh output**: a store of the launch to the position `d` gives
the entry `d` (`Kernel.Lemmas.getElem_run_of_store` for `Kernel.runNew`). -/
theorem Kernel.Lemmas.getElem_runNew_of_store (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) (d : Nat) (x : R)
    (hd : d < m) (hw : ((d : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    (k.runNew params ins gdims m h)[(⟨d, hd⟩ : Fin m)] = x := by
  rw [runNew_eq_run]
  exact getElem_run_of_store k params ins gdims _ h d x hd hw

/-- **The result of a launch does not depend on the initial contents when the launch stores to every
location**: then it is the launch into a fresh output. The hypothesis gives, for every position of the output, a
store of the launch that goes there. -/
theorem Kernel.Lemmas.run_eq_runNew_of_covers (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    k.run params ins gdims init h = k.runNew params ins gdims m h := by
  ext d
  obtain ⟨x, hx⟩ := hc d
  rw [getElem_run_of_store k params ins gdims init h d.val x d.isLt hx,
    getElem_runNew_of_store k params ins gdims m h d.val x d.isLt hx]

/-- **The launch into fresh outputs that returns every output is the launch from tensors of zeros**, in every
instance. -/
theorem Kernel.Lemmas.runAllNew_eq_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAllNew params ins gdims ms h = k.runAll params ins gdims (Outs.zeros ms) h :=
  (KernelOps.runAllNew k params ins gdims ms h).2.trans (KernelOps.runAll_eq k params ins gdims _ h).symm

/-- The contents of the tensor of zeros, by position: zero. -/
theorem Lemmas.initFn_replicate_zero (m : Nat) :
    initFn (Tensor.replicate (0 : R) : Tensor R (Fin m)) = fun _ => 0 := by
  funext p
  unfold initFn
  split
  · exact Tensor.Lemmas.getElem_replicate _ _
  · rfl

/-- The tensor of zeros of an output of `Outs.zeros`. -/
theorem Lemmas.get_outs_zeros : ∀ (ms : List Nat) (j : Fin ms.length),
    (Outs.zeros (R := R) ms).get j = Tensor.replicate 0
  | _ :: _, ⟨0, _⟩ => rfl
  | _ :: ms, ⟨j + 1, h⟩ => Lemmas.get_outs_zeros ms ⟨j, Nat.lt_of_succ_lt_succ h⟩

/-- **An entry of an output of a launch into fresh outputs**: the stores of the launch to that output in the
sequential order, from zeros. -/
theorem Kernel.Lemmas.getElem_runAllNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms)
    (j : Fin ms.length) (i : Fin ms[j.val]) :
    ((k.runAllNew params ins gdims ms h).get j)[i]
      = Stores.run ms[j.val] (k.outStores params (Ins.views k.sig.bufs ins) gdims j.val) (fun _ => 0) i.val := by
  rw [runAllNew_eq_runAll, getElem_runAll, Lemmas.get_outs_zeros, Lemmas.initFn_replicate_zero]

end AllOutputs

end NumLean.KernelLang
