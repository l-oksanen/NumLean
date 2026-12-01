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
* `eval_skip`, `eval_seq`, `eval_letMut`: `Prog.eval` at the constructors; `out_eval_letMut`, `out_eval_step`: the stores to the
  outputs after a declaration and after a step;
* `out_eval_of_noOut`: a program without stores to the outputs leaves them as they are;
* `eval_forRange_inv`: the invariant of a loop of the group, by the number of iterations; `pv_eval_step`: the
  private variables after a step;
* `size_sh_eval`: a program does not change the size of a shared array;
* `get_sh_step`: **what a shared array holds after a step**, the value of the last store that goes to the location
  (`Write.valueAt`); `valueAt_of_forall` (the unique writer) and `valueAt_of_none` compute it;
  `foldl_applyShared`: the stores of the elements of a list, one after the other.

The lemmas about the state of a group are proved in `Run/Internal/GroupState.lean`.

In the namespace `Kernel.Lemmas`:

* `independent_of`, `independent_out`: `Kernel.Independent` (independence for the one output `0`) from and to
  the race-freedom and the independence of the stores to the output `0`; `independentAll_cons`;
* `getElem_evalTensorAt`, `getElem_evalTensor`, `get_evalAll`: the entries of the reference;
* **the laws of the launches**, in every instance: `run_eq`, `runAll_eq` (`OutDecl.Lemmas.ofFresh_evalFrom`),
  `runNew_eq`, `runAllNew_eq`; `getElem_run_of_store`, `getElem_runAll`, `run_eq_runAll`;
* for the launch into fresh outputs: `runNew_eq_run`, `runAllNew_eq_runAll` (it is the launch from zeros),
  `runNewCovered_eq_runNew` (the launch with the proof that it stores entirely is that launch),
  `evalTensor_init_irrel` (the reference of a launch that stores entirely does not depend on the initial contents),
  `getElem_runNew_of_store`, `getElem_runAllNew`, `run_eq_runNew_of_covers` (a launch that stores to every
  location does not depend on the initial contents).

`Stores.Lemmas.independent_flatMap`: lists of stores indexed by a list (the groups, the work items) are independent
together when each is and a destination determines the index.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

/-! ### The state of a group, step by step (proved in `Run/Internal/GroupState.lean`) -/

omit [ROps R] in
/-- **The destinations of the stores to shared arrays, by indices**: the stores whose buffer is one of the first
`shared.length` writable buffers, each with the position of its buffer and its index. On a concrete list of stores
this computes by `simp [Var.idx]`. -/
theorem sharedKeysAll_eq (ws : List (Write R (shared ++ S.outs))) :
    Write.sharedKeysAll ws
      = (ws.filter fun w => decide (w.target.idx < shared.length)).map fun w => (w.target.idx, w.idx) :=
  Internal.sharedKeysAll_eq ws

theorem eval_skip (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    (Prog.skip : Prog S shared d Γ).eval lsize gdims params bufs g δ st = st :=
  Internal.eval_skip lsize gdims params bufs g δ st

theorem eval_seq (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (a b : Prog S shared d Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    (Prog.seq a b).eval lsize gdims params bufs g δ st
      = b.eval lsize gdims params bufs g δ (a.eval lsize gdims params bufs g δ st) :=
  Internal.eval_seq lsize gdims params bufs g a b δ st

/-- The private variables after a step: every work item runs the statement on its own, with the shared arrays of
the beginning of the step. -/
theorem pv_eval_step (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ)
    (lid : Nat) (h : lid < lsize) :
    ((Prog.step s).eval lsize gdims params bufs g δ st).pv[lid]
      = s.eval (wctx gdims params bufs g δ st.sh lid) st.pv[lid] :=
  Internal.pv_eval_step lsize gdims params bufs g s δ st lid h

/-- **The invariant of a loop of the group, by the number of iterations**: with `l` and `h` the values of the
bounds, what holds before the loop for `0` and is carried from `k` to `k + 1` by the iteration with the counter
`l + k` holds after the loop for `(h - l).toNat`. -/
theorem eval_forRange_inv (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (lo hi : Expr (usig S d) [] .int) (body : Prog S shared (d + 1) Γ) (δ : Env R (counters d))
    (st : GroupState R shared S.outs lsize Γ) (P : Nat → GroupState R shared S.outs lsize Γ → Prop) (h0 : P 0 st)
    (hs : ∀ k st', k < ((hi.eval (uctx gdims params bufs g δ) () : Int)
          - (lo.eval (uctx gdims params bufs g δ) () : Int)).toNat → P k st' →
        P (k + 1) (body.eval lsize gdims params bufs g
          (((lo.eval (uctx gdims params bufs g δ) () : Int) + k, δ)) st')) :
    P ((hi.eval (uctx gdims params bufs g δ) () : Int) - (lo.eval (uctx gdims params bufs g δ) () : Int)).toNat
      ((Prog.forRange lo hi body).eval lsize gdims params bufs g δ st) :=
  Internal.eval_forRange_inv lsize gdims params bufs g lo hi body δ st P h0 hs

/-- A private variable: the rest runs with it, then it goes out of scope. -/
theorem eval_letMut (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} {τ : Ty} (e : Expr (wsig S shared d) Γ τ) (rest : Prog S shared d (τ :: Γ))
    (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    (Prog.letMut e rest).eval lsize gdims params bufs g δ st
      = { rest.eval lsize gdims params bufs g δ
            { st with pv := Vector.ofFn fun lid : Fin lsize =>
                (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) } with
          pv := (rest.eval lsize gdims params bufs g δ
            { st with pv := Vector.ofFn fun lid : Fin lsize =>
                (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }).pv.map (·.2) } :=
  Internal.eval_letMut lsize gdims params bufs g e rest δ st

/-- The stores to the outputs after a private variable is declared: those of the rest, from the state with the
variable. -/
theorem out_eval_letMut (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} {τ : Ty} (e : Expr (wsig S shared d) Γ τ) (rest : Prog S shared d (τ :: Γ))
    (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    ((Prog.letMut e rest).eval lsize gdims params bufs g δ st).out
      = (rest.eval lsize gdims params bufs g δ
          { st with pv := Vector.ofFn fun lid : Fin lsize =>
              (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }).out :=
  Internal.out_eval_letMut lsize gdims params bufs g e rest δ st

/-- The stores to the outputs after a step: those before it, then those the work items issue in the step, in the
order of the local index. -/
theorem out_eval_step (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    ((Prog.step s).eval lsize gdims params bufs g δ st).out
      = st.out ++ (List.finRange lsize).flatMap fun lid =>
          Write.toOuts (S := S) (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) :=
  Internal.out_eval_step lsize gdims params bufs g s δ st

/-- **A program without stores to the outputs leaves the stores to the outputs as they are.** `Prog.noOut` is
computed from the program, so the hypothesis is proved by `rfl` or `by decide`. -/
theorem out_eval_of_noOut (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (w : Prog S shared d Γ) (h : w.noOut = true) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ),
      (w.eval lsize gdims params bufs g δ st).out = st.out :=
  Internal.out_eval_of_noOut lsize gdims params bufs g w h

omit [ROps R] in
/-- The stores of the elements of a list, one after the other. -/
theorem foldl_applyShared {ι : Type} (f : ι → List (Write R (shared ++ S.outs))) (l : List ι) :
    ∀ sh : Bufs R shared, l.foldl (fun sh i => Write.applyShared sh (f i)) sh = Write.applyShared sh (l.flatMap f) :=
  Internal.foldl_applyShared f l

/-- **What a shared array holds after a step**: at a position inside the array, the value of the last store of
the step that goes there (`Write.valueAt` of the stores of all work items, in the order of the local index), and
the value before the step when there is none. The sizes do not change. -/
theorem get_sh_step (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ)
    {τ : Ty} (v : Var shared τ) (p : Nat) (hp : p < (Bufs.get v st.sh).size) :
    (Bufs.get v ((Prog.step s).eval lsize gdims params bufs g δ st).sh).size = (Bufs.get v st.sh).size ∧
    (Bufs.get v ((Prog.step s).eval lsize gdims params bufs g δ st).sh).get p
      = Write.valueAt v p ((Bufs.get v st.sh).get p)
          ((List.finRange lsize).flatMap fun lid => s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) :=
  Internal.get_sh_step lsize gdims params bufs g s δ st v p hp

/-- **A program does not change the size of a shared array.** -/
theorem size_sh_eval (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {τ : Ty}
    (v : Var shared τ) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ),
      (Bufs.get v (w.eval lsize gdims params bufs g δ st).sh).size = (Bufs.get v st.sh).size :=
  Internal.size_sh_eval lsize gdims params bufs g v w

omit [ROps R] in
/-- No store of the list goes to the location: it keeps its value. -/
theorem valueAt_of_none {τ : Ty} (v : Var shared τ) (p : Nat) (ws : List (Write R (shared ++ S.outs)))
    (h : ∀ w ∈ ws, Write.at? v p w = none) (old : τ.denote R) : Write.valueAt v p old ws = old :=
  Internal.valueAt_of_none v p ws h old

omit [ROps R] in
/-- **The unique writer**: when some store of the list goes to the location and every store that goes there has
the value `x`, the location holds `x`. -/
theorem valueAt_of_forall {τ : Ty} (v : Var shared τ) (p : Nat) (ws : List (Write R (shared ++ S.outs)))
    (x : τ.denote R) (h : ∀ w ∈ ws, ∀ y, Write.at? v p w = some y → y = x)
    (hex : ∃ w ∈ ws, (Write.at? v p w).isSome) (old : τ.denote R) : Write.valueAt v p old ws = x :=
  Internal.valueAt_of_forall v p ws x h hex old

/-! ### Race freedom -/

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

/-! ### Independence -/

section AllOutputs

variable {R Rs : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [HasDefaultFlatRepr R Rs]
  [ArrayType Rs R]

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- **Independence of a launch with one output**, from the race-freedom and the independence of the stores to
the output `0`. -/
theorem Kernel.Lemmas.independent_of {k : Kernel} {params : Env R k.sig.params} {bufs : Bufs R k.sig.bufs}
    {gdims : List Nat} {m : Nat}
    (hrace : ∀ g, g < axesSize gdims → k.body.RaceFree k.lsize gdims params bufs g () k.initState)
    (h : Stores.Independent m (k.outStores params bufs gdims 0)) :
    k.Independent params bufs gdims m :=
  ⟨hrace, fun j hj => by
    have : j = 0 := by simpa using hj
    subst this
    exact h⟩

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- The stores of an independent launch to its output `0` are independent. -/
theorem Kernel.Lemmas.independent_out {k : Kernel} {params : Env R k.sig.params} {bufs : Bufs R k.sig.bufs}
    {gdims : List Nat} {m : Nat} (h : k.Independent params bufs gdims m) :
    Stores.Independent m (k.outStores params bufs gdims 0) :=
  h.2 0 (by simp)

omit [HasDefaultFlatRepr R Rs] [ArrayType Rs R] in
/-- Independence for every output, from the race-freedom and the independence of each output. -/
theorem Kernel.Lemmas.independentAll_cons (k : Kernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (ms : List Nat)
    (hrace : ∀ g, g < axesSize gdims →
      k.body.RaceFree k.lsize gdims params bufs g () k.initState)
    (h : ∀ (j : Nat) (hj : j < (m :: ms).length), Stores.Independent (m :: ms)[j] (k.outStores params bufs gdims j)) :
    k.IndependentAll params bufs gdims (m :: ms) := ⟨hrace, h⟩

/-! ### The reference -/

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

/-- **An entry of the reference**: the stores of the launch to its output `0` in the sequential order, from the
contents of `init`. -/
theorem Kernel.Lemmas.getElem_evalTensor (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m)) (i : Fin m) :
    (k.evalTensor params ins gdims init)[i]
      = Stores.run m (k.outStores params (Ins.views k.sig.bufs ins) gdims 0) (initFn init) i.val :=
  Kernel.Lemmas.getElem_evalTensorAt k params ins gdims 0 init i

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

/-- The reference for outputs declared `OutDecl.fresh`, read back as outputs of their sizes, is the reference
from the given tensors. -/
theorem OutDecl.Lemmas.ofFresh_evalFrom (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) : ∀ (j0 : Nat) {ms : List Nat} (inits : Outs R ms),
    OutDecl.ofFresh ins (k.evalFrom params ins gdims j0
        (OutDecl.outs ins (ms.map OutDecl.fresh) (OutDecl.freshInits inits)))
      = k.evalFrom params ins gdims j0 inits
  | _, [], _ => rfl
  | j0, _ :: _, (t, ts) => by
    show (k.evalTensorAt params ins gdims j0 t, OutDecl.ofFresh ins (k.evalFrom params ins gdims (j0 + 1)
      (OutDecl.outs ins (List.map OutDecl.fresh _) (OutDecl.freshInits ts)))) = _
    rw [OutDecl.Lemmas.ofFresh_evalFrom k params ins gdims (j0 + 1) ts]
    rfl

/-- **The reference does not depend on the initial contents when the launch stores to every location** of its
output (`hc`): every entry is the value of the store that goes there. -/
theorem Kernel.Lemmas.evalTensor_init_irrel (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (a b : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    k.evalTensor params ins gdims a = k.evalTensor params ins gdims b := by
  ext d
  obtain ⟨x, hx⟩ := hc d
  have hd : (0 : Int) ≤ d.val ∧ (d.val : Int) < (m : Int) :=
    ⟨Int.natCast_nonneg _, by exact_mod_cast d.isLt⟩
  rw [getElem_evalTensor, getElem_evalTensor]
  exact (Stores.Lemmas.run_eq_writer (independent_out h) _ hx hd).trans
    (Stores.Lemmas.run_eq_writer (independent_out h) _ hx hd).symm

/-! ### The laws of the launches -/

/-- **Any two instances of `KernelOps R` are equal**: every launch of the class is fixed by its law (it is the
reference semantics), so the class has at most one value. A result therefore never depends on which backend
launched it, and a statement about a launch through one instance is one about every instance. -/
theorem KernelOps.Lemmas.eq (a b : KernelOps R) : a = b := by
  rcases a with ⟨l, le, ln, lne, lp, lnp⟩
  rcases b with ⟨l', le', ln', lne', lp', lnp'⟩
  have h1 : l = l' := by
    funext k params ins gdims ds inits h hs
    rw [le, le']
  have h2 : ln = ln' := by
    funext k params ins gdims ms covered h hc
    rw [lne, lne']
  subst h1; subst h2
  have h3 : lp = lp' := by
    funext k params ins gdims ds inits h hs hp
    exact Subtype.ext ((lp k params ins gdims ds inits h hs hp).2.trans (lp' k params ins gdims ds inits h hs hp).2.symm)
  have h4 : lnp = lnp' := by
    funext k params ins gdims ms covered h hc hp
    exact Subtype.ext ((lnp k params ins gdims ms covered h hc hp).2.trans (lnp' k params ins gdims ms covered h hc hp).2.symm)
  subst h3; subst h4
  rfl

/-- `KernelOps R` has at most one value (`KernelOps.Lemmas.eq`). -/
instance KernelOps.instSubsingleton : Subsingleton (KernelOps R) := ⟨KernelOps.Lemmas.eq⟩

variable [KernelOps R]

/-- The launch computes the reference, in every instance. -/
theorem Kernel.Lemmas.run_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.run params ins gdims init h = k.evalTensor params ins gdims init :=
  congrArg Prod.fst (KernelOps.launch_eq k params ins gdims [.fresh m] (init, ()) h ⟨trivial, List.nodup_nil⟩)

/-- **An entry of the result of a launch**: a store of the launch to the position `d` of the output gives the
entry `d` of the result of `Kernel.run` (the launch is independent, so it is the only store there). -/
theorem Kernel.Lemmas.getElem_run_of_store (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {m : Nat} (init : Tensor R (Fin m))
    (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) (d : Nat) (x : R) (hd : d < m)
    (hw : ((d : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    (k.run params ins gdims init h)[(⟨d, hd⟩ : Fin m)] = x := by
  rw [run_eq, getElem_evalTensor]
  exact Stores.Lemmas.run_eq_writer (independent_out h) _ hw
    ⟨Int.natCast_nonneg _, by show (d : Int) < (m : Int); exact_mod_cast hd⟩

/-- The launch that returns every output computes the reference, in every instance. -/
theorem Kernel.Lemmas.runAll_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) {ms : List Nat} (inits : Outs R ms)
    (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAll params ins gdims inits h = k.evalAll params ins gdims inits := by
  unfold Kernel.runAll
  rw [KernelOps.launch_eq]
  exact OutDecl.Lemmas.ofFresh_evalFrom k params ins gdims 0 inits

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
          (show k.IndependentAll params (Ins.views k.sig.bufs ins) gdims [m] from h)).1 := by
  rw [runAll_eq, run_eq]
  rfl

/-! ### A launch into fresh outputs -/

/-- The launch into a fresh output computes the reference from the tensor of zeros, in every instance. -/
theorem Kernel.Lemmas.runNew_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.runNew params ins gdims m h = k.evalTensor params ins gdims (Tensor.replicate 0) :=
  congrArg Prod.fst (KernelOps.launchNew_eq k params ins gdims [m] false h _)

/-- **The launch into a fresh output is the launch from the tensor of zeros**, in every instance. A theorem about
`Kernel.run` (for every initial tensor) is a theorem about `Kernel.runNew` by this rewrite. -/
theorem Kernel.Lemmas.runNew_eq_run (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m) :
    k.runNew params ins gdims m h = k.run params ins gdims (Tensor.replicate 0) h := by
  rw [runNew_eq, run_eq]

/-- **The launch into a fresh output that it stores entirely is the launch into a fresh output**, in every
instance: both compute the reference from the tensor of zeros. -/
theorem Kernel.Lemmas.runNewCovered_eq_runNew (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (m : Nat) (h : k.Independent params (Ins.views k.sig.bufs ins) gdims m)
    (hc : ∀ d : Fin m, ∃ x : R, ((d.val : Int), x) ∈ k.outStores params (Ins.views k.sig.bufs ins) gdims 0) :
    k.runNewCovered params ins gdims m h hc = k.runNew params ins gdims m h := by
  rw [runNew_eq]
  exact congrArg Prod.fst (KernelOps.launchNew_eq k params ins gdims [m] true h _)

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

/-- The launch into fresh outputs that returns every output computes the reference from tensors of zeros, in
every instance. -/
theorem Kernel.Lemmas.runAllNew_eq (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAllNew params ins gdims ms h = k.evalAll params ins gdims (Outs.zeros ms) :=
  KernelOps.launchNew_eq k params ins gdims ms false h _

/-- **The launch into fresh outputs that returns every output is the launch from tensors of zeros**, in every
instance. -/
theorem Kernel.Lemmas.runAllNew_eq_runAll (k : Kernel) (params : Env R k.sig.params) (ins : Ins R k.sig.bufs)
    (gdims : List Nat) (ms : List Nat) (h : k.IndependentAll params (Ins.views k.sig.bufs ins) gdims ms) :
    k.runAllNew params ins gdims ms h = k.runAll params ins gdims (Outs.zeros ms) h := by
  rw [runAllNew_eq, runAll_eq]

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
