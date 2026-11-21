module

public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.Tensor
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

/-- A variable that `Var.split` puts in the first list has its index below the length of that list. -/
theorem _root_.NumLean.KernelLang.Var.Lemmas.split_inl : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → (v : Var (Γ ++ Δ) τ) →
    (u : Var Γ τ) → Var.split Γ v = .inl u → v.idx < Γ.length
  | [], _, _, v, u, _ => nomatch u
  | _ :: _, _, _, .here, _, _ => Nat.succ_pos _
  | _ :: Γ, _, _, .there v, u, h => by
    simp only [Var.split] at h
    cases hs : Var.split Γ v with
    | inl u' => exact Nat.succ_lt_succ (split_inl Γ v u' hs)
    | inr u' => rw [hs] at h; cases h

/-- What `Var.split` returns, by indices: a variable of the first list keeps its index, a variable of the second
list has its index shifted by the length of the first. -/
theorem _root_.NumLean.KernelLang.Var.Lemmas.split_idx : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → (v : Var (Γ ++ Δ) τ) →
    match Var.split Γ v with
    | .inl u => u.idx = v.idx ∧ v.idx < Γ.length
    | .inr u => u.idx + Γ.length = v.idx
  | [], _, _, v => by simp [Var.split]
  | _ :: _, _, _, .here => by simp [Var.split, Var.idx]
  | _ :: Γ, _, _, .there v => by
    have ih := split_idx Γ v
    simp only [Var.split]
    cases hs : Var.split Γ v with
    | inl u => rw [hs] at ih; simp only [Var.idx, List.length_cons]; omega
    | inr u => rw [hs] at ih; simp only [Var.idx, List.length_cons]; omega

omit [ROps R] in
/-- **The destinations of the stores to shared arrays, by indices**: the stores whose buffer is one of the first
`shared.length` writable buffers, each with the position of its buffer and its index. On a concrete list of stores
this computes by `simp [Var.idx]`. -/
theorem sharedKeysAll_eq (ws : List (Write R (shared ++ S.outs))) :
    Write.sharedKeysAll ws
      = (ws.filter fun w => decide (w.target.idx < shared.length)).map fun w => (w.target.idx, w.idx) := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have hw := Var.Lemmas.split_idx shared w.target
    unfold Write.sharedKeysAll at ih ⊢
    rw [List.filterMap_cons, List.filter_cons]
    cases hs : Var.split shared w.target with
    | inl u =>
      rw [hs] at hw
      simp only [hw.2, decide_true, ↓reduceIte, List.map_cons, ih, hw.1]
    | inr u =>
      rw [hs] at hw
      have : ¬w.target.idx < shared.length := by omega
      simp only [this, decide_false, Bool.false_eq_true, ↓reduceIte, ih]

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

/-! ### The stores to the outputs, along the structure of a program

These restate the semantics one constructor at a time, so that a proof can walk down a program without unfolding
its steps. -/

theorem eval_skip (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    (Prog.skip : Prog S shared d Γ).eval lsize gdims params bufs g δ st = st := rfl

theorem eval_seq (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat} {Γ : List Ty}
    (a b : Prog S shared d Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    (Prog.seq a b).eval lsize gdims params bufs g δ st
      = b.eval lsize gdims params bufs g δ (a.eval lsize gdims params bufs g δ st) := rfl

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
                (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }).pv.map (·.2) } := rfl

/-- The private variables after a step: every work item runs the statement on its own, with the shared arrays of
the beginning of the step. -/
theorem pv_eval_step (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ)
    (lid : Nat) (h : lid < lsize) :
    ((Prog.step s).eval lsize gdims params bufs g δ st).pv[lid]
      = s.eval (wctx gdims params bufs g δ st.sh lid) st.pv[lid] := by
  show (Vector.ofFn fun lid : Fin lsize => s.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])[lid] = _
  simp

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
  Lemmas.forLoop_inv_count P _ _ _ st h0 hs

/-- The stores to the outputs after a private variable is declared: those of the rest, from the state with the
variable. -/
theorem out_eval_letMut (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} {τ : Ty} (e : Expr (wsig S shared d) Γ τ) (rest : Prog S shared d (τ :: Γ))
    (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    ((Prog.letMut e rest).eval lsize gdims params bufs g δ st).out
      = (rest.eval lsize gdims params bufs g δ
          { st with pv := Vector.ofFn fun lid : Fin lsize =>
              (e.eval (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid], st.pv[lid]) }).out := rfl

/-- The stores to the outputs after a step: those before it, then those the work items issue in the step, in the
order of the local index. -/
theorem out_eval_step (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ) :
    ((Prog.step s).eval lsize gdims params bufs g δ st).out
      = st.out ++ (List.finRange lsize).flatMap fun lid =>
          Write.toOuts (S := S) (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) := by
  show st.out ++ _ = _
  congr 1
  refine List.flatMap_congr fun lid _ => ?_
  simp

/-- **A program without stores to the outputs leaves the stores to the outputs as they are.** `Prog.noOut` is
computed from the program, so the hypothesis is proved by `rfl` or `by decide`. -/
theorem out_eval_of_noOut (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (w : Prog S shared d Γ) (h : w.noOut = true) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ),
      (w.eval lsize gdims params bufs g δ st).out = st.out := by
  induction w with
  | skip => intro δ st; rfl
  | seq a b iha ihb =>
    intro δ st
    simp only [Prog.noOut, Bool.and_eq_true] at h
    exact (ihb h.2 δ _).trans (iha h.1 δ st)
  | step s =>
    intro δ st
    simp only [Prog.noOut, List.all_eq_true, decide_eq_true_eq] at h
    have e : ∀ lid : Fin lsize,
        Write.toOuts (S := S) (s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) = [] := by
      intro lid
      refine List.filterMap_eq_nil_iff.mpr fun w hw => ?_
      have hw' := Var.Lemmas.split_idx shared w.target
      have hlt := h _ (Stmt.Lemmas.writes_target_mem _ s _ w hw)
      cases hs : Var.split shared w.target with
      | inl _ => rfl
      | inr u => rw [hs] at hw'; omega
    show st.out ++ ((List.finRange lsize).flatMap fun lid =>
      Write.toOuts (S := S) (Vector.ofFn fun lid : Fin lsize =>
        s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])[lid]) = st.out
    have e' : ((List.finRange lsize).flatMap fun lid =>
        Write.toOuts (S := S) (Vector.ofFn fun lid : Fin lsize =>
          s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])[lid]) = [] :=
      List.flatMap_eq_nil_iff.mpr fun lid _ => by simpa using e lid
    rw [e', List.append_nil]
  | letMut e rest ih => intro δ st; exact ih h δ _
  | forRange lo hi body ih =>
    intro δ st
    exact Lemmas.forLoop_ind (fun st' : GroupState R shared S.outs lsize _ => st'.out = st.out) _ _ _ st rfl
      (fun i st' hst => (ih h _ st').trans hst)

/-! ### What a shared array holds after a step -/

omit [ROps R] in
/-- One store to a shared array, read back at any shared array and any position inside it: the stored value
when it is that array and that position, the old value otherwise. The sizes do not change. -/
theorem get_set_write : {Γ : List Ty} → {σ τ : Ty} → (u : Var Γ σ) → (v : Var Γ τ) → (sh : Bufs R Γ) → (i : Int) →
    (x : σ.denote R) → (p : Nat) → p < (Bufs.get v sh).size →
    (Bufs.get v (Bufs.set u ((Bufs.get u sh).write i x) sh)).size = (Bufs.get v sh).size ∧
    (Bufs.get v (Bufs.set u ((Bufs.get u sh).write i x) sh)).get p
      = if i = (p : Int) then (Var.castTo? u v x).getD ((Bufs.get v sh).get p) else (Bufs.get v sh).get p
  | _, _, _, .here, .here, sh, i, x, p, hp => by
    have hp' : p < sh.1.size := hp
    show (BufView.write sh.1 i x).size = sh.1.size ∧
      (BufView.write sh.1 i x).get p = if i = (p : Int) then x else sh.1.get p
    unfold BufView.write
    split
    · refine ⟨rfl, ?_⟩
      show (if p = i.toNat then x else sh.1.get p) = _
      by_cases e : i = (p : Int)
      · subst e
        simp only [Int.toNat_natCast, ↓reduceIte]
      · have e' : ¬p = i.toNat := by omega
        simp only [e, e', ↓reduceIte]
    · rename_i hi
      refine ⟨rfl, ?_⟩
      have e : ¬i = (p : Int) := fun e => hi ⟨by omega, by omega⟩
      simp only [e, ↓reduceIte]
  | _, _, _, .here, .there v, sh, i, x, p, _ => by
    simp only [Bufs.set, Bufs.get, Var.castTo?, Option.getD_none, ite_self, and_self]
  | _, _, _, .there u, .here, sh, i, x, p, _ => by
    simp only [Bufs.set, Bufs.get, Var.castTo?, Option.getD_none, ite_self, and_self]
  | _, _, _, .there u, .there v, sh, i, x, p, hp => by
    simpa only [Bufs.set, Bufs.get, Var.castTo?] using get_set_write u v sh.2 i x p hp

omit [ROps R] in
/-- **The stores of a list, read back**: the position `p` of the shared array `v` holds `Write.valueAt` of the
list, and the sizes do not change. -/
theorem get_applyShared {τ : Ty} (v : Var shared τ) (p : Nat) :
    ∀ (ws : List (Write R (shared ++ S.outs))) (sh : Bufs R shared), p < (Bufs.get v sh).size →
      (Bufs.get v (Write.applyShared sh ws)).size = (Bufs.get v sh).size ∧
      (Bufs.get v (Write.applyShared sh ws)).get p = Write.valueAt v p ((Bufs.get v sh).get p) ws := by
  intro ws
  induction ws with
  | nil => intro sh _; exact ⟨rfl, rfl⟩
  | cons w ws ih =>
    intro sh hp
    have hv : ∀ old, Write.valueAt v p old (w :: ws) = Write.valueAt v p ((Write.at? v p w).getD old) ws :=
      fun _ => rfl
    rw [hv]
    cases hs : Var.split shared w.target with
    | inr u =>
      have e1 : Write.applyShared sh (w :: ws) = Write.applyShared sh ws := by simp only [Write.applyShared, hs]
      have e2 : Write.at? v p w = none := by simp only [Write.at?, hs]
      rw [e1, e2]
      exact ih sh hp
    | inl u =>
      have e1 : Write.applyShared sh (w :: ws)
          = Write.applyShared (Bufs.set u ((Bufs.get u sh).write w.idx w.val) sh) ws := by
        simp only [Write.applyShared, hs]
      have e2 : Write.at? v p w = if w.idx = (p : Int) then Var.castTo? u v w.val else none := by
        simp only [Write.at?, hs]
      obtain ⟨hsz, hget⟩ := get_set_write u v sh w.idx w.val p hp
      obtain ⟨hsz', hget'⟩ := ih (Bufs.set u ((Bufs.get u sh).write w.idx w.val) sh) (hsz ▸ hp)
      rw [e1, e2]
      refine ⟨hsz'.trans hsz, ?_⟩
      rw [hget', hget]
      by_cases e : w.idx = (p : Int)
      · simp only [e, ↓reduceIte]
      · simp only [e, ↓reduceIte, Option.getD_none]

omit [ROps R] in
/-- The stores of two lists in order are the stores of their concatenation. -/
theorem applyShared_append (ws ws' : List (Write R (shared ++ S.outs))) :
    ∀ sh : Bufs R shared, Write.applyShared (Write.applyShared sh ws) ws' = Write.applyShared sh (ws ++ ws') := by
  induction ws with
  | nil => intro sh; rfl
  | cons w ws ih =>
    intro sh
    simp only [Write.applyShared, List.cons_append]
    cases Var.split shared w.target <;> exact ih _

omit [ROps R] in
/-- The stores of the elements of a list, one after the other. -/
theorem foldl_applyShared {ι : Type} (f : ι → List (Write R (shared ++ S.outs))) (l : List ι) :
    ∀ sh : Bufs R shared, l.foldl (fun sh i => Write.applyShared sh (f i)) sh = Write.applyShared sh (l.flatMap f) := by
  induction l with
  | nil => intro sh; rfl
  | cons i l ih =>
    intro sh
    rw [List.foldl_cons, ih, applyShared_append, List.flatMap_cons]

omit [ROps R] in
/-- Computing the elements once changes nothing. -/
theorem get_freeze : {Γ : List Ty} → {τ : Ty} → (v : Var Γ τ) → (sh : Bufs R Γ) → (p : Nat) →
    (Bufs.get v sh.freeze).size = (Bufs.get v sh).size ∧
      (p < (Bufs.get v sh).size → (Bufs.get v sh.freeze).get p = (Bufs.get v sh).get p)
  | _, _, .here, sh, p => by
    refine ⟨rfl, fun hp => ?_⟩
    show (if h : p < (Array.ofFn fun j : Fin sh.1.size => sh.1.get j.val).size then
      (Array.ofFn fun j : Fin sh.1.size => sh.1.get j.val)[p] else sh.1.get p) = sh.1.get p
    split
    · simp
    · rfl
  | _, _, .there v, sh, p => get_freeze v sh.2 p

/-- **What a shared array holds after a step**: at a position inside the array, the value of the last store of
the step that goes there (`Write.valueAt` of the stores of all work items, in the order of the local index), and
the value before the step when there is none. The sizes do not change. -/
theorem get_sh_step (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {d : Nat}
    {Γ : List Ty} (s : Stmt (wsig S shared d) Γ) (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ)
    {τ : Ty} (v : Var shared τ) (p : Nat) (hp : p < (Bufs.get v st.sh).size) :
    (Bufs.get v ((Prog.step s).eval lsize gdims params bufs g δ st).sh).size = (Bufs.get v st.sh).size ∧
    (Bufs.get v ((Prog.step s).eval lsize gdims params bufs g δ st).sh).get p
      = Write.valueAt v p ((Bufs.get v st.sh).get p)
          ((List.finRange lsize).flatMap fun lid => s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) := by
  have e : ((Prog.step s).eval lsize gdims params bufs g δ st).sh
      = (Write.applyShared st.sh ((List.finRange lsize).flatMap fun lid =>
          s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])).freeze := by
    show (List.foldl _ st.sh (List.finRange lsize)).freeze = _
    rw [← foldl_applyShared]
    congr 2
    funext sh lid
    simp
  obtain ⟨hsz, hget⟩ := get_applyShared v p ((List.finRange lsize).flatMap fun lid =>
    s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid]) st.sh hp
  obtain ⟨fsz, fget⟩ := get_freeze v (Write.applyShared st.sh ((List.finRange lsize).flatMap fun lid =>
    s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])) p
  rw [e]
  exact ⟨fsz.trans hsz, (fget (by rw [hsz]; exact hp)).trans hget⟩

omit [ROps R] in
/-- A store does not change the size of a shared array. -/
theorem size_set_write : {Γ : List Ty} → {σ τ : Ty} → (u : Var Γ σ) → (v : Var Γ τ) → (sh : Bufs R Γ) → (i : Int) →
    (x : σ.denote R) →
    (Bufs.get v (Bufs.set u ((Bufs.get u sh).write i x) sh)).size = (Bufs.get v sh).size
  | _, _, _, .here, .here, sh, i, x => by
    show (BufView.write sh.1 i x).size = sh.1.size
    unfold BufView.write
    split <;> rfl
  | _, _, _, .here, .there _, _, _, _ => rfl
  | _, _, _, .there _, .here, _, _, _ => rfl
  | _, _, _, .there u, .there v, sh, i, x => size_set_write u v sh.2 i x

omit [ROps R] in
/-- The stores of a list do not change the size of a shared array. -/
theorem size_applyShared {τ : Ty} (v : Var shared τ) :
    ∀ (ws : List (Write R (shared ++ S.outs))) (sh : Bufs R shared),
      (Bufs.get v (Write.applyShared sh ws)).size = (Bufs.get v sh).size := by
  intro ws
  induction ws with
  | nil => intro sh; rfl
  | cons w ws ih =>
    intro sh
    cases hs : Var.split shared w.target with
    | inr u =>
      have e1 : Write.applyShared sh (w :: ws) = Write.applyShared sh ws := by simp only [Write.applyShared, hs]
      rw [e1]; exact ih sh
    | inl u =>
      have e1 : Write.applyShared sh (w :: ws)
          = Write.applyShared (Bufs.set u ((Bufs.get u sh).write w.idx w.val) sh) ws := by
        simp only [Write.applyShared, hs]
      rw [e1, ih]
      exact size_set_write u v sh w.idx w.val

/-- **A program does not change the size of a shared array.** -/
theorem size_sh_eval (lsize : Nat) (gdims : List Nat) (params : Env R S.params) (bufs : Bufs R S.bufs) (g : Nat) {τ : Ty}
    (v : Var shared τ) {d : Nat} {Γ : List Ty} (w : Prog S shared d Γ) :
    ∀ (δ : Env R (counters d)) (st : GroupState R shared S.outs lsize Γ),
      (Bufs.get v (w.eval lsize gdims params bufs g δ st).sh).size = (Bufs.get v st.sh).size := by
  induction w with
  | skip => intro δ st; rfl
  | seq a b iha ihb => intro δ st; exact (ihb δ _).trans (iha δ st)
  | step s =>
    intro δ st
    show (Bufs.get v (List.foldl _ st.sh (List.finRange lsize)).freeze).size = _
    rw [(get_freeze v _ 0).1, foldl_applyShared (fun lid : Fin lsize =>
      (Vector.ofFn fun lid : Fin lsize => s.writes (wctx gdims params bufs g δ st.sh lid.val) st.pv[lid])[lid])]
    exact size_applyShared v _ st.sh
  | letMut e rest ih => intro δ st; exact ih δ _
  | forRange lo hi body ih =>
    intro δ st
    exact Lemmas.forLoop_ind (fun st' : GroupState R shared S.outs lsize _ =>
      (Bufs.get v st'.sh).size = (Bufs.get v st.sh).size) _ _ _ st rfl (fun i st' hst => (ih _ st').trans hst)

omit [ROps R] in
/-- No store of the list goes to the location: it keeps its value. -/
theorem valueAt_of_none {τ : Ty} (v : Var shared τ) (p : Nat) (ws : List (Write R (shared ++ S.outs)))
    (h : ∀ w ∈ ws, Write.at? v p w = none) (old : τ.denote R) : Write.valueAt v p old ws = old := by
  induction ws generalizing old with
  | nil => rfl
  | cons w ws ih =>
    show Write.valueAt v p ((Write.at? v p w).getD old) ws = old
    rw [h w (List.mem_cons_self ..)]
    exact ih (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) old

omit [ROps R] in
/-- **The unique writer**: when some store of the list goes to the location and every store that goes there has
the value `x`, the location holds `x`. -/
theorem valueAt_of_forall {τ : Ty} (v : Var shared τ) (p : Nat) (ws : List (Write R (shared ++ S.outs)))
    (x : τ.denote R) (h : ∀ w ∈ ws, ∀ y, Write.at? v p w = some y → y = x)
    (hex : ∃ w ∈ ws, (Write.at? v p w).isSome) (old : τ.denote R) : Write.valueAt v p old ws = x := by
  -- stronger: it is enough that the value before is already `x`
  have key : ∀ (ws : List (Write R (shared ++ S.outs))) (old : τ.denote R),
      (∀ w ∈ ws, ∀ y, Write.at? v p w = some y → y = x) →
      (old = x ∨ ∃ w ∈ ws, (Write.at? v p w).isSome) → Write.valueAt v p old ws = x := by
    intro ws
    induction ws with
    | nil =>
      intro old _ h
      rcases h with h | ⟨w, hw, _⟩
      · exact h
      · cases hw
    | cons w ws ih =>
      intro old h hor
      show Write.valueAt v p ((Write.at? v p w).getD old) ws = x
      refine ih _ (fun w' hw' => h w' (List.mem_cons_of_mem _ hw')) ?_
      cases hw : Write.at? v p w with
      | some y => exact Or.inl (h w (List.mem_cons_self ..) y hw)
      | none =>
        rcases hor with hold | ⟨w', hw', hs⟩
        · exact Or.inl hold
        · rcases List.mem_cons.mp hw' with rfl | hin
          · rw [hw] at hs; cases hs
          · exact Or.inr ⟨w', hin, hs⟩
  exact key ws old h (Or.inr hex)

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

end AllOutputs

end NumLean.KernelLang
