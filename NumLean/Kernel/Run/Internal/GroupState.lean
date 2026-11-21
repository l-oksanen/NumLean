module

public import NumLean.Kernel.Run.StoresLemmas
public import NumLean.Kernel.Run.BuffersLemmas
public import NumLean.Kernel.Run.Tensor
public import NumLean.Kernel.IR.EvalLemmas

/-!
# The state of a group, step by step

Lemmas about `Prog.eval` along the structure of a program, in the namespace `Prog.Lemmas`: the equations of
`eval` at each constructor (`eval_skip`, `eval_seq`, `eval_letMut`, `pv_eval_step`, `eval_forRange_inv`), the
stores to the outputs (`out_eval_letMut`, `out_eval_step`, `out_eval_of_noOut`), what a shared array holds and
its size after a step (`get_sh_step`, `size_sh_eval`, `get_applyShared`, `foldl_applyShared`, `get_freeze`,
`valueAt_of_none`, `valueAt_of_forall`), and the lemmas on variables of two lists they need
(`Var.Lemmas.split_inl`, `split_idx`, `sharedKeysAll_eq`). The proofs about the kernels of `Lib/` are written
with them.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

namespace Prog.Lemmas

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {shared : List Ty}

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

end NumLean.KernelLang
