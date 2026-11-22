module

public import NumLean.Kernel.Run.InPlaceLemmas
public import NumLean.Kernel.Run.StoreKernelP
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.Run.TensorLemmas
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Kernel.Run.Internal.StoreKernel
public import NumLean.Kernel.IR.Internal.ElemKernel

/-!
# The kernel of a store kernel with a prelude issues its stores

The proofs behind `StoreKernelP.runInPlace` (`Run/StoreKernelP/Run.lean`), as `Run/Internal/StoreKernel.lean` for
`StoreKernel`:

* `StoreKernelP.Lemmas.evalGroup_toKernel`: the group `g` of `k.toKernel` issues, for every slot `s` of the work
  item `g` in order, the store of `valAt g s` at `destAt g s`;
* `StoreKernelP.Lemmas.outStores_toKernel`: the launch of `k.toKernel` stores `k.stores`;
* `StoreKernelP.Lemmas.independent_toKernel`: an independent store kernel has an independent kernel;
* `StoreKernelP.Lemmas.inPlace_toKernel`: a store kernel that may store into an input buffer has a kernel that
  may.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

namespace StoreKernelP.Lemmas

variable (k : StoreKernelP) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid)

/-- The context of the step of `k.toKernel` for the group `g`. -/
abbrev kctx (g : Nat) : Ctx R (wsig k.ksig [] 0) :=
  wctx (S := k.ksig) (shared := []) (d := 0) n.dims params bufs g () () 0

/-- A body of `count`, `pre` or `dest`, placed in the step with the slot `slot` and the destination `dest`, sees
the context of the store kernel with their values. -/
theorem bodySubst_agree {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int) (δ : Env R Δ) (g s : Nat) (d : Int)
    (hs : slot.eval (kctx k params bufs n g) δ = (s : Int)) (hd : dest.eval (kctx k params bufs n g) δ = d) :
    (k.bodySubst slot dest).Agree (sctx params bufs n g s d) (kctx k params bufs n g) δ where
  param := fun {_} v => by
    cases v with
    | here => exact hs
    | there v =>
      cases v with
      | here => exact hd
      | there v => rfl
  buf := fun _ => rfl
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

/-- The value body, placed in the step with the slot `slot`, the destination `dest` and the prelude `pre`, sees
the context of the value of a slot with their values. -/
theorem valSubst_agree {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int)
    (pre : Expr (wsig k.ksig [] 0) Δ .real) (δ : Env R Δ) (g s : Nat) (d : Int) (t : R)
    (hs : slot.eval (kctx k params bufs n g) δ = (s : Int)) (hd : dest.eval (kctx k params bufs n g) δ = d)
    (ht : pre.eval (kctx k params bufs n g) δ = t) :
    (k.valSubst slot dest pre).Agree (pctx params bufs n g s d t) (kctx k params bufs n g) δ where
  param := fun {_} v => by
    cases v with
    | here => exact hs
    | there v =>
      cases v with
      | here => exact hd
      | there v =>
        cases v with
        | here => exact ht
        | there v => rfl
  buf := fun _ => rfl
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

/-- The store of the slot `s` of the work item `g` when the prelude is `t`, as a store to the output of the
kernel. -/
abbrev slotWriteWith (g s : Nat) (t : R) : Write R k.ksig.outs :=
  { τ := .real, target := .here, idx := k.destAt params bufs n g s,
    val := k.val.eval (pctx params bufs n g s (k.dest.eval (sctx params bufs n g s 0) ()) t) () }

/-- **The statement of a slot**: it leaves the locals as they are and issues the store of the slot. -/
theorem slotStmt_spec (g j : Nat) (t : R) (cnt : Int) :
    (k.slotStmt.eval (kctx k params bufs n g) ((j : Int), t, cnt, ())).2 = (t, cnt, ()) ∧
    k.slotStmt.writes (kctx k params bufs n g) ((j : Int), t, cnt, ()) = [slotWriteWith k params bufs n g j t] := by
  have hd := bodySubst_agree k params bufs n (Δ := [.int, .int, .real, .int]) (.var (.there .here)) (.litInt 0)
    ((0 : Int), (j : Int), t, cnt, ()) g j 0 rfl rfl
  have hv := valSubst_agree k params bufs n (Δ := [.real, .int, .int, .real, .int]) (.var (.there (.there .here)))
    (.var (.there .here)) (.var (.there (.there (.there .here))))
    (litNatVal 0, k.dest.eval (sctx params bufs n g j 0) (), (j : Int), t, cnt, ()) g j
    (k.dest.eval (sctx params bufs n g j 0) ()) t rfl rfl rfl
  have wd := Write.Lemmas.eq_nil_of_no_outs (k.dest.writes (sctx params bufs n g j 0) ())
  have wv := Write.Lemmas.eq_nil_of_no_outs
    (k.val.writes (pctx params bufs n g j (k.dest.eval (sctx params bufs n g j 0) ()) t) ())
  constructor
  · simp only [StoreKernelP.slotStmt, Stmt.eval, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Env.set]
  · simp only [StoreKernelP.slotStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Body.Lemmas.writes_toAssign_nil hd, Body.Lemmas.writes_toAssign_nil hv,
      wd, wv, Env.set, Env.get, List.nil_append]
    rfl

/-- The store of the slot `s` of the work item `g`, as a store to the output of the kernel. -/
abbrev slotWrite (g s : Nat) : Write R k.ksig.outs :=
  { τ := .real, target := .here, idx := k.destAt params bufs n g s, val := k.valAt params bufs n g s }

/-- **The step of the kernel issues the stores of the slots of the work item, in order.** -/
theorem stepStmt_writes (g : Nat) :
    k.stepStmt.writes (kctx k params bufs n g) ()
      = (List.range (k.countAt params bufs n g)).map (slotWrite k params bufs n g) := by
  have hc := bodySubst_agree k params bufs n (Δ := [.int]) (.litInt 0) (.litInt 0) ((0 : Int), ()) g 0 0 rfl rfl
  have hp := bodySubst_agree k params bufs n (Δ := [.real, .int]) (.litInt 0) (.litInt 0)
    (litNatVal 0, k.count.eval (sctx params bufs n g 0 0) (), ()) g 0 0 rfl rfl
  have wc := Write.Lemmas.eq_nil_of_no_outs (k.count.writes (sctx params bufs n g 0 0) ())
  have wp := Write.Lemmas.eq_nil_of_no_outs (k.pre.writes (sctx params bufs n g 0 0) ())
  simp only [StoreKernelP.stepStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hc,
    Body.Lemmas.writes_toAssign_nil hc, Body.Lemmas.eval_toAssign_nil hp, Body.Lemmas.writes_toAssign_nil hp, wc, wp,
    Env.set, Env.get, List.nil_append, Int.sub_zero]
  rw [NumLean.KernelLang.Lemmas.forLoop_append_single _ _ _
    (slotWriteWith k params bufs n g · (k.pre.eval (sctx params bufs n g 0 0) ()))
    (fun j l => by
      obtain ⟨e1, e2⟩ := slotStmt_spec k params bufs n g j (k.pre.eval (sctx params bufs n g 0 0) ())
        (k.count.eval (sctx params bufs n g 0 0) ())
      simp only [e1, e2])]
  rfl

/-- **What a group of the kernel stores**: the stores of the slots of the work item `g`. -/
theorem evalGroup_toKernel (g : Nat) :
    k.toKernel.evalGroup params bufs n.dims g
      = (List.range (k.countAt params bufs n g)).map (slotWrite k params bufs n g) := by
  have h := stepStmt_writes k params bufs n g
  show (([] : List (Write R k.ksig.outs)) ++ (List.finRange 1).flatMap fun lid : Fin 1 =>
      Write.toOuts (S := k.ksig) (shared := [])
        (Vector.ofFn fun lid : Fin 1 => k.stepStmt.writes
          (wctx (S := k.ksig) (shared := []) (d := 0) n.dims params bufs g () () lid.val) ())[lid]) = _
  simp only [List.nil_append, List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Write.Lemmas.toOuts_nil_shared, Fin.getElem_fin, Vector.getElem_ofFn]
  exact h

/-- **The launch of the kernel stores the stores of the store kernel**, in the same order. -/
theorem outStores_toKernel :
    k.toKernel.outStores params bufs n.dims 0 = k.stores params bufs n := by
  unfold Kernel.outStores Kernel.stores StoreKernelP.stores
  rw [List.flatMap_assoc, ← n.n_eq]
  refine List.flatMap_congr fun g _ => ?_
  rw [evalGroup_toKernel, List.flatMap_map]
  simp only [Write.scalarsAt, Var.idx, ite_true]
  generalize List.range (k.countAt params bufs n g) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]

/-- **An independent store kernel with a prelude has an independent kernel.** -/
theorem independent_toKernel (m : Nat) (h : k.Independent params bufs n m) :
    k.toKernel.Independent params bufs n.dims m := by
  refine Kernel.Lemmas.independent_of (fun g _ => ?_) ?_
  · have hs : Stmt.StepSafe (S := k.ksig) (shared := []) (d := 0) k.toKernel.lsize n.dims params bufs g
        k.stepStmt :=
      Prog.Lemmas.stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores])
    have ha : (Prog.step k.stepStmt : Prog k.ksig [] 0 []).AllSteps
        (fun s => Stmt.StepSafe (S := k.ksig) (shared := []) k.toKernel.lsize n.dims params bufs g s) := hs
    exact Prog.Lemmas.raceFree_of_allSteps (S := k.ksig) (shared := []) k.toKernel.lsize n.dims params bufs g _ ha () _
  · rw [outStores_toKernel]
    exact h

/-- **In an independent launch two slots of a work item do not store to the same location of the output.** -/
theorem destAt_ne_of_lt (m : Nat) (h : k.Independent params bufs n m) {g s' s : Nat} (hg : g < n.n) (hlt : s' < s)
    (hs : s < k.countAt params bufs n g) (hin : Stores.InB m (k.destAt params bufs n g s)) :
    k.destAt params bufs n g s' ≠ k.destAt params bufs n g s := by
  intro he
  unfold StoreKernelP.Independent Stores.Independent StoreKernelP.stores at h
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_flatMap] at h
  have h1 := h.1 g (List.mem_range.mpr hg)
  rw [List.pairwise_map, List.pairwise_iff_getElem] at h1
  have h2 := h1 s' s (by simpa using Nat.lt_trans hlt hs) (by simpa using hs) hlt
  simp only [List.getElem_range, decide_eq_true_eq] at h2
  exact h2 (he ▸ hin) hin he

/-- The destinations of the stores of scalars of the stores of a list of slots. -/
theorem outDests_slotWrites (g : Nat) (l : List Nat) :
    Write.outDests (l.map (slotWrite k params bufs n g)) = l.map (k.destAt params bufs n g) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [Write.outDests, Write.outDestsAt, List.map_cons, List.flatMap_cons, List.map_append] at ih ⊢
    rw [ih]
    simp [Write.scalarsAt, Var.idx]

/-- The expressions that the parameters of a body of `count`, `pre` or `dest` are replaced by perform no load. -/
theorem bodySubst_noLoads {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int)
    (P : {σ₁ : Ty} → Var (wsig k.ksig [] 0).bufs σ₁ → Int → Prop) (c' : Ctx R (wsig k.ksig [] 0)) (δ : Env R Δ)
    (hs : slot.Loads P c' δ) (hd : dest.Loads P c' δ) {τ : Ty} (v : Var (ssig k.sig).params τ) :
    ((k.bodySubst slot dest).param v).Loads P c' δ := by
  cases v with
  | here => exact hs
  | there v =>
    cases v with
    | here => exact hd
    | there v => trivial

/-- The expressions that the parameters of the value body are replaced by perform no load. -/
theorem valSubst_noLoads {Δ : List Ty} (slot dest : Expr (wsig k.ksig [] 0) Δ .int)
    (pre : Expr (wsig k.ksig [] 0) Δ .real)
    (P : {σ₁ : Ty} → Var (wsig k.ksig [] 0).bufs σ₁ → Int → Prop) (c' : Ctx R (wsig k.ksig [] 0)) (δ : Env R Δ)
    (hs : slot.Loads P c' δ) (hd : dest.Loads P c' δ) (ht : pre.Loads P c' δ) {τ : Ty}
    (v : Var (psig k.sig).params τ) : ((k.valSubst slot dest pre).param v).Loads P c' δ := by
  cases v with
  | here => exact hs
  | there v =>
    cases v with
    | here => exact hd
    | there v =>
      cases v with
      | here => exact ht
      | there v => trivial

/-- **A store kernel with a prelude that may store into its input buffer `j` has a kernel that may**: the loads
of the step are the loads of the four bodies, and the value of a slot loads the buffer at the slot's own
destination before the step stores there. -/
theorem inPlace_toKernel (m j : Nat) (hi : k.Independent params bufs n m) (hs : k.InPlace params bufs n m j) :
    k.toKernel.InPlace params bufs n.dims j m := by
  intro g hg
  have hg' : g < n.n := n.n_eq ▸ hg
  obtain ⟨hcount, hpre, hslots⟩ := hs g hg'
  intro lid
  have hlid : lid.val = 0 := Nat.lt_one_iff.mp lid.isLt
  rw [hlid]
  refine Stmt.Lemmas.loads_mono (fun _ {_} _ _ h => Lemmas.inPlaceLoadAt_one_iff.mpr h) _ _ [] ?_
  show Stmt.Loads (S := wsig k.ksig [] 0) (fun (ws : List (Write R (wsig k.ksig [] 0).outs)) {σ₁ : Ty}
        (b : Var (wsig k.ksig [] 0).bufs σ₁) (i : Int) =>
      (b.idx = ([] : List Ty).length + j → Stores.InB m i → i ∈ ((k.toKernel.outStores params bufs n.dims 0).map Prod.fst) →
        i ∈ (Write.outDests (Write.toOuts (S := k.ksig) (shared := [])
          (k.stepStmt.writes (kctx k params bufs n g) ()))) ∧
          i ∉ Write.outDests (Write.toOuts (S := k.ksig) (shared := []) ws)))
    (kctx k params bufs n g) k.stepStmt () []
  rw [stepStmt_writes, Write.Lemmas.toOuts_nil_shared, outDests_slotWrites, outStores_toKernel]
  -- the condition of a load in the step, with the stores issued so far
  generalize hP' : (fun (ws : List (Write R ([] ++ k.ksig.outs))) {σ₁ : Ty} (b : Var ([] ++ k.ksig.bufs) σ₁)
      (i : Int) => (b.idx = ([] : List Ty).length + j → Stores.InB m i → i ∈ ((k.stores params bufs n).map Prod.fst) →
        i ∈ ((List.range (k.countAt params bufs n g)).map (k.destAt params bufs n g)) ∧
          i ∉ Write.outDests (Write.toOuts (S := k.ksig) (shared := []) ws))) = P'
  have hc := bodySubst_agree k params bufs n (Δ := [.int]) (.litInt 0) (.litInt 0) ((0 : Int), ()) g 0 0 rfl rfl
  have hp := bodySubst_agree k params bufs n (Δ := [.real, .int]) (.litInt 0) (.litInt 0)
    (litNatVal 0, k.count.eval (sctx params bufs n g 0 0) (), ()) g 0 0 rfl rfl
  have wc := Write.Lemmas.eq_nil_of_no_outs (k.count.writes (sctx params bufs n g 0 0) ())
  have wp := Write.Lemmas.eq_nil_of_no_outs (k.pre.writes (sctx params bufs n g 0 0) ())
  -- a load that is at no destination of the launch satisfies the condition
  have hfree : ∀ (ws : List (Write R ([] ++ k.ksig.outs))) {σ₁ : Ty} (b : Var k.sig.bufs σ₁) (i : Int),
      (b.idx = j → Stores.InB m i → i ∉ (k.stores params bufs n).map Prod.fst) → P' ws b i := by
    intro ws σ₁ b i h
    subst hP'
    intro hb hin hd
    exact absurd hd (h (by simpa using hb) hin)
  simp only [StoreKernelP.stepStmt, Stmt.Loads, Expr.Loads, true_and, Body.Lemmas.eval_toAssign_nil hc,
    Body.Lemmas.writes_toAssign_nil hc, Body.Lemmas.eval_toAssign_nil hp, Body.Lemmas.writes_toAssign_nil hp, wc, wp,
    Env.set, Env.get, Expr.eval, Int.sub_zero, List.nil_append]
  refine ⟨Body.Lemmas.loads_toAssign_nil hc [] (fun ws {_} b i h => hfree _ b i h)
    (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.count hcount,
    Body.Lemmas.loads_toAssign_nil hp _ (fun ws {_} b i h => hfree _ b i h)
    (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.pre hpre, fun s hs' => ?_⟩
  have hs'' : s < k.countAt params bufs n g := hs'
  obtain ⟨hdest, hval⟩ := hslots s hs''
  -- the state of the loop before the slot `s`
  rw [NumLean.KernelLang.Lemmas.forLoop_append_single _ _ _
    (slotWriteWith k params bufs n g · (k.pre.eval (sctx params bufs n g 0 0) ()))
    (fun j' l => by
      obtain ⟨e1, e2⟩ := slotStmt_spec k params bufs n g j' (k.pre.eval (sctx params bufs n g 0 0) ())
        (k.count.eval (sctx params bufs n g 0 0) ())
      simp only [e1, e2])]
  have hd := bodySubst_agree k params bufs n (Δ := [.int, .int, .real, .int]) (.var (.there .here)) (.litInt 0)
    ((0 : Int), (s : Int), k.pre.eval (sctx params bufs n g 0 0) (), k.count.eval (sctx params bufs n g 0 0) (), ())
    g s 0 rfl rfl
  have hv := valSubst_agree k params bufs n (Δ := [.real, .int, .int, .real, .int]) (.var (.there (.there .here)))
    (.var (.there .here)) (.var (.there (.there (.there .here))))
    (litNatVal 0, k.dest.eval (sctx params bufs n g s 0) (), (s : Int), k.pre.eval (sctx params bufs n g 0 0) (),
      k.count.eval (sctx params bufs n g 0 0) (), ()) g s (k.dest.eval (sctx params bufs n g s 0) ())
    (k.pre.eval (sctx params bufs n g 0 0) ()) rfl rfl rfl
  have wd := Write.Lemmas.eq_nil_of_no_outs (k.dest.writes (sctx params bufs n g s 0) ())
  simp only [StoreKernelP.slotStmt, Stmt.Loads, Expr.Loads, true_and, and_true, Int.zero_add, List.nil_append,
    Body.Lemmas.eval_toAssign_nil hd, Body.Lemmas.writes_toAssign_nil hd, wd, Env.set, Expr.eval]
  refine ⟨Body.Lemmas.loads_toAssign_nil hd _ (fun ws {_} b i h => hfree _ b i h)
    (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.dest hdest, ?_⟩
  refine Body.Lemmas.loads_toAssign_nil hv _ (fun ws {σ₁} b i h => ?_)
    (fun ws {_} v => valSubst_noLoads k _ _ _ _ _ _ (by trivial) (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.val hval
  -- the value of the slot loads the buffer at its own destination, which no earlier slot stored to
  rw [Write.Lemmas.eq_nil_of_no_outs ws]
  simp only [List.nil_append]
  subst hP'
  intro hb hin hdm
  have hb' : b.idx = j := hb.trans (Nat.zero_add j)
  have he := h hb' hin hdm
  refine ⟨he ▸ List.mem_map.mpr ⟨s, List.mem_range.mpr hs'', rfl⟩, ?_⟩
  rw [Write.Lemmas.toOuts_nil_shared]
  show i ∉ Write.outDests (((List.range s).map (slotWrite k params bufs n g) ++
    ([] : List (Write R k.ksig.outs))) ++ ([] : List (Write R k.ksig.outs)))
  rw [List.append_nil, List.append_nil, outDests_slotWrites]
  intro hmem
  obtain ⟨s0, hs0, e0⟩ := List.mem_map.mp hmem
  exact destAt_ne_of_lt k params bufs n m hi hg' (List.mem_range.mp hs0) hs'' (he ▸ hin) (e0.trans he)

end StoreKernelP.Lemmas

end NumLean.KernelLang
