module

public import NumLean.Kernel.Run.StoreKernelT
public import NumLean.Kernel.Run.Internal.StoreKernel
public import NumLean.Kernel.Run.Internal.ElemKernel

/-!
# The kernel of a store kernel of any element type issues its stores

The proofs behind `StoreKernelT.run` and `StoreKernelT.runInPlaceArr` (`Run/StoreKernelT/Run.lean`), in the
namespace `StoreKernelT.Lemmas`; `Run/StoreKernelTLemmas.lean` lists the ones to use. They follow
`Run/Internal/StoreKernel.lean`, with the stores of the scalars of a value in place of the store of a real.

* `Expr.Lemmas.loads_zeroOf`: the zero of a type performs no load;
* `mem_stores`, `mem_dests`: the stores of scalars of a launch, and their destinations;
* `scalar_dest_inj`: the scalar `w d + c` determines the element `d` and the component `c`;
* `independent_of_inj`: a launch is independent when the element destination determines the work item and the
  slot;
* `evalGroup_toKernel`, `outStores_toKernel`: the launch of `k.toKernel` stores `k.stores`;
* `independent_toKernel`: an independent store kernel has an independent kernel;
* `inPlace_toKernel`: a store kernel that may store into an input buffer of elements of its type has a kernel
  that may (`Kernel.InPlaceW`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- The zero of a type performs no load. -/
theorem Expr.Lemmas.loads_zeroOf {S : Sig} {Γ : List Ty} (τ : Ty) (P : {σ : Ty} → Var S.bufs σ → Int → Prop)
    (c : Ctx R S) (ρ : Env R Γ) : (Expr.zeroOf τ : Expr S Γ τ).Loads P c ρ := by
  cases τ with
  | uint b => cases b <;> exact fun i => i.elim0
  | iarr s => exact fun i => i.elim0
  | _ => trivial

namespace StoreKernelT.Lemmas

/-- **The scalar `w d + c` determines the element `d` and the component `c`.** -/
theorem scalar_dest_inj {w : Nat} {d d' : Int} {c c' : Nat} (hc : c < w) (hc' : c' < w)
    (h : (w : Int) * d + (c : Int) = (w : Int) * d' + (c' : Int)) : d = d' ∧ c = c' := by
  have hw : (w : Int) ≠ 0 := by omega
  have e : ∀ (x : Int) (a : Nat), a < w → ((w : Int) * x + (a : Int)) / (w : Int) = x := by
    intro x a ha
    rw [Int.add_comm, Int.add_mul_ediv_left _ _ hw, Int.ediv_eq_zero_of_lt (Int.natCast_nonneg a) (by omega),
      Int.zero_add]
  have hd : d = d' := by
    have := congrArg (· / (w : Int)) h
    simp only [e d c hc, e d' c' hc'] at this
    exact this
  subst hd
  exact ⟨rfl, by omega⟩

variable {out : Ty} (k : StoreKernelT out) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid)

/-- The stores of scalars of a slot. -/
theorem mem_slotStores (i s : Nat) (x : Int × R) :
    x ∈ k.slotStores params bufs n i s ↔
      ∃ c, c < out.outWidth ∧
        x = ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int),
          out.scalar (k.valAt params bufs n i s) c) := by
  unfold StoreKernelT.slotStores
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨c, List.mem_range.mp hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩

/-- **The stores of scalars of a launch**: the scalar `c` of the value of the slot `s` of the work item `i`, at
the scalar `w * dest + c` of the output. -/
theorem mem_stores (x : Int × R) :
    x ∈ k.stores params bufs n ↔
      ∃ i s c, i < n.n ∧ s < k.countAt params bufs n i ∧ c < out.outWidth ∧
        x = ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int),
          out.scalar (k.valAt params bufs n i s) c) := by
  unfold StoreKernelT.stores
  constructor
  · intro h
    obtain ⟨i, hi, h⟩ := List.mem_flatMap.mp h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨c, hc, rfl⟩ := (mem_slotStores k params bufs n i s x).mp h
    exact ⟨i, s, c, List.mem_range.mp hi, List.mem_range.mp hs, hc, rfl⟩
  · rintro ⟨i, s, c, hi, hs, hc, rfl⟩
    exact List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs,
      (mem_slotStores k params bufs n i s _).mpr ⟨c, hc, rfl⟩⟩⟩

/-- **The destinations of the stores of scalars of a launch**: the scalars of the elements at the destinations
of the slots of its work items. -/
theorem mem_dests (p : Int) :
    p ∈ (k.stores params bufs n).map Prod.fst ↔
      ∃ i s c, i < n.n ∧ s < k.countAt params bufs n i ∧ c < out.outWidth ∧
        (out.outWidth : Int) * k.destAt params bufs n i s + (c : Int) = p := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, s, c, hi, hs, hc, rfl⟩ := (mem_stores k params bufs n x).mp hx
    exact ⟨i, s, c, hi, hs, hc, rfl⟩
  · rintro ⟨i, s, c, hi, hs, hc, rfl⟩
    exact List.mem_map.mpr ⟨_, (mem_stores k params bufs n _).mpr ⟨i, s, c, hi, hs, hc, rfl⟩, rfl⟩

/-- The stores of scalars of a slot are independent: the components go to different scalars. -/
theorem independent_slotStores (m i s : Nat) : Stores.Independent m (k.slotStores params bufs n i s) := by
  unfold Stores.Independent StoreKernelT.slotStores
  refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
  rw [List.map_map]
  refine List.nodup_range.map fun a b hab => ?_
  have : (out.outWidth : Int) * k.destAt params bufs n i s + (a : Int)
      = (out.outWidth : Int) * k.destAt params bufs n i s + (b : Int) := hab
  omega

/-- **Independence from the destinations**: the element destination determines the work item and the slot. -/
theorem independent_of_inj (m : Nat)
    (h : ∀ i s i' s', i < n.n → s < k.countAt params bufs n i → i' < n.n → s' < k.countAt params bufs n i' →
      k.destAt params bufs n i s = k.destAt params bufs n i' s' → i = i' ∧ s = s') :
    k.Independent params bufs n m := by
  unfold StoreKernelT.Independent StoreKernelT.stores
  refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range (fun i hi => ?_)
    (fun i hi i' hi' a ha b hb _ hab => ?_)
  · refine Stores.Lemmas.independent_flatMap _ _ List.nodup_range
      (fun s _ => independent_slotStores k params bufs n m i s) (fun s hs s' hs' a ha b hb _ hab => ?_)
    obtain ⟨c, hc, rfl⟩ := (mem_slotStores k params bufs n i s a).mp ha
    obtain ⟨c', hc', rfl⟩ := (mem_slotStores k params bufs n i s' b).mp hb
    exact (h i s i s' (List.mem_range.mp hi) (List.mem_range.mp hs) (List.mem_range.mp hi) (List.mem_range.mp hs')
      (scalar_dest_inj hc hc' hab).1).2
  · obtain ⟨s, hs, ha⟩ := List.mem_flatMap.mp ha
    obtain ⟨s', hs', hb⟩ := List.mem_flatMap.mp hb
    obtain ⟨c, hc, rfl⟩ := (mem_slotStores k params bufs n i s a).mp ha
    obtain ⟨c', hc', rfl⟩ := (mem_slotStores k params bufs n i' s' b).mp hb
    exact (h i s i' s' (List.mem_range.mp hi) (List.mem_range.mp hs) (List.mem_range.mp hi') (List.mem_range.mp hs')
      (scalar_dest_inj hc hc' hab).1).1

/-- The context of the step of `k.toKernel` for the group `g`. -/
abbrev kctx (g : Nat) : Ctx R (wsig k.ksig [] 0) :=
  wctx (S := k.ksig) (shared := []) (d := 0) n.dims params bufs g () () 0

/-- A body of the store kernel, placed in the step with the slot `slot` and the destination `dest`, sees the
context of the store kernel with their values. -/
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

/-- **The statement of a slot**: it leaves the locals as they are and issues the store of the slot. -/
theorem slotStmt_spec (g j : Nat) (cnt : Int) :
    (k.slotStmt.eval (kctx k params bufs n g) ((j : Int), cnt, ())).2 = (cnt, ()) ∧
    k.slotStmt.writes (kctx k params bufs n g) ((j : Int), cnt, ())
      = [({ τ := out, target := .here, idx := k.destAt params bufs n g j, val := k.valAt params bufs n g j } :
          Write R k.ksig.outs)] := by
  have hd := bodySubst_agree k params bufs n (Δ := [.int, .int, .int]) (.var (.there .here)) (.litInt 0)
    ((0 : Int), (j : Int), cnt, ()) g j 0 rfl rfl
  have hv := bodySubst_agree k params bufs n (Δ := [out, .int, .int, .int]) (.var (.there (.there .here)))
    (.var (.there .here))
    ((Expr.zeroOf out : Expr (wsig k.ksig [] 0) [.int, .int, .int] out).eval (kctx k params bufs n g)
        (k.dest.eval (sctx params bufs n g j 0) (), (j : Int), cnt, ()),
      k.dest.eval (sctx params bufs n g j 0) (), (j : Int), cnt, ()) g j
    (k.dest.eval (sctx params bufs n g j 0) ()) rfl rfl
  have wd := Write.Lemmas.eq_nil_of_no_outs (k.dest.writes (sctx params bufs n g j 0) ())
  have wv := Write.Lemmas.eq_nil_of_no_outs
    (k.val.writes (sctx params bufs n g j (k.dest.eval (sctx params bufs n g j 0) ())) ())
  constructor
  · simp only [StoreKernelT.slotStmt, Stmt.eval, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Env.set]
  · simp only [StoreKernelT.slotStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Body.Lemmas.writes_toAssign_nil hd, Body.Lemmas.writes_toAssign_nil hv,
      wd, wv, Env.set, Env.get, List.nil_append]
    rfl

/-- The store of the slot `s` of the work item `g`, as a store to the output of the kernel. -/
abbrev slotWrite (g s : Nat) : Write R k.ksig.outs :=
  { τ := out, target := .here, idx := k.destAt params bufs n g s, val := k.valAt params bufs n g s }

/-- **The step of the kernel of a store kernel issues the stores of the slots of the work item, in order.** -/
theorem stepStmt_writes (g : Nat) :
    k.stepStmt.writes (kctx k params bufs n g) ()
      = (List.range (k.countAt params bufs n g)).map (slotWrite k params bufs n g) := by
  have hc := bodySubst_agree k params bufs n (Δ := [.int]) (.litInt 0) (.litInt 0) ((0 : Int), ()) g 0 0 rfl rfl
  have wc := Write.Lemmas.eq_nil_of_no_outs (k.count.writes (sctx params bufs n g 0 0) ())
  simp only [StoreKernelT.stepStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hc,
    Body.Lemmas.writes_toAssign_nil hc, wc, Env.set, Env.get, List.nil_append, Int.sub_zero]
  rw [NumLean.KernelLang.Lemmas.forLoop_append_single _ _ _ (slotWrite k params bufs n g)
    (fun j l => by
      obtain ⟨e1, e2⟩ := slotStmt_spec k params bufs n g j (k.count.eval (sctx params bufs n g 0 0) ())
      simp only [e1, e2])]
  rfl

/-- **What a group of the kernel of a store kernel stores**: the stores of the slots of the work item `g`. -/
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

/-- The stores of scalars of the store of a slot. -/
theorem scalarsAt_slotWrite (g s : Nat) :
    Write.scalarsAt 0 (slotWrite k params bufs n g s) = k.slotStores params bufs n g s := by
  unfold StoreKernelT.slotStores
  rw [Write.Lemmas.scalarsAt_eq]
  rfl

/-- **The launch of the kernel of a store kernel stores the stores of the store kernel**, in the same order. -/
theorem outStores_toKernel :
    k.toKernel.outStores params bufs n.dims 0 = k.stores params bufs n := by
  unfold Kernel.outStores Kernel.stores StoreKernelT.stores
  rw [List.flatMap_assoc, ← n.n_eq]
  refine List.flatMap_congr fun g _ => ?_
  rw [evalGroup_toKernel, List.flatMap_map]
  exact List.flatMap_congr fun s _ => scalarsAt_slotWrite k params bufs n g s

/-- **An independent store kernel has an independent kernel.** -/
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

/-- **In an independent launch two slots of a work item do not store to the same scalar of the output.** -/
theorem scalar_ne_of_lt (m : Nat) (h : k.Independent params bufs n m) {g s' s : Nat} (hg : g < n.n) (hlt : s' < s)
    (hs : s < k.countAt params bufs n g) {c c' : Nat} (hc : c < out.outWidth) (hc' : c' < out.outWidth)
    (hin : Stores.InB m ((out.outWidth : Int) * k.destAt params bufs n g s + (c : Int))) :
    (out.outWidth : Int) * k.destAt params bufs n g s' + (c' : Int)
      ≠ (out.outWidth : Int) * k.destAt params bufs n g s + (c : Int) := by
  intro he
  unfold StoreKernelT.Independent Stores.Independent StoreKernelT.stores at h
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_flatMap] at h
  have h1 := (List.pairwise_flatMap.mp (h.1 g (List.mem_range.mpr hg))).2
  rw [List.pairwise_iff_getElem] at h1
  have h2 := h1 s' s (by simpa using Nat.lt_trans hlt hs) (by simpa using hs) hlt
  simp only [List.getElem_range] at h2
  have h3 := h2 _ ((mem_slotStores k params bufs n g s' _).mpr ⟨c', hc', rfl⟩)
    _ ((mem_slotStores k params bufs n g s _).mpr ⟨c, hc, rfl⟩)
  simp only [decide_eq_true_eq] at h3
  exact h3 (he ▸ hin) hin he

/-- The destinations of the stores of scalars of the stores of a list of slots. -/
theorem outDests_slotWrites (g : Nat) (l : List Nat) :
    Write.outDests (l.map (slotWrite k params bufs n g))
      = l.flatMap fun s => (k.slotStores params bufs n g s).map Prod.fst := by
  unfold Write.outDests Write.outDestsAt
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun s _ => congrArg (List.map Prod.fst) (scalarsAt_slotWrite k params bufs n g s)

/-- A scalar of the destination of a slot is among the destinations of the slots of a list that has the slot. -/
theorem mem_slotDests (g : Nat) (l : List Nat) (p : Int) :
    p ∈ (l.flatMap fun s => (k.slotStores params bufs n g s).map Prod.fst) ↔
      ∃ s c, s ∈ l ∧ c < out.outWidth ∧ (out.outWidth : Int) * k.destAt params bufs n g s + (c : Int) = p := by
  constructor
  · intro h
    obtain ⟨s, hs, h⟩ := List.mem_flatMap.mp h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨c, hc, rfl⟩ := (mem_slotStores k params bufs n g s x).mp hx
    exact ⟨s, c, hs, hc, rfl⟩
  · rintro ⟨s, c, hs, hc, rfl⟩
    exact List.mem_flatMap.mpr ⟨s, hs, List.mem_map.mpr ⟨_,
      (mem_slotStores k params bufs n g s _).mpr ⟨c, hc, rfl⟩, rfl⟩⟩

/-- The expressions that the parameters of a body are replaced by perform no load. -/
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

/-- **A store kernel that may store into its input buffer `j` of elements of its type has a kernel that may**:
the loads of the step are the loads of the three bodies, and the value of a slot loads the element at the slot's
own destination before the step stores there. -/
theorem inPlace_toKernel (m j : Nat) (hi : k.Independent params bufs n m) (hs : k.InPlace params bufs n m j) :
    k.toKernel.InPlaceW params bufs n.dims out.outWidth j m := by
  intro g hg
  have hg' : g < n.n := n.n_eq ▸ hg
  obtain ⟨hcount, hslots⟩ := hs g hg'
  intro lid
  have hlid : lid.val = 0 := Nat.lt_one_iff.mp lid.isLt
  rw [hlid]
  show Stmt.Loads (S := wsig k.ksig [] 0) (fun (ws : List (Write R (wsig k.ksig [] 0).outs)) {σ₁ : Ty}
        (b : Var (wsig k.ksig [] 0).bufs σ₁) (i : Int) =>
      InPlaceLoadAt (R := R) (S := k.ksig) [] 0 out.outWidth j m
        ((k.toKernel.outStores params bufs n.dims 0).map Prod.fst)
        (Write.outDests (Write.toOuts (S := k.ksig) (shared := [])
          (k.stepStmt.writes (kctx k params bufs n g) ()))) ws b i)
    (kctx k params bufs n g) k.stepStmt () []
  rw [stepStmt_writes, Write.Lemmas.toOuts_nil_shared, outDests_slotWrites, outStores_toKernel]
  -- the condition of a load in the step, with the stores issued so far
  generalize hP' : (fun (ws : List (Write R ([] ++ k.ksig.outs))) {σ₁ : Ty} (b : Var ([] ++ k.ksig.bufs) σ₁)
      (i : Int) => InPlaceLoadAt (R := R) (S := k.ksig) [] 0 out.outWidth j m ((k.stores params bufs n).map Prod.fst)
        ((List.range (k.countAt params bufs n g)).flatMap fun s => (k.slotStores params bufs n g s).map Prod.fst)
        ws b i) = P'
  have hc := bodySubst_agree k params bufs n (Δ := [.int]) (.litInt 0) (.litInt 0) ((0 : Int), ()) g 0 0 rfl rfl
  have wc := Write.Lemmas.eq_nil_of_no_outs (k.count.writes (sctx params bufs n g 0 0) ())
  -- a load of an element none of whose scalars is a destination of the launch satisfies the condition
  have hfree : ∀ (ws : List (Write R ([] ++ k.ksig.outs))) {σ₁ : Ty} (b : Var k.sig.bufs σ₁) (i : Int),
      FreeLoad out.outWidth j m ((k.stores params bufs n).map Prod.fst) b i → P' ws b i := by
    intro ws σ₁ b i h
    subst hP'
    intro hb c hcw hin hd
    exact absurd hd (h (by simpa using hb) c hcw hin)
  simp only [StoreKernelT.stepStmt, Stmt.Loads, Expr.Loads, true_and, Body.Lemmas.eval_toAssign_nil hc,
    Body.Lemmas.writes_toAssign_nil hc, wc, Env.set, Env.get, Expr.eval, Int.sub_zero]
  refine ⟨Body.Lemmas.loads_toAssign_nil hc [] (fun ws {_} b i h => hfree _ b i h)
    (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.count hcount, fun s hs' => ?_⟩
  have hs'' : s < k.countAt params bufs n g := hs'
  obtain ⟨hdest, hval⟩ := hslots s hs''
  -- the state of the loop before the slot `s`
  rw [NumLean.KernelLang.Lemmas.forLoop_append_single _ _ _ (slotWrite k params bufs n g)
    (fun j' l => by
      obtain ⟨e1, e2⟩ := slotStmt_spec k params bufs n g j' (k.count.eval (sctx params bufs n g 0 0) ())
      simp only [e1, e2])]
  have hd := bodySubst_agree k params bufs n (Δ := [.int, .int, .int]) (.var (.there .here)) (.litInt 0)
    ((0 : Int), (s : Int), k.count.eval (sctx params bufs n g 0 0) (), ()) g s 0 rfl rfl
  have hv := bodySubst_agree k params bufs n (Δ := [out, .int, .int, .int]) (.var (.there (.there .here)))
    (.var (.there .here))
    ((Expr.zeroOf out : Expr (wsig k.ksig [] 0) [.int, .int, .int] out).eval (kctx k params bufs n g)
        (k.dest.eval (sctx params bufs n g s 0) (), (s : Int), k.count.eval (sctx params bufs n g 0 0) (), ()),
      k.dest.eval (sctx params bufs n g s 0) (), (s : Int),
      k.count.eval (sctx params bufs n g 0 0) (), ()) g s (k.dest.eval (sctx params bufs n g s 0) ()) rfl rfl
  have wd := Write.Lemmas.eq_nil_of_no_outs (k.dest.writes (sctx params bufs n g s 0) ())
  simp only [StoreKernelT.slotStmt, Stmt.Loads, Expr.Loads, true_and, and_true, Int.zero_add, List.nil_append,
    Body.Lemmas.eval_toAssign_nil hd, Body.Lemmas.writes_toAssign_nil hd, wd, Env.set, Expr.eval]
  refine ⟨Body.Lemmas.loads_toAssign_nil hd _ (fun ws {_} b i h => hfree _ b i h)
    (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.dest hdest,
    Expr.Lemmas.loads_zeroOf _ _ _ _, ?_⟩
  refine Body.Lemmas.loads_toAssign_nil hv _ (fun ws {σ₁} b i h => ?_)
    (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.val hval
  -- the value of the slot loads the element at its own destination, which no earlier slot stored to
  rw [Write.Lemmas.eq_nil_of_no_outs ws]
  simp only [List.nil_append]
  subst hP'
  intro hb c hcw hin hdm
  have hb' : b.idx = j := hb.trans (Nat.zero_add j)
  have he := h hb' c hcw hin hdm
  subst he
  refine ⟨(mem_slotDests k params bufs n g _ _).mpr ⟨s, c, List.mem_range.mpr hs'', hcw, rfl⟩, ?_⟩
  rw [Write.Lemmas.toOuts_nil_shared]
  show _ ∉ Write.outDests (((List.range s).map (slotWrite k params bufs n g) ++
    ([] : List (Write R k.ksig.outs))) ++ ([] : List (Write R k.ksig.outs)))
  rw [List.append_nil, List.append_nil, outDests_slotWrites]
  intro hmem
  obtain ⟨s0, c0, hs0, hc0, e0⟩ := (mem_slotDests k params bufs n g _ _).mp hmem
  exact scalar_ne_of_lt k params bufs n m hi hg' (List.mem_range.mp hs0) hs'' hcw hc0 hin e0

end StoreKernelT.Lemmas

end NumLean.KernelLang
