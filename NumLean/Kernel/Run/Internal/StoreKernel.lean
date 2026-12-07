/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.LoadsLemmas
public import NumLean.Kernel.Run.InPlaceLemmas
public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Kernel.IR.SubstLemmas
public import NumLean.Kernel.Run.LaunchLemmas
public import NumLean.Kernel.Run.SharedLemmas
public import NumLean.Kernel.IR.Internal.ElemKernel
public import NumLean.Kernel.Run.Internal.ElemKernel

/-!
# The kernel of a store kernel issues its stores

The proofs behind the launches of store kernels (`Run/StoreKernel/Run.lean`), in the namespace
`StoreKernel.Internal`; the ones to use are stated in `Run/StoreKernelLemmas.lean`, in `StoreKernel.Lemmas`.

* `Expr.Internal.loads_zeroOf`: the zero of a type performs no load; `PreBody.Internal.loads_mono`;
* `mem_slotStores`, `mem_storesW`, `mem_destsW`: the stores of scalars of a launch, and their destinations;
* `stores_real`: **for an output of reals, one store per slot**, at its destination;
* `scalar_dest_inj`: the scalar `w d + c` determines the element `d` and the component `c`;
* `independent_of_injW`: a launch is independent when the element destination determines the work item and the
  slot;
* `evalGroup_toKernel`, `outStores_toKernel`: the launch of `k.toKernel` stores `k.stores`;
* `independent_toKernel`: an independent store kernel has an independent kernel;
* `inPlace_toKernel`: a store kernel that may store into an input buffer of elements of `w` scalars has a kernel
  that may (`Kernel.InPlaceW`).
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ROps R] in
/-- There is no store to a signature without buffers to store to. -/
theorem Write.Internal.eq_nil_of_no_outs : ∀ ws : List (Write R ([] : List Ty)), ws = []
  | [] => rfl
  | w :: _ => nomatch w.target

/-- A loop whose step leaves the first component and appends one element computes the list of these elements. -/
theorem Internal.forLoop_append_single {α β : Type} (n : Nat) (step : Int → α × List β → α × List β) (a : α)
    (w : Nat → β) (h : ∀ (j : Nat) (l : List β), step (j : Int) (a, l) = (a, l ++ [w j])) (l : List β) :
    forLoop 0 n step (a, l) = (a, l ++ (List.range n).map w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Lemmas.forLoop_succ, ih, Int.zero_add, h, List.range_succ, List.map_append, List.append_assoc]
    rfl

/-- The zero of a type performs no load. -/
theorem Expr.Internal.loads_zeroOf {S : Sig} {Γ : List Ty} (τ : Ty) (P : {σ : Ty} → Var S.bufs σ → Int → Prop)
    (c : Ctx R S) (ρ : Env R Γ) : (Expr.zeroOf τ : Expr S Γ τ).Loads P c ρ := by
  cases τ with
  | uint b => cases b <;> exact fun i => i.elim0
  | iarr s => exact fun i => i.elim0
  | _ => trivial

/-- The loads of a prelude body satisfy `Q` when they satisfy `P` and `P` implies `Q`. -/
theorem PreBody.Internal.loads_mono {S : Sig} {Q Q' : {σ : Ty} → Var S.bufs σ → Int → Prop}
    (h : ∀ {σ : Ty} (b : Var S.bufs σ) (i : Int), Q b i → Q' b i) :
    {P : Option Ty} → (b : PreBody S P) → (c : Ctx R (ssig S)) → b.Loads Q c → b.Loads Q' c
  | none, _, _, _ => trivial
  | some _, b, _, hb => Body.Lemmas.loads_mono (S := ssig S) h b () hb

namespace StoreKernel.Internal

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

variable {out : Ty} {P : Option Ty} (k : StoreKernel out P) (params : Env R k.sig.params)
  (bufs : Bufs R k.sig.bufs) (n : Grid)

/-- The stores of scalars of a slot. -/
theorem mem_slotStores (i s : Nat) (x : Int × R) :
    x ∈ k.slotStores params bufs n i s ↔
      ∃ c, c < out.outWidth ∧
        x = ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int),
          out.scalar (k.valAt params bufs n i s) c) := by
  unfold StoreKernel.slotStores
  constructor
  · intro h
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp h
    exact ⟨c, List.mem_range.mp hc, rfl⟩
  · rintro ⟨c, hc, rfl⟩
    exact List.mem_map.mpr ⟨c, List.mem_range.mpr hc, rfl⟩

/-- **The stores of scalars of a launch**: the scalar `c` of the value of the slot `s` of the work item `i`, at
the scalar `w * dest + c` of the output. -/
theorem mem_storesW (x : Int × R) :
    x ∈ k.stores params bufs n ↔
      ∃ i s c, i < n.n ∧ s < k.countAt params bufs n i ∧ c < out.outWidth ∧
        x = ((out.outWidth : Int) * k.destAt params bufs n i s + (c : Int),
          out.scalar (k.valAt params bufs n i s) c) := by
  unfold StoreKernel.stores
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
theorem mem_destsW (p : Int) :
    p ∈ (k.stores params bufs n).map Prod.fst ↔
      ∃ i s c, i < n.n ∧ s < k.countAt params bufs n i ∧ c < out.outWidth ∧
        (out.outWidth : Int) * k.destAt params bufs n i s + (c : Int) = p := by
  constructor
  · intro h
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp h
    obtain ⟨i, s, c, hi, hs, hc, rfl⟩ := (mem_storesW k params bufs n x).mp hx
    exact ⟨i, s, c, hi, hs, hc, rfl⟩
  · rintro ⟨i, s, c, hi, hs, hc, rfl⟩
    exact List.mem_map.mpr ⟨_, (mem_storesW k params bufs n _).mpr ⟨i, s, c, hi, hs, hc, rfl⟩, rfl⟩

/-- The stores of scalars of a slot are independent: the components go to different scalars. -/
theorem independent_slotStores (m i s : Nat) : Stores.Independent m (k.slotStores params bufs n i s) := by
  unfold Stores.Independent StoreKernel.slotStores
  refine List.Nodup.sublist (List.Sublist.map _ List.filter_sublist) ?_
  rw [List.map_map]
  refine List.nodup_range.map fun a b hab => ?_
  have : (out.outWidth : Int) * k.destAt params bufs n i s + (a : Int)
      = (out.outWidth : Int) * k.destAt params bufs n i s + (b : Int) := hab
  omega

/-- **Independence from the destinations**: the element destination determines the work item and the slot. -/
theorem independent_of_injW (m : Nat)
    (h : ∀ i s i' s', i < n.n → s < k.countAt params bufs n i → i' < n.n → s' < k.countAt params bufs n i' →
      k.destAt params bufs n i s = k.destAt params bufs n i' s' → i = i' ∧ s = s') :
    k.Independent params bufs n m := by
  unfold StoreKernel.Independent StoreKernel.stores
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

/-- **The stores of a store kernel of reals**: one store per slot, of its value at its destination. -/
theorem stores_real (k : StoreKernel .real P) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) :
    k.stores params bufs n = (List.range n.n).flatMap fun i => (List.range (k.countAt params bufs n i)).map
      fun s => (k.destAt params bufs n i s, k.valAt params bufs n i s) := by
  unfold StoreKernel.stores
  refine List.flatMap_congr fun i _ => ?_
  generalize List.range (k.countAt params bufs n i) = l
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.flatMap_cons, ih, List.map_cons]
    simp only [StoreKernel.slotStores, Ty.outWidth, Ty.scalar, List.range_one, List.map_cons, List.map_nil,
      Nat.cast_one, Int.one_mul, Nat.cast_zero, Int.add_zero, List.singleton_append]

/-! ### The kernel of a store kernel -/

/-- The context of the step of `k.toKernel` for the group `g`. -/
abbrev kctx (g : Nat) : Ctx R (stepSig k.ksig [] 0) :=
  stepCtx (S := k.ksig) (shared := []) (d := 0) n.dims params bufs g () () 0

/-- A body of `count`, `dest` or `pre`, placed in the step with the slot `slot` and the destination `dest`, sees
the context of the store kernel with their values. -/
theorem bodySubst_agree {Δ : List Ty} (slot dest : Expr (stepSig k.ksig [] 0) Δ .int) (δ : Env R Δ) (g s : Nat) (d : Int)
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

/-- The value body, placed in the statement of the slot `j` with the destination `d` and the prelude `t` as
locals, sees the context of the value of the slot. -/
theorem valSubst_agree (g j : Nat) (t : PreVal R P) (cnt : Int) (v : out.denote R) (d : Int) :
    (k.valSubst (.var (.there (.there .here))) (.var (.there .here)) (StoreKernel.preVar P)).Agree
      (vctx params bufs n g j d P t) (kctx k params bufs n g)
      ((v, d, (j : Int), Env.pre P t ((cnt, ()) : Env R [.int])) :
        Env R (out :: .int :: .int :: (withPre P [.int]))) where
  param := fun {_} x => by
    cases P with
    | none =>
      cases x with
      | here => rfl
      | there x =>
        cases x with
        | here => rfl
        | there x => rfl
    | some τ =>
      cases x with
      | here => rfl
      | there x =>
        cases x with
        | here => rfl
        | there x =>
          cases x with
          | here => rfl
          | there x => rfl
  buf := fun _ => rfl
  gid := rfl
  gaxis _ _ := rfl
  odim _ := rfl

omit [ROps R] in
/-- The local of the number of slots holds it. -/
theorem get_cntVar (t : PreVal R P) (ρ : Env R [.int]) :
    (Env.pre P t ρ).get (StoreKernel.cntVar P) = ρ.1 := by
  cases P <;> rfl

/-- The store of the slot `s` of the work item `g`, as a store to the output of the kernel. -/
abbrev slotWrite (g s : Nat) : Write R k.ksig.outs :=
  { τ := out, target := .here, idx := k.destAt params bufs n g s, val := k.valAt params bufs n g s }

/-- **The statement of a slot**: it leaves the locals as they are and issues the store of the slot. -/
theorem slotStmt_spec (g j : Nat) (cnt : Int) :
    (k.slotStmt.eval (kctx k params bufs n g)
        ((j : Int), Env.pre P (k.preAt params bufs n g) ((cnt, ()) : Env R [.int]))).2
      = Env.pre P (k.preAt params bufs n g) ((cnt, ()) : Env R [.int]) ∧
    k.slotStmt.writes (kctx k params bufs n g)
        ((j : Int), Env.pre P (k.preAt params bufs n g) ((cnt, ()) : Env R [.int]))
      = [slotWrite k params bufs n g j] := by
  have hd := bodySubst_agree k params bufs n (Δ := .int :: .int :: (withPre P [.int])) (.var (.there .here))
    (.litInt 0) ((0 : Int), (j : Int), Env.pre P (k.preAt params bufs n g) ((cnt, ()) : Env R [.int])) g j 0 rfl rfl
  have hv := valSubst_agree k params bufs n g j (k.preAt params bufs n g) cnt
    ((Expr.zeroOf out : Expr (stepSig k.ksig [] 0) (.int :: .int :: (withPre P [.int])) out).eval
      (kctx k params bufs n g)
      (k.dest.eval (sctx params bufs n g j 0) (), (j : Int), Env.pre P (k.preAt params bufs n g) (cnt, ())))
    (k.dest.eval (sctx params bufs n g j 0) ())
  have wd := Write.Internal.eq_nil_of_no_outs (k.dest.writes (sctx params bufs n g j 0) ())
  have wv := Write.Internal.eq_nil_of_no_outs
    (k.val.writes (vctx params bufs n g j (k.dest.eval (sctx params bufs n g j 0) ()) P
      (k.preAt params bufs n g)) ())
  constructor
  · simp only [StoreKernel.slotStmt, Stmt.eval, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Env.set]
  · simp only [StoreKernel.slotStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Body.Lemmas.writes_toAssign_nil hd, Body.Lemmas.writes_toAssign_nil hv,
      wd, wv, Env.set, Env.get, List.nil_append]
    rfl

/-- **The loop over the slots issues the stores of the slots of the work item, in order.** -/
theorem loopStmt_writes (g : Nat) :
    k.loopStmt.writes (kctx k params bufs n g)
        (Env.pre P (k.preAt params bufs n g) ((k.count.eval (sctx params bufs n g 0 0) (), ()) : Env R [.int]))
      = (List.range (k.countAt params bufs n g)).map (slotWrite k params bufs n g) := by
  simp only [StoreKernel.loopStmt, Stmt.writes, Expr.eval, get_cntVar, Int.sub_zero]
  rw [NumLean.KernelLang.Internal.forLoop_append_single _ _ _ (slotWrite k params bufs n g)
    (fun j l => by
      obtain ⟨e1, e2⟩ := slotStmt_spec k params bufs n g j (k.count.eval (sctx params bufs n g 0 0) ())
      simp only [e1, e2])]
  rfl

/-- **The step of the kernel of a store kernel issues the stores of the slots of the work item, in order.** -/
theorem stepStmt_writes (g : Nat) :
    k.stepStmt.writes (kctx k params bufs n g) ()
      = (List.range (k.countAt params bufs n g)).map (slotWrite k params bufs n g) := by
  have hc := bodySubst_agree k params bufs n (Δ := [.int]) (.litInt 0) (.litInt 0) ((0 : Int), ()) g 0 0 rfl rfl
  have wc := Write.Internal.eq_nil_of_no_outs (k.count.writes (sctx params bufs n g 0 0) ())
  have hl := loopStmt_writes k params bufs n g
  simp only [StoreKernel.stepStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hc,
    Body.Lemmas.writes_toAssign_nil hc, wc, Env.set, List.nil_append]
  cases P with
  | none => exact hl
  | some τ =>
    have hp := bodySubst_agree k params bufs n (Δ := [τ, .int]) (.litInt 0) (.litInt 0)
      ((Expr.zeroOf τ : Expr (stepSig k.ksig [] 0) [.int] τ).eval (kctx k params bufs n g)
        (k.count.eval (sctx params bufs n g 0 0) (), ()), k.count.eval (sctx params bufs n g 0 0) (), ())
      g 0 0 rfl rfl
    have wp := Write.Internal.eq_nil_of_no_outs (Body.writes (sctx params bufs n g 0 0) k.pre ())
    simp only [StoreKernel.preStmt, Stmt.writes, Body.Lemmas.eval_toAssign_nil hp,
      Body.Lemmas.writes_toAssign_nil hp, wp, Env.set, List.nil_append]
    exact hl

/-- **What a group of the kernel of a store kernel stores**: the stores of the slots of the work item `g`. -/
theorem evalGroup_toKernel (g : Nat) :
    k.toKernel.evalGroup params bufs n.dims g
      = (List.range (k.countAt params bufs n g)).map (slotWrite k params bufs n g) := by
  have h := stepStmt_writes k params bufs n g
  show (([] : List (Write R k.ksig.outs)) ++ (List.finRange 1).flatMap fun lid : Fin 1 =>
      Write.toOuts (S := k.ksig) (shared := [])
        (Vector.ofFn fun lid : Fin 1 => k.stepStmt.writes
          (stepCtx (S := k.ksig) (shared := []) (d := 0) n.dims params bufs g () () lid.val) ())[lid]) = _
  simp only [List.nil_append, List.finRange_succ, List.finRange_zero, List.map_nil, List.flatMap_cons,
    List.flatMap_nil, List.append_nil, Write.Internal.toOuts_nil_shared, Fin.getElem_fin, Vector.getElem_ofFn]
  exact h

/-- The stores of scalars of the store of a slot. -/
theorem scalarsAt_slotWrite (g s : Nat) :
    Write.scalarsAt 0 (slotWrite k params bufs n g s) = k.slotStores params bufs n g s := by
  unfold StoreKernel.slotStores
  rw [Write.Internal.scalarsAt_eq]
  rfl

/-- **The launch of the kernel of a store kernel stores the stores of the store kernel**, in the same order. -/
theorem outStores_toKernel :
    k.toKernel.outStores params bufs n.dims 0 = k.stores params bufs n := by
  unfold Kernel.outStores Kernel.stores StoreKernel.stores
  rw [List.flatMap_assoc, ← n.n_eq]
  refine List.flatMap_congr fun g _ => ?_
  rw [evalGroup_toKernel, List.flatMap_map]
  exact List.flatMap_congr fun s _ => scalarsAt_slotWrite k params bufs n g s

/-- **An independent store kernel has an independent kernel.** -/
theorem independent_toKernel (m : Nat) (h : k.Independent params bufs n m) :
    k.toKernel.Independent params bufs n.dims m := by
  refine Kernel.Lemmas.independent_of (fun g _ => ?_) ?_
  · have hs : Stmt.StepSafe (S := k.ksig) (shared := []) (d := 0) k.toKernel.groupSize n.dims params bufs g
        k.stepStmt :=
      Prog.Lemmas.stepSafe_of_noShared _ _ _ _ _ _ (by
        cases P <;> simp [StoreKernel.stepStmt, StoreKernel.preStmt, StoreKernel.loopStmt, Stmt.sharedStores])
    have ha : (Prog.step k.stepStmt : Prog k.ksig [] 0 []).AllSteps
        (fun s => Stmt.StepSafe (S := k.ksig) (shared := []) k.toKernel.groupSize n.dims params bufs g s) := hs
    exact Prog.Lemmas.raceFree_of_allSteps (S := k.ksig) (shared := []) k.toKernel.groupSize n.dims params bufs g _ ha () _
  · rw [outStores_toKernel]
    exact h

/-- **In an independent launch two slots of a work item do not store to the same scalar of the output.** -/
theorem slotDests_disjoint (m : Nat) (h : k.Independent params bufs n m) {g s' s : Nat} (hg : g < n.n)
    (hlt : s' < s) (hs : s < k.countAt params bufs n g) {x : Int} (hin : Stores.InB m x)
    (hx : x ∈ (k.slotStores params bufs n g s).map Prod.fst) :
    x ∉ (k.slotStores params bufs n g s').map Prod.fst := by
  intro hx'
  unfold StoreKernel.Independent Stores.Independent StoreKernel.stores at h
  rw [List.Nodup, List.pairwise_map, List.pairwise_filter, List.pairwise_flatMap] at h
  have h1 := (List.pairwise_flatMap.mp (h.1 g (List.mem_range.mpr hg))).2
  rw [List.pairwise_iff_getElem] at h1
  have h2 := h1 s' s (by simpa using Nat.lt_trans hlt hs) (by simpa using hs) hlt
  simp only [List.getElem_range] at h2
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hx'
  obtain ⟨b, hb, he⟩ := List.mem_map.mp hx
  have h3 := h2 a ha b hb
  simp only [decide_eq_true_eq] at h3
  exact h3 hin (he ▸ hin) he.symm

/-- The destinations of the stores of scalars of the stores of a list of slots. -/
theorem outDests_slotWrites (g : Nat) (l : List Nat) :
    Write.outDests (l.map (slotWrite k params bufs n g))
      = l.flatMap fun s => (k.slotStores params bufs n g s).map Prod.fst := by
  unfold Write.outDests Write.outDestsAt
  rw [List.flatMap_map, List.map_flatMap]
  exact List.flatMap_congr fun s _ => congrArg (List.map Prod.fst) (scalarsAt_slotWrite k params bufs n g s)

/-- The expressions that the parameters of a body of `count`, `dest` or `pre` are replaced by perform no load. -/
theorem bodySubst_noLoads {Δ : List Ty} (slot dest : Expr (stepSig k.ksig [] 0) Δ .int)
    (Q : {σ₁ : Ty} → Var (stepSig k.ksig [] 0).bufs σ₁ → Int → Prop) (c' : Ctx R (stepSig k.ksig [] 0)) (δ : Env R Δ)
    (hs : slot.Loads Q c' δ) (hd : dest.Loads Q c' δ) {τ : Ty} (v : Var (ssig k.sig).params τ) :
    ((k.bodySubst slot dest).param v).Loads Q c' δ := by
  cases v with
  | here => exact hs
  | there v =>
    cases v with
    | here => exact hd
    | there v => trivial

/-- The expressions that the parameters of the value body are replaced by in the statement of a slot perform no
load. -/
theorem valSubst_noLoads (Q : {σ₁ : Ty} → Var (stepSig k.ksig [] 0).bufs σ₁ → Int → Prop)
    (c' : Ctx R (stepSig k.ksig [] 0)) (δ : Env R (out :: .int :: .int :: (withPre P [.int]))) {τ : Ty}
    (v : Var (vsig k.sig P).params τ) :
    ((k.valSubst (.var (.there (.there .here))) (.var (.there .here)) (StoreKernel.preVar P)).param v).Loads
      Q c' δ := by
  cases P with
  | none =>
    cases v with
    | here => trivial
    | there v =>
      cases v with
      | here => trivial
      | there v => trivial
  | some τ =>
    cases v with
    | here => trivial
    | there v =>
      cases v with
      | here => trivial
      | there v =>
        cases v with
        | here => trivial
        | there v => trivial

/-- **A store kernel that may store into its input buffer `j` of elements of `w` scalars has a kernel that
may**: the loads of the step are the loads of the bodies, and the value of a slot loads the elements of the
slot's own scalars before the step stores there. -/
theorem inPlace_toKernel (m w j : Nat) (hi : k.Independent params bufs n m) (hs : k.InPlaceW params bufs n m w j) :
    k.toKernel.InPlaceW params bufs n.dims w j m := by
  intro g hg
  have hg' : g < n.n := n.n_eq ▸ hg
  obtain ⟨hcount, hpre, hslots⟩ := hs g hg'
  intro lid
  have hlid : lid.val = 0 := Nat.lt_one_iff.mp lid.isLt
  rw [hlid]
  show Stmt.Loads (S := stepSig k.ksig [] 0) (fun (ws : List (Write R (stepSig k.ksig [] 0).outs)) {σ₁ : Ty}
        (b : Var (stepSig k.ksig [] 0).bufs σ₁) (i : Int) =>
      InPlaceLoadAt (R := R) (S := k.ksig) [] 0 w j m
        ((k.toKernel.outStores params bufs n.dims 0).map Prod.fst)
        (Write.outDests (Write.toOuts (S := k.ksig) (shared := [])
          (k.stepStmt.writes (kctx k params bufs n g) ()))) ws b i)
    (kctx k params bufs n g) k.stepStmt () []
  rw [stepStmt_writes, Write.Internal.toOuts_nil_shared, outDests_slotWrites, outStores_toKernel]
  -- the condition of a load in the step, with the stores issued so far
  generalize hP' : (fun (ws : List (Write R ([] ++ k.ksig.outs))) {σ₁ : Ty} (b : Var ([] ++ k.ksig.bufs) σ₁)
      (i : Int) => InPlaceLoadAt (R := R) (S := k.ksig) [] 0 w j m ((k.stores params bufs n).map Prod.fst)
        ((List.range (k.countAt params bufs n g)).flatMap fun s => (k.slotStores params bufs n g s).map Prod.fst)
        ws b i) = P'
  have hc := bodySubst_agree k params bufs n (Δ := [.int]) (.litInt 0) (.litInt 0) ((0 : Int), ()) g 0 0 rfl rfl
  have wc := Write.Internal.eq_nil_of_no_outs (k.count.writes (sctx params bufs n g 0 0) ())
  -- a load of an element none of whose scalars is a destination of the launch satisfies the condition
  have hfree : ∀ (ws : List (Write R ([] ++ k.ksig.outs))) {σ₁ : Ty} (b : Var k.sig.bufs σ₁) (i : Int),
      FreeLoad w j m ((k.stores params bufs n).map Prod.fst) b i → P' ws b i := by
    intro ws σ₁ b i h
    subst hP'
    intro hb c hcw hin hd
    exact absurd hd (h (by simpa using hb) c hcw hin)
  -- the loop over the slots, after the stores of no slot
  have hloop : k.loopStmt.Loads P' (kctx k params bufs n g)
      (Env.pre P (k.preAt params bufs n g) ((k.count.eval (sctx params bufs n g 0 0) (), ()) : Env R [.int]))
      [] := by
    simp only [StoreKernel.loopStmt, Stmt.Loads, Expr.Loads, true_and, Expr.eval, get_cntVar, Int.sub_zero]
    intro s hs'
    have hs'' : s < k.countAt params bufs n g := hs'
    obtain ⟨hdest, hval⟩ := hslots s hs''
    -- the state of the loop before the slot `s`
    rw [NumLean.KernelLang.Internal.forLoop_append_single _ _ _ (slotWrite k params bufs n g)
      (fun j' l => by
        obtain ⟨e1, e2⟩ := slotStmt_spec k params bufs n g j' (k.count.eval (sctx params bufs n g 0 0) ())
        simp only [e1, e2])]
    have hd := bodySubst_agree k params bufs n (Δ := .int :: .int :: (withPre P [.int])) (.var (.there .here))
      (.litInt 0) ((0 : Int), (s : Int),
        Env.pre P (k.preAt params bufs n g) ((k.count.eval (sctx params bufs n g 0 0) (), ()) : Env R [.int]))
      g s 0 rfl rfl
    have hv := valSubst_agree k params bufs n g s (k.preAt params bufs n g)
      (k.count.eval (sctx params bufs n g 0 0) ())
      ((Expr.zeroOf out : Expr (stepSig k.ksig [] 0) (.int :: .int :: (withPre P [.int])) out).eval
        (kctx k params bufs n g)
        (k.dest.eval (sctx params bufs n g s 0) (), (s : Int),
          Env.pre P (k.preAt params bufs n g) ((k.count.eval (sctx params bufs n g 0 0) (), ()) : Env R [.int])))
      (k.dest.eval (sctx params bufs n g s 0) ())
    have wd := Write.Internal.eq_nil_of_no_outs (k.dest.writes (sctx params bufs n g s 0) ())
    simp only [StoreKernel.slotStmt, Stmt.Loads, Expr.Loads, true_and, and_true, Int.zero_add, List.nil_append,
      Body.Lemmas.eval_toAssign_nil hd, Body.Lemmas.writes_toAssign_nil hd, wd, Env.set, Expr.eval]
    refine ⟨Body.Lemmas.loads_toAssign_nil hd _ (fun ws {_} b i h => hfree _ b i h)
      (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
      (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.dest hdest,
      Expr.Internal.loads_zeroOf _ _ _ _, ?_⟩
    refine Body.Lemmas.loads_toAssign_nil hv _ (fun ws {σ₁} b i h => ?_)
      (fun ws {_} v => valSubst_noLoads k _ _ _ v)
      (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.val hval
    -- the value of the slot loads the elements of its own scalars, which no earlier slot stored to
    rw [Write.Internal.eq_nil_of_no_outs ws]
    simp only [List.nil_append]
    subst hP'
    intro hb c hcw hin hdm
    have hb' : b.idx = j := hb.trans (Nat.zero_add j)
    have hown := h hb' c hcw hin hdm
    refine ⟨List.mem_flatMap.mpr ⟨s, List.mem_range.mpr hs'', hown⟩, ?_⟩
    rw [Write.Internal.toOuts_nil_shared]
    show _ ∉ Write.outDests (((List.range s).map (slotWrite k params bufs n g) ++
      ([] : List (Write R k.ksig.outs))) ++ ([] : List (Write R k.ksig.outs)))
    rw [List.append_nil, List.append_nil, outDests_slotWrites]
    intro hmem
    obtain ⟨s0, hs0, e0⟩ := List.mem_flatMap.mp hmem
    exact slotDests_disjoint k params bufs n m hi hg' (List.mem_range.mp hs0) hs'' hin hown e0
  simp only [StoreKernel.stepStmt, Stmt.Loads, Expr.Loads, true_and, Body.Lemmas.eval_toAssign_nil hc,
    Body.Lemmas.writes_toAssign_nil hc, wc, Env.set, Expr.eval, List.nil_append]
  refine ⟨Body.Lemmas.loads_toAssign_nil hc [] (fun ws {_} b i h => hfree _ b i h)
    (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
    (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.count hcount, ?_⟩
  cases P with
  | none => exact hloop
  | some τ =>
    have hp := bodySubst_agree k params bufs n (Δ := [τ, .int]) (.litInt 0) (.litInt 0)
      ((Expr.zeroOf τ : Expr (stepSig k.ksig [] 0) [.int] τ).eval (kctx k params bufs n g)
        (k.count.eval (sctx params bufs n g 0 0) (), ()), k.count.eval (sctx params bufs n g 0 0) (), ())
      g 0 0 rfl rfl
    have wp := Write.Internal.eq_nil_of_no_outs (Body.writes (sctx params bufs n g 0 0) k.pre ())
    simp only [StoreKernel.preStmt, Stmt.Loads, Body.Lemmas.eval_toAssign_nil hp,
      Body.Lemmas.writes_toAssign_nil hp, wp, Env.set, List.nil_append]
    exact ⟨Expr.Internal.loads_zeroOf _ _ _ _, Body.Lemmas.loads_toAssign_nil hp [] (fun ws {_} b i h => hfree _ b i h)
      (fun ws {_} v => bodySubst_noLoads k _ _ _ _ _ (by trivial) (by trivial) v)
      (fun _ => ⟨trivial, fun _ _ => trivial, fun _ => trivial⟩) .here k.pre hpre, hloop⟩

end StoreKernel.Internal

end NumLean.KernelLang
