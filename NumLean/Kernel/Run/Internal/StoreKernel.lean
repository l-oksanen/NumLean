module

public import NumLean.Kernel.Run.StoreKernel
public import NumLean.Kernel.IR.Internal.SubstLemmas
public import NumLean.Kernel.Run.TensorLemmas
public import NumLean.Kernel.Run.Internal.SharedLemmas
public import NumLean.Kernel.IR.Internal.ElemKernel

/-!
# The kernel of a store kernel issues its stores

The proofs behind `StoreKernel.run` and `StoreKernel.runInPlace` (`Run/StoreKernel/Run.lean`):

* `StoreKernel.Lemmas.evalGroup_toKernel`: the group `g` of `k.toKernel` issues, for every slot `s` of the work
  item `g` in order, the store of `valAt g s` at `destAt g s`;
* `StoreKernel.Lemmas.outStores_toKernel`: the launch of `k.toKernel` stores `k.stores`;
* `StoreKernel.Lemmas.independent_toKernel`: an independent store kernel has an independent kernel.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

omit [ROps R] in
/-- There is no store to a signature without buffers to store to. -/
theorem Write.Lemmas.eq_nil_of_no_outs : ∀ ws : List (Write R ([] : List Ty)), ws = []
  | [] => rfl
  | w :: _ => nomatch w.target

/-- A loop whose step leaves the first component and appends one element computes the list of these elements. -/
theorem Lemmas.forLoop_append_single {α β : Type} (n : Nat) (step : Int → α × List β → α × List β) (a : α)
    (w : Nat → β) (h : ∀ (j : Nat) (l : List β), step (j : Int) (a, l) = (a, l ++ [w j])) (l : List β) :
    forLoop 0 n step (a, l) = (a, l ++ (List.range n).map w) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Lemmas.forLoop_succ, ih, Int.zero_add, h, List.range_succ, List.map_append, List.append_assoc]
    rfl

namespace StoreKernel.Lemmas

variable (k : StoreKernel) (params : Env R k.sig.params) (bufs : Bufs R k.sig.bufs) (n : Grid)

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
  odims := rfl

/-- **The statement of a slot**: it leaves the locals as they are and issues the store of the slot. -/
theorem slotStmt_spec (g j : Nat) (cnt : Int) :
    (k.slotStmt.eval (kctx k params bufs n g) ((j : Int), cnt, ())).2 = (cnt, ()) ∧
    k.slotStmt.writes (kctx k params bufs n g) ((j : Int), cnt, ())
      = [({ τ := .real, target := .here, idx := k.destAt params bufs n g j, val := k.valAt params bufs n g j } :
          Write R k.ksig.outs)] := by
  have hd := bodySubst_agree k params bufs n (Δ := [.int, .int, .int]) (.var (.there .here)) (.litInt 0)
    ((0 : Int), (j : Int), cnt, ()) g j 0 rfl rfl
  have hv := bodySubst_agree k params bufs n (Δ := [.real, .int, .int, .int]) (.var (.there (.there .here)))
    (.var (.there .here)) (litNatVal 0, k.dest.eval (sctx params bufs n g j 0) (), (j : Int), cnt, ()) g j
    (k.dest.eval (sctx params bufs n g j 0) ()) rfl rfl
  have wd := Write.Lemmas.eq_nil_of_no_outs (k.dest.writes (sctx params bufs n g j 0) ())
  have wv := Write.Lemmas.eq_nil_of_no_outs
    (k.val.writes (sctx params bufs n g j (k.dest.eval (sctx params bufs n g j 0) ())) ())
  constructor
  · simp only [StoreKernel.slotStmt, Stmt.eval, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Env.set]
  · simp only [StoreKernel.slotStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hd,
      Body.Lemmas.eval_toAssign_nil hv, Body.Lemmas.writes_toAssign_nil hd, Body.Lemmas.writes_toAssign_nil hv,
      wd, wv, Env.set, Env.get, List.nil_append]
    rfl

/-- The store of the slot `s` of the work item `g`, as a store to the output of the kernel. -/
abbrev slotWrite (g s : Nat) : Write R k.ksig.outs :=
  { τ := .real, target := .here, idx := k.destAt params bufs n g s, val := k.valAt params bufs n g s }

/-- **The step of the kernel of a store kernel issues the stores of the slots of the work item, in order.** -/
theorem stepStmt_writes (g : Nat) :
    k.stepStmt.writes (kctx k params bufs n g) ()
      = (List.range (k.countAt params bufs n g)).map (slotWrite k params bufs n g) := by
  have hc := bodySubst_agree k params bufs n (Δ := [.int]) (.litInt 0) (.litInt 0) ((0 : Int), ()) g 0 0 rfl rfl
  have wc := Write.Lemmas.eq_nil_of_no_outs (k.count.writes (sctx params bufs n g 0 0) ())
  simp only [StoreKernel.stepStmt, Stmt.writes, Expr.eval, Body.Lemmas.eval_toAssign_nil hc,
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

/-- **The launch of the kernel of a store kernel stores the stores of the store kernel**, in the same order. -/
theorem outStores_toKernel :
    k.toKernel.outStores params bufs n.dims 0 = k.stores params bufs n := by
  unfold Kernel.outStores Kernel.stores StoreKernel.stores
  rw [List.flatMap_assoc, ← n.n_eq]
  refine List.flatMap_congr fun g _ => ?_
  rw [evalGroup_toKernel, List.flatMap_map]
  simp only [Write.scalarsAt, Var.idx, ite_true]
  generalize List.range (k.countAt params bufs n g) = l
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.map_cons, ih, List.singleton_append]

/-- **An independent store kernel has an independent kernel.** -/
theorem independent_toKernel (m : Nat) (h : k.Independent params bufs n m) :
    k.toKernel.Independent params bufs n.dims m := by
  refine ⟨fun g _ => ?_, ?_⟩
  · have hs : Stmt.StepSafe (S := k.ksig) (shared := []) (d := 0) k.toKernel.lsize n.dims params bufs g
        k.stepStmt :=
      Prog.Lemmas.stepSafe_of_noShared _ _ _ _ _ _ (by simp [Stmt.sharedStores])
    have ha : (Prog.step k.stepStmt : Prog k.ksig [] 0 []).AllSteps
        (fun s => Stmt.StepSafe (S := k.ksig) (shared := []) k.toKernel.lsize n.dims params bufs g s) := hs
    exact Prog.Lemmas.raceFree_of_allSteps (S := k.ksig) (shared := []) k.toKernel.lsize n.dims params bufs g _ ha () _
  · rw [outStores_toKernel]
    exact h

end StoreKernel.Lemmas

end NumLean.KernelLang
