/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval
public import NumLean.Kernel.IR.Internal.Eval

/-!
# Lemmas for reasoning about kernels

The evaluation functions unfold by `simp` (`ElemKernel.evalAt`, `Body.eval`, `Stmt.eval`, `Expr.eval`, `Env.get`,
`Env.set` and the operation tables). What is left is about loops and loads:

* `Lemmas.forLoop_zero`, `Lemmas.forLoop_succ`: a loop is its last iteration after the loop without it;
* `Lemmas.forLoop_inv_count`, `Lemmas.forLoop_inv_idx`: the invariant of a loop by the number of iterations, and
  two loops whose iterations agree where such an invariant holds;
* `Lemmas.forLoop_congr_states`: a loop computes the same with a step that agrees on the states it goes through;
* `Lemmas.forLoop_map`: a function of the state that commutes with the step commutes with the loop (the projection
  from the environment to the variables a loop really changes);
* `Lemmas.forLoop_acc`, `Lemmas.forLoop_acc_fst`: a loop `acc := acc + f i` leaves the left-associated sum `accSum` in `acc`;
* `BufView.Lemmas.read_natCast`: a load at an index in bounds is the element.
* `Stmt.Lemmas.writes_eq_nil`: a kernel without writable buffers issues no store; `Stmt.Lemmas.writes_loop_fst`: the
  environment a loop leaves does not depend on the stores it issues.
* Variables, environments and buffers: `Var.Lemmas.eq_of_idx` (**the same index is the same variable**),
  `split_inl_eq`, `split_inr_eq`, `split_spec`, `split_inl`, `split_idx` (`Var.split` on `Var.inl`, `Var.inr`),
  `castTo?_self`, `castTo?_ne`; `Env.Lemmas.get_set_self`, `get_set_ne`, `get_append_inl`, `get_append_inr`,
  `set_append_inl`, `set_append_inr`; `Bufs.Lemmas.get_append_inl`, `get_append_inr`.

The long proofs (`Stmt.Lemmas.writes_target_mem`, `Stmt.Lemmas.mem_writes_groupFor`,
`Lemmas.perm_groupFor_positions`) and the proofs of the lemmas they need are in `IR/Internal/Eval.lean`; such a
theorem reads `:= Internal.<name> …` here.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {α β : Type}

theorem Lemmas.forLoop.go_succ (lo : Int) (step : Int → α → α) (k n : Nat) (a : α) :
    forLoop.go lo step k (n + 1) a = step (lo + (k + n : Nat)) (forLoop.go lo step k n a) :=
  Internal.forLoop.go_succ lo step k n a

@[simp] theorem Lemmas.forLoop_zero (lo : Int) (step : Int → α → α) (a : α) : forLoop lo 0 step a = a := rfl

theorem Lemmas.forLoop_succ (lo : Int) (n : Nat) (step : Int → α → α) (a : α) :
    forLoop lo (n + 1) step a = step (lo + n) (forLoop lo n step a) :=
  Internal.forLoop_succ lo n step a

/-- A loop computes the same with another step that agrees with its step on the states the loop goes through. -/
theorem Lemmas.forLoop_congr_states (lo : Int) (n : Nat) (step step' : Int → α → α) (a : α)
    (h : ∀ j : Nat, j < n → step' (lo + j) (forLoop lo j step a) = step (lo + j) (forLoop lo j step a)) :
    forLoop lo n step' a = forLoop lo n step a := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Lemmas.forLoop_succ, Lemmas.forLoop_succ, ih fun j hj => h j (Nat.lt_succ_of_lt hj)]
    exact h n (Nat.lt_succ_self n)

/-- A function of the state that commutes with every step commutes with the loop. -/
theorem Lemmas.forLoop_map (g : α → β) (lo : Int) (n : Nat) (step : Int → α → α) (step' : Int → β → β)
    (h : ∀ i a, g (step i a) = step' i (g a)) (a : α) :
    g (forLoop lo n step a) = forLoop lo n step' (g a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lemmas.forLoop_succ, Lemmas.forLoop_succ, h, ih]

/-- A loop whose step ignores the index is an iterate. -/
theorem Lemmas.forLoop_const (lo : Int) (n : Nat) (f : α → α) (a : α) : forLoop lo n (fun _ => f) a = (f^[n]) a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lemmas.forLoop_succ, ih, Function.iterate_succ_apply']

/-- What holds before a loop and is kept by every iteration holds after it. -/
theorem Lemmas.forLoop_ind (P : α → Prop) (lo : Int) (n : Nat) (step : Int → α → α) (a : α) (h0 : P a)
    (hs : ∀ i a, P a → P (step i a)) : P (forLoop lo n step a) :=
  Internal.forLoop_ind P lo n step a h0 hs

/-- **The invariant of a loop, by the number of iterations**: what holds before the loop for `0`, and is carried
from `k` to `k + 1` by the iteration with the index `lo + k`, holds after the loop for the count. -/
theorem Lemmas.forLoop_inv_count (P : Nat → α → Prop) (lo : Int) (n : Nat) (step : Int → α → α) (a : α)
    (h0 : P 0 a) (hs : ∀ k a, k < n → P k a → P (k + 1) (step (lo + k) a)) : P n (forLoop lo n step a) := by
  have key : ∀ k, k ≤ n → P k (forLoop lo k step a) := by
    intro k
    induction k with
    | zero => intro _; exact h0
    | succ k ih => intro hk; rw [Lemmas.forLoop_succ]; exact hs k _ (by omega) (ih (by omega))
  exact key n (Nat.le_refl _)

/-- **Two loops whose iterations agree where an invariant of the iteration number holds** compute the same, and
the invariant of the last number holds after them. -/
theorem Lemmas.forLoop_inv_idx (J : Nat → α → Prop) (l : Int) (f g : Int → α → α) (cnt : Nat)
    (h : ∀ k, k < cnt → ∀ a, J k a → f (l + k) a = g (l + k) a ∧ J (k + 1) (g (l + k) a)) (a0 : α) (h0 : J 0 a0) :
    forLoop l cnt f a0 = forLoop l cnt g a0 ∧ J cnt (forLoop l cnt g a0) :=
  Lemmas.forLoop_inv_count (fun k b => forLoop l k f a0 = b ∧ J k b) l cnt g a0 ⟨rfl, h0⟩
    fun k b hk hb => by
      obtain ⟨e, j⟩ := h k hk b hb.2
      exact ⟨by rw [Lemmas.forLoop_succ, hb.1, e], j⟩

/-- **The stores a statement issues go to the buffers it names**: the buffer of every issued store is one of
`Stmt.storesTo`. -/
theorem Stmt.Lemmas.writes_target_mem {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    {S : Sig} (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (w : Write R S.outs), w ∈ s.writes c ρ → w.target.idx ∈ s.storesTo :=
  Stmt.Internal.writes_target_mem c s

/-- A kernel without writable buffers issues no store. -/
theorem Stmt.Lemmas.writes_eq_nil {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    {S : Sig} (h : S.outs = []) (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) : ∀ ρ : Env R Γ, s.writes c ρ = [] := by
  induction s with
  | skip => intro ρ; rfl
  | assign v e => intro ρ; rfl
  | setComp v k e => intro ρ; rfl
  | store b i e => exact nomatch (h ▸ b : Var [] _)
  | seq a b iha ihb => intro ρ; simp only [Stmt.writes, iha, ihb, List.append_nil]
  | letMut e rest ih => intro ρ; exact ih _
  | ite k t e iht ihe => intro ρ; simp only [Stmt.writes, iht, ihe, Bool.cond_self]
  | forRange lo hi body ih =>
    intro ρ
    simp only [Stmt.writes, ih, List.append_nil]
    refine (Lemmas.forLoop_map Prod.snd _ _
      (fun i (st : Env R _ × List (Write R S.outs)) => ((Stmt.eval c body (i, st.1)).2, st.2))
      (fun _ l => l) (fun _ _ => rfl) (ρ, [])).trans ?_
    rw [Lemmas.forLoop_const]
    exact Function.iterate_fixed rfl _

/-- The environment a loop leaves does not depend on the stores it issues: the first component of the loop of
`Stmt.writes` is the loop of `Stmt.eval`. -/
theorem Stmt.Lemmas.writes_loop_fst {α β : Type} (lo : Int) (n : Nat) (f : Int → α → α) (w : Int → α → List β)
    (a : α) (l : List β) :
    (forLoop lo n (fun i (st : α × List β) => (f i st.1, st.2 ++ w i st.1)) (a, l)).1 = forLoop lo n f a :=
  Lemmas.forLoop_map Prod.fst _ _ _ f (fun _ _ => rfl) (a, l)

/-- `a + f 0 + f 1 + … + f (n - 1)`, left-associated: what a loop `acc := acc + f k` leaves in `acc`, in every
model (`Lemmas.forLoop_acc`). Over a commutative monoid it is `a + ∑ k < n, f k` (`Lemmas.accSum_eq_sum`, `Relation/Rel.lean`). -/
def accSum [Add α] (a : α) (f : Nat → α) : Nat → α
  | 0 => a
  | n + 1 => accSum a f n + f n

@[simp] theorem Lemmas.accSum_zero [Add α] (a : α) (f : Nat → α) : accSum a f 0 = a := rfl

theorem Lemmas.accSum_succ [Add α] (a : α) (f : Nat → α) (n : Nat) : accSum a f (n + 1) = accSum a f n + f n := rfl

/-- Only the terms below the count matter. -/
theorem Lemmas.accSum_congr [Add α] (a : α) {f g : Nat → α} :
    ∀ (n : Nat), (∀ k, k < n → f k = g k) → accSum a f n = accSum a g n
  | 0, _ => rfl
  | n + 1, h => by
    rw [Lemmas.accSum_succ, Lemmas.accSum_succ, Lemmas.accSum_congr a n fun k hk => h k (Nat.lt_succ_of_lt hk), h n (Nat.lt_succ_self n)]

/-- **A loop that accumulates**: `for i in [lo : lo + n] do acc := acc + f i` leaves `acc + f lo + f (lo + 1) + …`
in `acc`, the additions in the order of the loop. -/
theorem Lemmas.forLoop_acc [Add α] (lo : Int) (n : Nat) (f : Int → α) (a : α) :
    forLoop lo n (fun i acc => acc + f i) a = accSum a (fun k => f (lo + (k : Nat))) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lemmas.forLoop_succ, ih, Lemmas.accSum_succ]

/-- `Lemmas.forLoop_acc` on an environment: the accumulator is the first local, the others are not assigned. This is
the state of `let mut acc := …; for i in [lo : hi] do acc := acc + f i` after `simp` has unfolded the body. -/
theorem Lemmas.forLoop_acc_fst [Add α] (lo : Int) (n : Nat) (f : Int → α) (ρ : α × β) :
    forLoop lo n (fun i ρ => (ρ.1 + f i, ρ.2)) ρ = (accSum ρ.1 (fun k => f (lo + (k : Nat))) n, ρ.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lemmas.forLoop_succ, ih, Lemmas.accSum_succ]

/-- A loop that updates the first local and leaves the others: the loop on the first local alone. This is the
state of `let mut acc := …; for i in [lo : hi] do acc := F i acc` after `simp` has unfolded the body. -/
theorem Lemmas.forLoop_fold_fst (lo : Int) (n : Nat) (F : Int → α → α) (ρ : α × β) :
    forLoop lo n (fun i ρ => (F i ρ.1, ρ.2)) ρ = (forLoop lo n F ρ.1, ρ.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lemmas.forLoop_succ, ih, Lemmas.forLoop_succ]

/-- A loop that updates the first local by a function of the others, which it leaves: the loop on the first local
alone. -/
theorem Lemmas.forLoop_fold_fst_dep (lo : Int) (n : Nat) (F : β → Int → α → α) (ρ : α × β) :
    forLoop lo n (fun i ρ => (F ρ.2 i ρ.1, ρ.2)) ρ = (forLoop lo n (F ρ.2) ρ.1, ρ.2) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lemmas.forLoop_succ, ih, Lemmas.forLoop_succ]

/-- A loop whose body stores nothing: the stores collected along it are none. -/
theorem Lemmas.forLoop_writes_nil {γ : Type} (lo : Int) (n : Nat) (G : Int → α → α) (a : α) :
    forLoop lo n (fun i (st : α × List γ) => (G i st.1, st.2 ++ [])) (a, []) = (forLoop lo n G a, []) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Lemmas.forLoop_succ, ih, Lemmas.forLoop_succ]; rfl

/-- A load at an index in bounds is the element. -/
theorem BufView.Lemmas.read_natCast {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] [Zero R] {τ : Ty} (b : BufView R τ) (i : Nat) (hi : i < b.size) :
    b.read (i : Int) = b.get i := by
  simp [BufView.read, hi]

/-- A staged loop runs its statements in order. -/
theorem Stmt.Lemmas.eval_seqOf {R : Type} [NumLean.ROps R] {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type}
    [NumLean.SmallTensorOps R Rt] {S : Sig} {Γ : List Ty} (c : Ctx R S) :
    ∀ (l : List (Stmt S Γ)) (ρ : Env R Γ), (Stmt.seqOf l).eval c ρ = l.foldl (fun ρ s => s.eval c ρ) ρ
  | [], _ => rfl
  | [_], _ => rfl
  | s :: t :: l, ρ => by
    show (Stmt.seqOf (t :: l)).eval c (s.eval c ρ) = _
    rw [Stmt.Lemmas.eval_seqOf c (t :: l)]
    rfl

/-- A staged loop `for% i in [0:n] do s i` is the fold of its `n` statements. -/
theorem Stmt.Lemmas.eval_seqOf_ofFn {R : Type} [NumLean.ROps R]
    {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] {S : Sig}
    {Γ : List Ty} (c : Ctx R S) {n : Nat} (f : Fin n → Stmt S Γ) (ρ : Env R Γ) :
    (Stmt.seqOf (List.ofFn f)).eval c ρ = Fin.foldl n (fun ρ i => (f i).eval c ρ) ρ := by
  rw [Stmt.Lemmas.eval_seqOf, Fin.foldl_eq_finRange_foldl, List.ofFn_eq_map, List.foldl_map]

/-- A table `f i k` listed row by row has no repetition when `f` is injective on the rows and columns listed. -/
theorem Lemmas.nodup_flatMap_map {ι κ β : Type} (l : List ι) (m : List κ) (f : ι → κ → β) (hl : l.Nodup)
    (hm : m.Nodup)
    (hf : ∀ i ∈ l, ∀ i' ∈ l, ∀ k ∈ m, ∀ k' ∈ m, f i k = f i' k' → i = i' ∧ k = k') :
    (l.flatMap fun i => m.map (f i)).Nodup := by
  rw [List.nodup_flatMap]
  refine ⟨fun i hi => ?_, ?_⟩
  · exact List.Nodup.map_on (fun k hk k' hk' e => (hf i hi i hi k hk k' hk' e).2) hm
  · refine List.Nodup.pairwise_of_forall_ne hl fun i hi i' hi' hne => ?_
    intro x hx hx'
    obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hx
    obtain ⟨k', hk', e⟩ := List.mem_map.mp hx'
    exact hne (hf i hi i' hi' k hk k' hk' e.symm).1

/-- **The invariant of a staged loop, by the number of statements done**: a fold over `Fin n` keeps `P`, from the
count `i` to `i + 1`. -/
theorem Lemmas.Fin.foldl_inv {α : Type} (P : Nat → α → Prop) : ∀ (n : Nat) (f : α → Fin n → α) (a : α), P 0 a →
    (∀ (i : Fin n) (x : α), P i.val x → P (i.val + 1) (f x i)) → P n (Fin.foldl n f a)
  | 0, _, _, h0, _ => by simpa using h0
  | n + 1, f, a, h0, hs => by
    rw [Fin.foldl_succ_last]
    exact hs (Fin.last n) _ (Lemmas.Fin.foldl_inv P n (fun x i => f x i.castSucc) a h0
      (fun i x hx => hs i.castSucc x hx))

/-- A fold on pairs that only updates the first component, by a function of it and of the fixed second one, is
the fold on the first component: the shape of a loop that updates one local. -/
theorem Lemmas.Fin.foldl_fst_fixed {α β : Type} {n : Nat} (g : α → Fin n → α) (F : α × β → Fin n → α × β) (b : β)
    (h : ∀ a i, F (a, b) i = (g a i, b)) (a0 : α) :
    Fin.foldl n F (a0, b) = (Fin.foldl n g a0, b) := by
  rw [Fin.foldl_eq_finRange_foldl, Fin.foldl_eq_finRange_foldl]
  generalize List.finRange n = l
  induction l generalizing a0 with
  | nil => rfl
  | cons i l ih => rw [List.foldl_cons, List.foldl_cons, h, ih]

/-- A statement that assigns `e` to `d` sets `d` to the value of `e`: the shape of the correctness proof of a
kernel function whose implementation is one `return e`. -/
theorem Stmt.Lemmas.eval_assign_eq {R : Type} [NumLean.ROps R]
    {Rt : {r : NumLean.Tensor.Rank} → NumLean.Tensor.Shape r → Type} [NumLean.SmallTensorOps R Rt] {S : Sig}
    {Γ : List Ty} {τ : Ty} {c : Ctx R S} {ρ : Env R Γ} {d : Var Γ τ} {e : Expr S Γ τ} {v : τ.denote R}
    (h : e.eval c ρ = v) : (Stmt.assign d e).eval c ρ = ρ.set d v := by
  rw [← h]
  rfl

section GroupFor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}

/-- **A statement that assigns nothing leaves the locals as they are** (`Stmt.noAssign`). -/
theorem Stmt.Lemmas.eval_of_noAssign (c : Ctx R S) : {Γ : List Ty} → (s : Stmt S Γ) → s.noAssign = true →
    ∀ ρ : Env R Γ, s.eval c ρ = ρ
  | _, .skip, _, _ => rfl
  | _, .store _ _ _, _, _ => rfl
  | _, .assign _ _, h, _ => by simp [Stmt.noAssign] at h
  | _, .setComp _ _ _, h, _ => by simp [Stmt.noAssign] at h
  | _, .seq a b, h, ρ => by
    simp only [Stmt.noAssign, Bool.and_eq_true] at h
    show b.eval c (a.eval c ρ) = ρ
    rw [Stmt.Lemmas.eval_of_noAssign c a h.1, Stmt.Lemmas.eval_of_noAssign c b h.2]
  | _, .letMut e rest, h, ρ => by
    show (rest.eval c (e.eval c ρ, ρ)).2 = ρ
    rw [Stmt.Lemmas.eval_of_noAssign c rest h]
  | _, .ite k t e, h, ρ => by
    simp only [Stmt.noAssign, Bool.and_eq_true] at h
    show (bif k.eval c ρ then t.eval c ρ else e.eval c ρ) = ρ
    rw [Stmt.Lemmas.eval_of_noAssign c t h.1, Stmt.Lemmas.eval_of_noAssign c e h.2]
    cases k.eval c ρ <;> rfl
  | _, .forRange lo hi body, h, ρ => by
    show forLoop _ _ (fun i ρ => (body.eval c (i, ρ)).2) ρ = ρ
    exact Lemmas.forLoop_ind (fun ρ' => ρ' = ρ) _ _ _ _ rfl
      (fun i ρ' e => by rw [Stmt.Lemmas.eval_of_noAssign c body h, e])

/-- A staged loop of statements that assign nothing assigns nothing. -/
theorem Stmt.Lemmas.noAssign_seqOf : ∀ (l : List (Stmt S Γ)), (∀ s ∈ l, s.noAssign = true) →
    (Stmt.seqOf l).noAssign = true
  | [], _ => rfl
  | [s], h => h s (List.mem_singleton.mpr rfl)
  | s :: t :: l, h => by
    show (s.noAssign && (Stmt.seqOf (t :: l)).noAssign) = true
    rw [h s (List.mem_cons_self ..),
      Stmt.Lemmas.noAssign_seqOf (t :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

/-- `for% i in [0:n] do f i` assigns nothing when no `f i` does. -/
theorem Stmt.Lemmas.noAssign_seqOf_ofFn {n : Nat} (f : Fin n → Stmt S Γ) (h : ∀ i, (f i).noAssign = true) :
    (Stmt.seqOf (List.ofFn f)).noAssign = true :=
  Stmt.Lemmas.noAssign_seqOf _ (fun s hs => by obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs; exact h i)

/-- A loop shared by the group assigns nothing when its body assigns nothing. -/
theorem Stmt.Lemmas.noAssign_groupFor (lid : Expr S Γ .int) (L n : Nat) (body : Stmt S (.int :: Γ))
    (h : body.noAssign = true) : (Stmt.groupFor lid L n body).noAssign = true :=
  Stmt.Lemmas.noAssign_seqOf_ofFn _ (fun _ => by simp [Stmt.noAssign, h])

/-- The buffers a staged loop stores to are those its statements store to. -/
theorem Stmt.Lemmas.mem_storesTo_seqOf {x : Nat} : ∀ (l : List (Stmt S Γ)),
    x ∈ (Stmt.seqOf l).storesTo → ∃ s ∈ l, x ∈ s.storesTo
  | [], h => by simp [Stmt.seqOf, Stmt.storesTo] at h
  | [s], h => ⟨s, List.mem_singleton.mpr rfl, h⟩
  | s :: t :: l, h => by
    rcases List.mem_append.mp (show x ∈ s.storesTo ++ (Stmt.seqOf (t :: l)).storesTo from h) with h | h
    · exact ⟨s, List.mem_cons_self .., h⟩
    · obtain ⟨u, hu, hx⟩ := Stmt.Lemmas.mem_storesTo_seqOf (t :: l) h
      exact ⟨u, List.mem_cons_of_mem _ hu, hx⟩

/-- A staged loop stores only to buffers with the property `p` when its statements do. -/
theorem Stmt.Lemmas.storesTo_seqOf_ofFn_all {n : Nat} (f : Fin n → Stmt S Γ) (p : Nat → Bool)
    (h : ∀ i, (f i).storesTo.all p = true) : (Stmt.seqOf (List.ofFn f)).storesTo.all p = true := by
  rw [List.all_eq_true]
  intro x hx
  obtain ⟨s, hs, hxs⟩ := Stmt.Lemmas.mem_storesTo_seqOf _ hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
  exact List.all_eq_true.mp (h i) x hxs

/-- A loop shared by the group stores only to buffers with the property `p` when its body does. -/
theorem Stmt.Lemmas.storesTo_groupFor_all (lid : Expr S Γ .int) (L n : Nat) (body : Stmt S (.int :: Γ))
    (p : Nat → Bool) (h : body.storesTo.all p = true) : (Stmt.groupFor lid L n body).storesTo.all p = true :=
  Stmt.Lemmas.storesTo_seqOf_ofFn_all _ p (fun _ => by simpa [Stmt.storesTo] using h)

/-- The stores of the work items of a group for `a; b` when `a` assigns nothing: those for `a` and those for `b`. -/
theorem Stmt.Lemmas.mem_flatMap_writes_seq {ι : Type} (l : List ι) (c : ι → Ctx R S) (ρ : ι → Env R Γ)
    (a b : Stmt S Γ) (ha : a.noAssign = true) (w : Write R S.outs) :
    (w ∈ l.flatMap fun i => (Stmt.seq a b).writes (c i) (ρ i)) ↔
      (w ∈ l.flatMap fun i => a.writes (c i) (ρ i)) ∨ (w ∈ l.flatMap fun i => b.writes (c i) (ρ i)) := by
  simp only [List.mem_flatMap, Stmt.writes, List.mem_append, Stmt.Lemmas.eval_of_noAssign _ a ha]
  constructor
  · rintro ⟨i, hi, h | h⟩
    · exact Or.inl ⟨i, hi, h⟩
    · exact Or.inr ⟨i, hi, h⟩
  · rintro (⟨i, hi, h⟩ | ⟨i, hi, h⟩)
    · exact ⟨i, hi, Or.inl h⟩
    · exact ⟨i, hi, Or.inr h⟩

/-- The stores of a staged loop whose statements leave the locals as they are: those of its statements, in
order; and the loop leaves the locals as they are. -/
theorem Stmt.Lemmas.writes_seqOf_fixed (c : Ctx R S) (ρ : Env R Γ) :
    ∀ (l : List (Stmt S Γ)), (∀ s ∈ l, s.eval c ρ = ρ) →
      (Stmt.seqOf l).eval c ρ = ρ ∧ (Stmt.seqOf l).writes c ρ = l.flatMap (fun s => s.writes c ρ) :=
  Stmt.Internal.writes_seqOf_fixed c ρ

/-- The stores of `for% i in [0:n] do f i` when no `f i` assigns: those of the `f i`. -/
theorem Stmt.Lemmas.mem_writes_seqOf_ofFn (c : Ctx R S) (ρ : Env R Γ) {n : Nat} (f : Fin n → Stmt S Γ)
    (h : ∀ i, (f i).noAssign = true) (w : Write R S.outs) :
    w ∈ (Stmt.seqOf (List.ofFn f)).writes c ρ ↔ ∃ i, w ∈ (f i).writes c ρ := by
  have key := Stmt.Lemmas.writes_seqOf_fixed c ρ (List.ofFn f) (fun s hs => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact Stmt.Lemmas.eval_of_noAssign c _ (h i) ρ)
  rw [key.2, List.mem_flatMap]
  constructor
  · rintro ⟨s, hs, hw⟩
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact ⟨i, hw⟩
  · rintro ⟨i, hw⟩
    exact ⟨f i, List.mem_ofFn.mpr ⟨i, rfl⟩, hw⟩

/-- **The stores of a loop shared by a group, for one work item**: with `l` the local index of the work item and
a body that leaves the locals as they are, the work item issues the stores of the iterations `p = l + q L` below
`n`, and its locals do not change. -/
theorem Stmt.Lemmas.writes_groupFor (c : Ctx R S) (ρ : Env R Γ) (lid : Expr S Γ .int) (L n : Nat)
    (body : Stmt S (.int :: Γ)) (l : Nat) (hl : lid.eval c ρ = (l : Int))
    (hb : ∀ p : Int, (body.eval c (p, ρ)).2 = ρ) :
    (Stmt.groupFor lid L n body).eval c ρ = ρ ∧
    (Stmt.groupFor lid L n body).writes c ρ
      = (List.finRange ((n + L - 1) / L)).flatMap fun q =>
          if l + q.val * L < n then body.writes c (((l + q.val * L : Nat) : Int), ρ) else [] :=
  Stmt.Internal.writes_groupFor c ρ lid L n body l hl hb

/-- **Every iteration of a loop shared by a group is run by exactly one work item**: a store is issued by some
work item of the group of `L` exactly when it is a store of the body for some `p < n`, run by the work item
`p % L`. (`c` and `ρ` are the context and the locals of each work item.) -/
theorem Stmt.Lemmas.mem_writes_groupFor (L n : Nat) (c : Fin L → Ctx R S) (ρ : (l : Fin L) → Env R Γ)
    (lid : Expr S Γ .int) (body : Stmt S (.int :: Γ)) (hl : ∀ l, lid.eval (c l) (ρ l) = (l.val : Int))
    (hb : ∀ l (p : Int), (body.eval (c l) (p, ρ l)).2 = ρ l) (w : Write R S.outs) :
    (w ∈ (List.finRange L).flatMap fun l => (Stmt.groupFor lid L n body).writes (c l) (ρ l)) ↔
      ∃ (p : Nat) (_ : p < n) (hL : 0 < L),
        w ∈ body.writes (c ⟨p % L, Nat.mod_lt _ hL⟩) ((p : Int), ρ ⟨p % L, Nat.mod_lt _ hL⟩) :=
  Stmt.Internal.mem_writes_groupFor L n c ρ lid body hl hb w

/-- `mem_writes_groupFor` for a body that assigns nothing. -/
theorem Stmt.Lemmas.mem_writes_groupFor' (L n : Nat) (c : Fin L → Ctx R S) (ρ : (l : Fin L) → Env R Γ)
    (lid : Expr S Γ .int) (body : Stmt S (.int :: Γ)) (hl : ∀ l, lid.eval (c l) (ρ l) = (l.val : Int))
    (hb : body.noAssign = true) (w : Write R S.outs) :
    (w ∈ (List.finRange L).flatMap fun l => (Stmt.groupFor lid L n body).writes (c l) (ρ l)) ↔
      ∃ (p : Nat) (_ : p < n) (hL : 0 < L),
        w ∈ body.writes (c ⟨p % L, Nat.mod_lt _ hL⟩) ((p : Int), ρ ⟨p % L, Nat.mod_lt _ hL⟩) :=
  Stmt.Lemmas.mem_writes_groupFor L n c ρ lid body hl
    (fun l p => by rw [Stmt.Lemmas.eval_of_noAssign (c l) body hb]) w

/-- A store issued in the group by a shared loop is a store of its body for some `p < n` (the form for a proof:
the hypothesis first, so that the side conditions are stated about a known body). -/
theorem Stmt.Lemmas.of_mem_writes_groupFor {L n : Nat} {c : Fin L → Ctx R S} {ρ : (l : Fin L) → Env R Γ}
    {lid : Expr S Γ .int} {body : Stmt S (.int :: Γ)} {w : Write R S.outs}
    (hw : w ∈ (List.finRange L).flatMap fun l => (Stmt.groupFor lid L n body).writes (c l) (ρ l))
    (hl : ∀ l, lid.eval (c l) (ρ l) = (l.val : Int)) (hb : body.noAssign = true) :
    ∃ (p : Nat) (_ : p < n) (hL : 0 < L),
      w ∈ body.writes (c ⟨p % L, Nat.mod_lt _ hL⟩) ((p : Int), ρ ⟨p % L, Nat.mod_lt _ hL⟩) :=
  (Stmt.Lemmas.mem_writes_groupFor' L n c ρ lid body hl hb w).mp hw

/-- A store of `for% i in [0:n] do f i` is a store of some `f i`. -/
theorem Stmt.Lemmas.of_mem_writes_seqOf_ofFn {c : Ctx R S} {ρ : Env R Γ} {n : Nat} {f : Fin n → Stmt S Γ}
    {w : Write R S.outs} (hw : w ∈ (Stmt.seqOf (List.ofFn f)).writes c ρ) (h : ∀ i, (f i).noAssign = true) :
    ∃ i, w ∈ (f i).writes c ρ :=
  (Stmt.Lemmas.mem_writes_seqOf_ofFn c ρ f h w).mp hw

/-- A store issued in the group for `a; b` is one for `a` or one for `b`, when `a` assigns nothing. -/
theorem Stmt.Lemmas.of_mem_flatMap_writes_seq {ι : Type} {l : List ι} {c : ι → Ctx R S} {ρ : ι → Env R Γ}
    {a b : Stmt S Γ} {w : Write R S.outs} (hw : w ∈ l.flatMap fun i => (Stmt.seq a b).writes (c i) (ρ i))
    (ha : a.noAssign = true) :
    (w ∈ l.flatMap fun i => a.writes (c i) (ρ i)) ∨ (w ∈ l.flatMap fun i => b.writes (c i) (ρ i)) :=
  (Stmt.Lemmas.mem_flatMap_writes_seq l c ρ a b ha w).mp hw

/-- The stores of `for% i in [0:n] do f i` when no `f i` assigns: those of `f 0`, …, `f (n - 1)`, in order. -/
theorem Stmt.Lemmas.writes_seqOf_ofFn (c : Ctx R S) (ρ : Env R Γ) {n : Nat} (f : Fin n → Stmt S Γ)
    (h : ∀ i, (f i).noAssign = true) :
    (Stmt.seqOf (List.ofFn f)).writes c ρ = (List.finRange n).flatMap fun i => (f i).writes c ρ := by
  have key := Stmt.Lemmas.writes_seqOf_fixed c ρ (List.ofFn f) (fun s hs => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hs
    exact Stmt.Lemmas.eval_of_noAssign c _ (h i) ρ)
  rw [key.2, List.ofFn_eq_map, List.flatMap_map]

/-- The stores of a staged loop of stores to one buffer, `for% k in [0:n] do b[i k] := e k`. -/
theorem Stmt.Lemmas.writes_seqOf_ofFn_store (c : Ctx R S) (ρ : Env R Γ) {n : Nat} {τ : Ty} (b : Var S.outs τ)
    (i : Fin n → Expr S Γ .int) (e : Fin n → Expr S Γ τ) :
    (Stmt.seqOf (List.ofFn fun k => Stmt.store b (i k) (e k))).writes c ρ
      = (List.finRange n).map fun k =>
          ({ target := b, idx := (i k).eval c ρ, val := (e k).eval c ρ } : Write R S.outs) := by
  rw [Stmt.Lemmas.writes_seqOf_ofFn c ρ _ (fun _ => rfl)]
  simp [Stmt.writes, List.map_eq_flatMap]

/-- A store of the body of a shared loop for `p < n` is issued in the group. -/
theorem Stmt.Lemmas.mem_writes_groupFor_intro {L n : Nat} {c : Fin L → Ctx R S} {ρ : (l : Fin L) → Env R Γ}
    {lid : Expr S Γ .int} {body : Stmt S (.int :: Γ)} {w : Write R S.outs} (p : Nat) (hp : p < n) (hL : 0 < L)
    (hl : ∀ l, lid.eval (c l) (ρ l) = (l.val : Int)) (hb : body.noAssign = true)
    (hw : w ∈ body.writes (c ⟨p % L, Nat.mod_lt _ hL⟩) ((p : Int), ρ ⟨p % L, Nat.mod_lt _ hL⟩)) :
    w ∈ (List.finRange L).flatMap fun l => (Stmt.groupFor lid L n body).writes (c l) (ρ l) :=
  (Stmt.Lemmas.mem_writes_groupFor' L n c ρ lid body hl hb w).mpr ⟨p, hp, hL, hw⟩

/-- A store of `f i` is a store of `for% i in [0:n] do f i`. -/
theorem Stmt.Lemmas.mem_writes_seqOf_ofFn_intro {c : Ctx R S} {ρ : Env R Γ} {n : Nat} {f : Fin n → Stmt S Γ}
    {w : Write R S.outs} (i : Fin n) (h : ∀ i, (f i).noAssign = true) (hw : w ∈ (f i).writes c ρ) :
    w ∈ (Stmt.seqOf (List.ofFn f)).writes c ρ :=
  (Stmt.Lemmas.mem_writes_seqOf_ofFn c ρ f h w).mpr ⟨i, hw⟩

/-- A store issued in the group for `a` is issued for `a; b`. -/
theorem Stmt.Lemmas.mem_flatMap_writes_seq_left {ι : Type} {l : List ι} {c : ι → Ctx R S} {ρ : ι → Env R Γ}
    {a b : Stmt S Γ} {w : Write R S.outs} (ha : a.noAssign = true)
    (hw : w ∈ l.flatMap fun i => a.writes (c i) (ρ i)) :
    w ∈ l.flatMap fun i => (Stmt.seq a b).writes (c i) (ρ i) :=
  (Stmt.Lemmas.mem_flatMap_writes_seq l c ρ a b ha w).mpr (Or.inl hw)

/-- A store issued in the group for `b` is issued for `a; b`, when `a` assigns nothing. -/
theorem Stmt.Lemmas.mem_flatMap_writes_seq_right {ι : Type} {l : List ι} {c : ι → Ctx R S} {ρ : ι → Env R Γ}
    {a b : Stmt S Γ} {w : Write R S.outs} (ha : a.noAssign = true)
    (hw : w ∈ l.flatMap fun i => b.writes (c i) (ρ i)) :
    w ∈ l.flatMap fun i => (Stmt.seq a b).writes (c i) (ρ i) :=
  (Stmt.Lemmas.mem_flatMap_writes_seq l c ρ a b ha w).mpr (Or.inr hw)

/-- The stores of the work items of a group for `a; b`, when `a` assigns nothing: those for `a` and those for
`b`, up to the order. -/
theorem Stmt.Lemmas.perm_flatMap_writes_seq {ι : Type} (l : List ι) (c : ι → Ctx R S) (ρ : ι → Env R Γ)
    (a b : Stmt S Γ) (ha : a.noAssign = true) :
    List.Perm (l.flatMap fun i => (Stmt.seq a b).writes (c i) (ρ i))
      ((l.flatMap fun i => a.writes (c i) (ρ i)) ++ (l.flatMap fun i => b.writes (c i) (ρ i))) := by
  have e : (l.flatMap fun i => (Stmt.seq a b).writes (c i) (ρ i))
      = l.flatMap fun i => a.writes (c i) (ρ i) ++ b.writes (c i) (ρ i) := by
    refine List.flatMap_congr fun i _ => ?_
    simp only [Stmt.writes, Stmt.Lemmas.eval_of_noAssign _ a ha]
  rw [e]
  exact (List.flatMap_append_perm l _ _).symm

/-- The positions that the work items of a group of `L` run in a shared loop over `n`: each `p < n` once. -/
theorem Lemmas.perm_groupFor_positions (L n : Nat) (hL : 0 < L) :
    List.Perm ((List.finRange L).flatMap fun l => (List.finRange ((n + L - 1) / L)).flatMap fun q =>
        if l.val + q.val * L < n then [l.val + q.val * L] else [])
      (List.range n) :=
  Internal.perm_groupFor_positions L n hL

/-- **The stores of a loop shared by a group are those of its body for `p = 0, …, n - 1`, each once**: as lists
up to the order (the work items take the `p` in the order of the local index). -/
theorem Stmt.Lemmas.perm_writes_groupFor (L n : Nat) (hL : 0 < L) (c : Fin L → Ctx R S)
    (ρ : (l : Fin L) → Env R Γ) (lid : Expr S Γ .int) (body : Stmt S (.int :: Γ))
    (hl : ∀ l, lid.eval (c l) (ρ l) = (l.val : Int)) (hb : body.noAssign = true) :
    List.Perm ((List.finRange L).flatMap fun l => (Stmt.groupFor lid L n body).writes (c l) (ρ l))
      ((List.range n).flatMap fun p =>
        body.writes (c ⟨p % L, Nat.mod_lt _ hL⟩) ((p : Int), ρ ⟨p % L, Nat.mod_lt _ hL⟩)) := by
  have e : ((List.finRange L).flatMap fun l => (Stmt.groupFor lid L n body).writes (c l) (ρ l))
      = ((List.finRange L).flatMap fun l => (List.finRange ((n + L - 1) / L)).flatMap fun q =>
          if l.val + q.val * L < n then [l.val + q.val * L] else []).flatMap fun p =>
            body.writes (c ⟨p % L, Nat.mod_lt _ hL⟩) ((p : Int), ρ ⟨p % L, Nat.mod_lt _ hL⟩) := by
    rw [List.flatMap_assoc]
    refine List.flatMap_congr fun l _ => ?_
    rw [(Stmt.Lemmas.writes_groupFor (c l) (ρ l) lid L n body l.val (hl l)
      (fun p => by rw [Stmt.Lemmas.eval_of_noAssign (c l) body hb])).2, List.flatMap_assoc]
    refine List.flatMap_congr fun q _ => ?_
    split
    · have el : (⟨(l.val + q.val * L) % L, Nat.mod_lt _ hL⟩ : Fin L) = l :=
        Fin.ext (by simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.isLt])
      simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, el]
    · rfl
  rw [e]
  exact (Lemmas.perm_groupFor_positions L n hL).flatMap_right _

end GroupFor

/-- `stmt_noassign` proves `s.noAssign = true` for a statement built from declarations, stores, conditionals,
staged loops and loops shared by the group. -/
syntax "stmt_noassign" : tactic

macro_rules
  | `(tactic| stmt_noassign) => `(tactic|
      first
      | rfl
      | (refine Stmt.Lemmas.noAssign_groupFor _ _ _ _ ?_; stmt_noassign)
      | (refine Stmt.Lemmas.noAssign_seqOf_ofFn _ (fun _ => ?_); stmt_noassign)
      | (simp only [Stmt.noAssign, Bool.and_eq_true]
         first
         | done
         | (refine ⟨?_, ?_⟩ <;> stmt_noassign)
         | stmt_noassign))

/-- `stmt_stores` proves `s.storesTo.all p = true` (every buffer the statement stores to has the property `p`)
for a statement built from declarations, stores, conditionals, staged loops and loops shared by the group. -/
syntax "stmt_stores" : tactic

macro_rules
  | `(tactic| stmt_stores) => `(tactic|
      first
      | (simp [Stmt.storesTo, Var.idx]; done)
      | (refine Stmt.Lemmas.storesTo_groupFor_all _ _ _ _ _ ?_; stmt_stores)
      | (refine Stmt.Lemmas.storesTo_seqOf_ofFn_all _ _ (fun _ => ?_); stmt_stores)
      | (simp only [Stmt.storesTo, List.all_append, Bool.and_eq_true]
         first
         | done
         | (refine ⟨?_, ?_⟩ <;> stmt_stores)
         | stmt_stores))

section Vec

open NumLean.Tensor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {r : Rank} {s : Shape r}

/-- A component in bounds. -/
theorem Lemmas.vcomp_natCast (v : SmallTensor R s) (j : Nat) (hj : j < s.numel) :
    vcomp v (j : Int) = v.getFlat ⟨j, hj⟩ := by
  simp [vcomp, hj]

@[simp] theorem Lemmas.vcomp_ofFlat (f : Fin s.numel → R) (j : Fin s.numel) :
    vcomp (SmallTensor.ofFlat f : SmallTensor R s) (j.val : Int) = f j := by
  simp [vcomp]

omit [ROps R] in
/-- Setting a component in bounds, read back. -/
theorem Lemmas.vset_getFlat (v : SmallTensor R s) (k : Nat) (x : R) (j : Fin s.numel) (hk : k < s.numel) :
    (vset v (k : Int) x).getFlat j = if j.val = k then x else v.getFlat j := by
  simp [vset, hk]

omit [ROps R] in
@[simp] theorem Lemmas.getFlat_vmap (f : R → R) (a : SmallTensor R s) (k : Fin s.numel) :
    (vmap f a).getFlat k = f (a.getFlat k) := by
  simp [vmap]

omit [ROps R] in
@[simp] theorem Lemmas.getFlat_vzip (f : R → R → R) (a b : SmallTensor R s) (k : Fin s.numel) :
    (vzip f a b).getFlat k = f (a.getFlat k) (b.getFlat k) := by
  simp [vzip]

theorem Lemmas.sumUnr_eq_unrolledSum : ∀ (k : Nat) (_ : k + 1 ≤ 16) (f : Fin (k + 1) → R),
    sumUnr k f = SmallTensor.unrolledSum f
  | 0, _, _ => rfl
  | k + 1, hk, f => by
    rw [SmallTensor.Lemmas.unrolledSum_castSucc (by omega) (by omega), sumUnr, Lemmas.sumUnr_eq_unrolledSum k (by omega)]

/-- The interpreter's sum is NumLean's unrolled sum, in every model. -/
theorem Lemmas.sumFn_eq_unrolledSum : ∀ (k : Nat) (f : Fin k → R), sumFn k f = SmallTensor.unrolledSum f
  | 0, _ => rfl
  | k + 1, f => by
    unfold sumFn
    by_cases h : k + 1 ≤ 16
    · simp only [h, ↓reduceIte]; exact Lemmas.sumUnr_eq_unrolledSum k h f
    · simp only [h, ↓reduceIte]
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 16 := ⟨k - 16, by omega⟩
      rfl

omit [ROps R] in
/-- Two small arrays with the same components are equal. -/
theorem Lemmas.SmallTensor.ext_flat {a b : SmallTensor R s} (h : ∀ k, a.getFlat k = b.getFlat k) : a = b := by
  rw [← SmallTensor.Lemmas.ofFlat_getFlat a, ← SmallTensor.Lemmas.ofFlat_getFlat b]
  congr 1
  funext k
  exact h k

end Vec

/-! ### Variables of two lists, environments and buffers -/

section Vars

variable {R : Type} {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]

/-- **The same index is the same variable.** -/
theorem Var.Lemmas.eq_of_idx : ∀ {Γ : List Ty} {τ σ : Ty} (v : Var Γ τ) (w : Var Γ σ), v.idx = w.idx →
    ∃ h : τ = σ, h ▸ v = w
  | _, _, _, .here, .here, _ => ⟨rfl, rfl⟩
  | _, _, _, .here, .there _, h => by simp [Var.idx] at h
  | _, _, _, .there _, .here, h => by simp [Var.idx] at h
  | _, _, _, .there v, .there w, h => by
    obtain ⟨rfl, rfl⟩ := Var.Lemmas.eq_of_idx v w (Nat.succ.inj h)
    exact ⟨rfl, rfl⟩

theorem Env.Lemmas.get_set_self : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote R) (ρ : Env R Γ),
    (ρ.set v x).get v = x
  | _, _, .here, _, _ => rfl
  | _, _, .there v, x, ρ => Env.Lemmas.get_set_self v x ρ.2

theorem Env.Lemmas.get_set_ne : ∀ {Γ : List Ty} {τ σ : Ty} (v : Var Γ τ) (w : Var Γ σ) (x : τ.denote R)
    (ρ : Env R Γ), v.idx ≠ w.idx → (ρ.set v x).get w = ρ.get w
  | _, _, _, .here, .here, _, _, h => absurd rfl h
  | _, _, _, .here, .there _, _, _, _ => rfl
  | _, _, _, .there _, .here, _, _, _ => rfl
  | _, _, _, .there v, .there w, x, ρ, h => Env.Lemmas.get_set_ne v w x ρ.2 fun e => h (congrArg Nat.succ e)

theorem Var.Lemmas.split_inl_eq : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ),
    Var.split Γ (Var.inl v : Var (Γ ++ Δ) τ) = .inl v
  | _ :: _, _, _, .here => rfl
  | _ :: _, _, _, .there v => by simp only [Var.inl, Var.split, Var.Lemmas.split_inl_eq v]

theorem Var.Lemmas.split_inr_eq : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ),
    Var.split Γ (Var.inr Γ v) = .inr v
  | [], _, _, _ => rfl
  | _ :: Γ, _, _, v => by simp only [Var.inr, Var.split, Var.Lemmas.split_inr_eq Γ v]

/-- A variable of two lists is of the first or of the second. -/
theorem Var.Lemmas.split_spec : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var (Γ ++ Δ) τ),
    (∃ u : Var Γ τ, v = Var.inl u) ∨ (∃ u : Var Δ τ, v = Var.inr Γ u)
  | [], _, _, v => .inr ⟨v, rfl⟩
  | _ :: _, _, _, .here => .inl ⟨.here, rfl⟩
  | _ :: Γ, _, _, .there v => by
    rcases Var.Lemmas.split_spec Γ v with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · exact .inl ⟨.there u, rfl⟩
    · exact .inr ⟨u, rfl⟩

theorem Var.Lemmas.castTo?_self : ∀ {Γ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote R),
    Var.castTo? v v x = some x
  | _, _, .here, _ => rfl
  | _, _, .there v, x => Var.Lemmas.castTo?_self v x

theorem Var.Lemmas.castTo?_ne : ∀ {Γ : List Ty} {σ τ : Ty} (u : Var Γ σ) (v : Var Γ τ) (x : σ.denote R),
    u.idx ≠ v.idx → Var.castTo? u v x = none
  | _, _, _, .here, .here, _, h => absurd rfl h
  | _, _, _, .here, .there _, _, _ => rfl
  | _, _, _, .there _, .here, _, _ => rfl
  | _, _, _, .there u, .there v, x, h => Var.Lemmas.castTo?_ne u v x fun e => h (congrArg Nat.succ e)

theorem Bufs.Lemmas.get_append_inl : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ) (a : Bufs R Γ) (b : Bufs R Δ),
    Bufs.get (Var.inl v) (Bufs.append a b) = Bufs.get v a
  | _ :: _, _, _, .here, _, _ => rfl
  | _ :: _, _, _, .there v, a, b => Bufs.Lemmas.get_append_inl v a.2 b

theorem Bufs.Lemmas.get_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (a : Bufs R Γ)
    (b : Bufs R Δ), Bufs.get (Var.inr Γ v) (Bufs.append a b) = Bufs.get v b
  | [], _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, a, b => Bufs.Lemmas.get_append_inr Γ v a.2 b

/-- A variable that `Var.split` puts in the first list has its index below the length of that list. -/
theorem Var.Lemmas.split_inl : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → (v : Var (Γ ++ Δ) τ) →
    (u : Var Γ τ) → Var.split Γ v = .inl u → v.idx < Γ.length
  | [], _, _, v, u, _ => nomatch u
  | _ :: _, _, _, .here, _, _ => Nat.succ_pos _
  | _ :: Γ, _, _, .there v, u, h => by
    simp only [Var.split] at h
    cases hs : Var.split Γ v with
    | inl u' => exact Nat.succ_lt_succ (Var.Lemmas.split_inl Γ v u' hs)
    | inr u' => rw [hs] at h; cases h

/-- What `Var.split` returns, by indices: a variable of the first list keeps its index, a variable of the second
list has its index shifted by the length of the first. -/
theorem Var.Lemmas.split_idx : (Γ : List Ty) → {Δ : List Ty} → {τ : Ty} → (v : Var (Γ ++ Δ) τ) →
    match Var.split Γ v with
    | .inl u => u.idx = v.idx ∧ v.idx < Γ.length
    | .inr u => u.idx + Γ.length = v.idx
  | [], _, _, v => by simp [Var.split]
  | _ :: _, _, _, .here => by simp [Var.split, Var.idx]
  | _ :: Γ, _, _, .there v => by
    have ih := Var.Lemmas.split_idx Γ v
    simp only [Var.split]
    cases hs : Var.split Γ v with
    | inl u => rw [hs] at ih; simp only [Var.idx, List.length_cons]; omega
    | inr u => rw [hs] at ih; simp only [Var.idx, List.length_cons]; omega

/-- A variable of the first of two environments, read in both, is read in the first. -/
theorem Env.Lemmas.get_append_inl : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ) (ρ : Env R Γ) (δ : Env R Δ),
    (Env.append ρ δ).get (Var.inl v) = ρ.get v
  | _ :: _, _, _, .here, _, _ => rfl
  | _ :: _, _, _, .there v, ρ, δ => Env.Lemmas.get_append_inl v ρ.2 δ

/-- A variable of the second of two environments, read in both, is read in the second. -/
theorem Env.Lemmas.get_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (ρ : Env R Γ)
    (δ : Env R Δ), (Env.append ρ δ).get (Var.inr Γ v) = δ.get v
  | [], _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, ρ, δ => Env.Lemmas.get_append_inr Γ v ρ.2 δ

/-- Assigning a variable of the first of two environments changes the first only. -/
theorem Env.Lemmas.set_append_inl : ∀ {Γ Δ : List Ty} {τ : Ty} (v : Var Γ τ) (x : τ.denote R) (ρ : Env R Γ)
    (δ : Env R Δ), (Env.append ρ δ).set (Var.inl v) x = Env.append (ρ.set v x) δ
  | _ :: _, _, _, .here, _, _, _ => rfl
  | _ :: _, _, _, .there v, x, ρ, δ => by
    simp only [Var.inl, Env.append, Env.set, Env.Lemmas.set_append_inl v x ρ.2 δ]

/-- Assigning a variable of the second of two environments changes the second only. -/
theorem Env.Lemmas.set_append_inr : ∀ (Γ : List Ty) {Δ : List Ty} {τ : Ty} (v : Var Δ τ) (x : τ.denote R)
    (ρ : Env R Γ) (δ : Env R Δ), (Env.append ρ δ).set (Var.inr Γ v) x = Env.append ρ (δ.set v x)
  | [], _, _, _, _, _, _ => rfl
  | _ :: Γ, _, _, v, x, ρ, δ => by
    simp only [Var.inr, Env.append, Env.set, Env.Lemmas.set_append_inr Γ v x ρ.2 δ]

end Vars

section Const

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}

/-- **An integer expression of literals has its value in every context** (`Expr.constInt?`). -/
theorem Expr.Lemmas.eval_of_constInt? (c : Ctx R S) (ρ : Env R Γ) :
    ∀ (e : Expr S Γ .int) {n : Int}, e.constInt? = some n → e.eval c ρ = n
  | .litInt m, n, h => by simp only [Expr.constInt?, Option.some.injEq] at h; simp [Expr.eval, h]
  | .ineg a, n, h => by
    simp only [Expr.constInt?, Option.map_eq_some_iff] at h
    obtain ⟨x, hx, rfl⟩ := h
    simp [Expr.eval, Expr.Lemmas.eval_of_constInt? c ρ a hx]
  | .ibin op a b, n, h => by
    simp only [Expr.constInt?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨x, hx, y, hy, rfl⟩ := h
    simp [Expr.eval, Expr.Lemmas.eval_of_constInt? c ρ a hx, Expr.Lemmas.eval_of_constInt? c ρ b hy]
  | .var _, _, h | .param _, _, h | .gid, _, h | .len _, _, h | .dim _ _, _, h | .odim _, _, h
  | .gaxis _ _, _, h | .load _ _, _, h | .select _ _ _, _, h | .call _ _, _, h => by
    simp [Expr.constInt?] at h

/-- **A condition that its literals decide has that value in every context** (`Expr.constBool?`). -/
theorem Expr.Lemmas.eval_of_constBool? (c : Ctx R S) (ρ : Env R Γ) :
    ∀ (e : Expr S Γ .bool) {x : Bool}, e.constBool? = some x → e.eval c ρ = x
  | .litBool b, x, h => by simp only [Expr.constBool?, Option.some.injEq] at h; simp [Expr.eval, h]
  | .icmp op a b, x, h => by
    simp only [Expr.constBool?, Option.bind_eq_bind, Option.bind_eq_some_iff, Option.pure_def,
      Option.some.injEq] at h
    obtain ⟨u, hu, w, hw, rfl⟩ := h
    simp [Expr.eval, Expr.Lemmas.eval_of_constInt? c ρ a hu, Expr.Lemmas.eval_of_constInt? c ρ b hw]
  | .not a, x, h => by
    simp only [Expr.constBool?, Option.map_eq_some_iff] at h
    obtain ⟨y, hy, rfl⟩ := h
    simp [Expr.eval, Expr.Lemmas.eval_of_constBool? c ρ a hy]
  | .and a b, x, h => by
    have ha := fun y => Expr.Lemmas.eval_of_constBool? c ρ a (x := y)
    have hb := fun y => Expr.Lemmas.eval_of_constBool? c ρ b (x := y)
    simp only [Expr.constBool?] at h
    simp only [Expr.eval]
    split at h <;> simp_all
  | .or a b, x, h => by
    have ha := fun y => Expr.Lemmas.eval_of_constBool? c ρ a (x := y)
    have hb := fun y => Expr.Lemmas.eval_of_constBool? c ρ b (x := y)
    simp only [Expr.constBool?] at h
    simp only [Expr.eval]
    split at h <;> simp_all
  | .var _, _, h | .param _, _, h | .load _ _, _, h | .rcmp _ _ _, _, h | .select _ _ _, _, h
  | .call _ _, _, h => by simp [Expr.constBool?] at h

end Const

end NumLean.KernelLang
