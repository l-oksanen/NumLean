/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.IR.Eval

/-!
# Lemmas for reasoning about kernels: the long proofs

The proofs of the theorems of `IR/EvalLemmas.lean` that are long, and of the lemmas these need; the statements
with their docstrings are there. Here each is `Internal.<name>` in place of `Lemmas.<name>`:

* `Stmt.Internal.writes_target_mem`: the stores a statement issues go to the buffers it names (with
  `Internal.forLoop.go_succ`, `Internal.forLoop_succ`, `Internal.forLoop_ind`);
* `Stmt.Internal.mem_writes_groupFor`: every iteration of a loop shared by a group is run by exactly one work item
  (with `Stmt.Internal.writes_seqOf_fixed`, `Stmt.Internal.writes_groupFor`);
* `Internal.perm_groupFor_positions`: the positions the work items of a group run in a shared loop are each
  `p < n` once.
-/

@[expose] public section

namespace NumLean.KernelLang

open NumLean.Tensor

variable {α β : Type}

/-- The proof of `Lemmas.forLoop.go_succ`. -/
theorem Internal.forLoop.go_succ (lo : Int) (step : Int → α → α) (k n : Nat) (a : α) :
    forLoop.go lo step k (n + 1) a = step (lo + (k + n : Nat)) (forLoop.go lo step k n a) := by
  induction n generalizing k a with
  | zero => simp [forLoop.go]
  | succ n ih =>
    rw [forLoop.go, ih (k + 1), forLoop.go]
    congr 3
    omega

/-- The proof of `Lemmas.forLoop_succ`. -/
theorem Internal.forLoop_succ (lo : Int) (n : Nat) (step : Int → α → α) (a : α) :
    forLoop lo (n + 1) step a = step (lo + n) (forLoop lo n step a) := by
  simpa [forLoop] using Internal.forLoop.go_succ lo step 0 n a

/-- The proof of `Lemmas.forLoop_ind`. -/
theorem Internal.forLoop_ind (P : α → Prop) (lo : Int) (n : Nat) (step : Int → α → α) (a : α) (h0 : P a)
    (hs : ∀ i a, P a → P (step i a)) : P (forLoop lo n step a) := by
  induction n with
  | zero => exact h0
  | succ n ih => rw [Internal.forLoop_succ]; exact hs _ _ ih

/-- The proof of `Stmt.Lemmas.writes_target_mem`. -/
theorem Stmt.Internal.writes_target_mem {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt]
    {S : Sig} (c : Ctx R S) {Γ : List Ty} (s : Stmt S Γ) :
    ∀ (ρ : Env R Γ) (w : Write R S.outs), w ∈ s.writes c ρ → w.target.idx ∈ s.storesTo := by
  induction s with
  | skip => intro ρ w h; simp [Stmt.writes] at h
  | assign v e => intro ρ w h; simp [Stmt.writes] at h
  | setComp v k e => intro ρ w h; simp [Stmt.writes] at h
  | store b i e =>
    intro ρ w h
    simp only [Stmt.writes, List.mem_singleton] at h
    subst h
    simp [Stmt.storesTo]
  | seq a b iha ihb =>
    intro ρ w h
    simp only [Stmt.writes, List.mem_append] at h
    simp only [Stmt.storesTo, List.mem_append]
    exact h.imp (iha ρ w) (ihb _ w)
  | letMut e rest ih => intro ρ w h; exact ih _ w h
  | ite k t e iht ihe =>
    intro ρ w h
    simp only [Stmt.writes] at h
    simp only [Stmt.storesTo, List.mem_append]
    cases hk : Expr.eval c ρ k <;> rw [hk] at h
    · exact Or.inr (ihe ρ w h)
    · exact Or.inl (iht ρ w h)
  | forRange lo hi body ih =>
    intro ρ w h
    simp only [Stmt.writes] at h
    refine Internal.forLoop_ind
      (fun (st : Env R _ × List (Write R S.outs)) => ∀ w ∈ st.2, w.target.idx ∈ (Stmt.forRange lo hi body).storesTo)
      _ _ _ (ρ, []) (fun w h => by simp at h) (fun i st hst w hw => ?_) w h
    rcases List.mem_append.mp hw with hw | hw
    · exact hst w hw
    · exact ih _ w hw

section GroupFor

variable {R : Type} [ROps R] {Rt : {r : Rank} → Shape r → Type} [SmallTensorOps R Rt] {S : Sig} {Γ : List Ty}

/-- The proof of `Stmt.Lemmas.writes_seqOf_fixed`. -/
theorem Stmt.Internal.writes_seqOf_fixed (c : Ctx R S) (ρ : Env R Γ) :
    ∀ (l : List (Stmt S Γ)), (∀ s ∈ l, s.eval c ρ = ρ) →
      (Stmt.seqOf l).eval c ρ = ρ ∧ (Stmt.seqOf l).writes c ρ = l.flatMap (fun s => s.writes c ρ)
  | [], _ => ⟨rfl, rfl⟩
  | [s], h => ⟨h s (List.mem_singleton.mpr rfl), by simp [Stmt.seqOf]⟩
  | s :: t :: l, h => by
    have hs := h s (List.mem_cons_self ..)
    obtain ⟨e, w⟩ := Stmt.Internal.writes_seqOf_fixed c ρ (t :: l) (fun x hx => h x (List.mem_cons_of_mem _ hx))
    refine ⟨?_, ?_⟩
    · show (Stmt.seqOf (t :: l)).eval c (s.eval c ρ) = ρ
      rw [hs, e]
    · show s.writes c ρ ++ (Stmt.seqOf (t :: l)).writes c (s.eval c ρ) = _
      rw [hs, w]
      rfl

/-- The proof of `Stmt.Lemmas.writes_groupFor`. -/
theorem Stmt.Internal.writes_groupFor (c : Ctx R S) (ρ : Env R Γ) (lid : Expr S Γ .int) (L n : Nat)
    (body : Stmt S (.int :: Γ)) (l : Nat) (hl : lid.eval c ρ = (l : Int))
    (hb : ∀ p : Int, (body.eval c (p, ρ)).2 = ρ) :
    (Stmt.groupFor lid L n body).eval c ρ = ρ ∧
    (Stmt.groupFor lid L n body).writes c ρ
      = (List.finRange ((n + L - 1) / L)).flatMap fun q =>
          if l + q.val * L < n then body.writes c (((l + q.val * L : Nat) : Int), ρ) else [] := by
  unfold Stmt.groupFor
  have key := Stmt.Internal.writes_seqOf_fixed c ρ
    (List.ofFn fun q : Fin ((n + L - 1) / L) =>
      Stmt.letMut (Expr.ibin .add lid (.litInt ((q.val * L : Nat) : Int)))
        (Stmt.ite (.icmp .lt (.var .here) (.litInt (n : Int))) body .skip)) ?_
  · refine ⟨key.1, ?_⟩
    rw [key.2, List.ofFn_eq_map, List.flatMap_map]
    refine List.flatMap_congr fun q _ => ?_
    simp only [Stmt.writes, Expr.eval, Env.get, IBin.eval, Cmp.evalInt, hl]
    by_cases h : l + q.val * L < n
    · have h' : ((l : Int) + ((q.val * L : Nat) : Int)) < (n : Int) := by exact_mod_cast h
      simp only [h, h', decide_true, Bool.cond_true, ↓reduceIte]
      rw [show ((l : Int) + ((q.val * L : Nat) : Int)) = ((l + q.val * L : Nat) : Int) by push_cast; rfl]
    · have h' : ¬ ((l : Int) + ((q.val * L : Nat) : Int)) < (n : Int) := fun hh => h (by exact_mod_cast hh)
      simp only [h, h', decide_false, Bool.cond_false, ↓reduceIte]
  · intro s hs
    obtain ⟨q, rfl⟩ := List.mem_ofFn.mp hs
    simp only [Stmt.eval, Bool.cond_eq_ite]
    split <;> simp only [hb]

/-- The proof of `Stmt.Lemmas.mem_writes_groupFor`. -/
theorem Stmt.Internal.mem_writes_groupFor (L n : Nat) (c : Fin L → Ctx R S) (ρ : (l : Fin L) → Env R Γ)
    (lid : Expr S Γ .int) (body : Stmt S (.int :: Γ)) (hl : ∀ l, lid.eval (c l) (ρ l) = (l.val : Int))
    (hb : ∀ l (p : Int), (body.eval (c l) (p, ρ l)).2 = ρ l) (w : Write R S.outs) :
    (w ∈ (List.finRange L).flatMap fun l => (Stmt.groupFor lid L n body).writes (c l) (ρ l)) ↔
      ∃ (p : Nat) (_ : p < n) (hL : 0 < L),
        w ∈ body.writes (c ⟨p % L, Nat.mod_lt _ hL⟩) ((p : Int), ρ ⟨p % L, Nat.mod_lt _ hL⟩) := by
  constructor
  · intro h
    obtain ⟨l, _, hw⟩ := List.mem_flatMap.mp h
    rw [(Stmt.Internal.writes_groupFor (c l) (ρ l) lid L n body l.val (hl l) (hb l)).2] at hw
    obtain ⟨q, _, hw⟩ := List.mem_flatMap.mp hw
    split at hw
    · rename_i hp
      have hL : 0 < L := Nat.lt_of_le_of_lt (Nat.zero_le _) l.isLt
      refine ⟨l.val + q.val * L, hp, hL, ?_⟩
      have e : (⟨(l.val + q.val * L) % L, Nat.mod_lt _ hL⟩ : Fin L) = l :=
        Fin.ext (by simp [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.isLt])
      rw [e]
      exact hw
    · cases hw
  · rintro ⟨p, hp, hL, hw⟩
    refine List.mem_flatMap.mpr ⟨⟨p % L, Nat.mod_lt _ hL⟩, List.mem_finRange _, ?_⟩
    rw [(Stmt.Internal.writes_groupFor _ _ lid L n body (p % L) (hl _) (hb _)).2]
    have hq : p / L < (n + L - 1) / L := by
      have h1 := Nat.div_add_mod p L
      have h2 := Nat.mod_lt p hL
      rw [Nat.lt_div_iff_mul_lt hL]
      have : p / L * L = L * (p / L) := Nat.mul_comm _ _
      omega
    refine List.mem_flatMap.mpr ⟨⟨p / L, hq⟩, List.mem_finRange _, ?_⟩
    have e : p % L + p / L * L = p := by rw [Nat.mul_comm]; have := Nat.div_add_mod p L; omega
    simp only [e, hp, ↓reduceIte]
    exact hw

/-- The proof of `Lemmas.perm_groupFor_positions`. -/
theorem Internal.perm_groupFor_positions (L n : Nat) (hL : 0 < L) :
    List.Perm ((List.finRange L).flatMap fun l => (List.finRange ((n + L - 1) / L)).flatMap fun q =>
        if l.val + q.val * L < n then [l.val + q.val * L] else [])
      (List.range n) := by
  have hmem : ∀ (l : Fin L) (x : Nat), (x ∈ (List.finRange ((n + L - 1) / L)).flatMap fun q =>
      if l.val + q.val * L < n then [l.val + q.val * L] else []) → x % L = l.val ∧ x < n := by
    intro l x hx
    obtain ⟨q, _, hq⟩ := List.mem_flatMap.mp hx
    split at hq
    · rw [List.mem_singleton.mp hq]
      exact ⟨by rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt l.isLt], ‹_›⟩
    · cases hq
  refine (List.perm_ext_iff_of_nodup ?_ List.nodup_range).mpr fun p => ?_
  · rw [List.nodup_flatMap]
    refine ⟨fun l _ => ?_, ?_⟩
    · rw [List.nodup_flatMap]
      refine ⟨fun q _ => by split <;> simp, ?_⟩
      refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange _) fun q _ q' _ hne => ?_
      intro x hx hx'
      dsimp only at hx hx'
      split at hx
      · split at hx'
        · have e1 := List.mem_singleton.mp hx
          have e2 := List.mem_singleton.mp hx'
          have : q.val * L = q'.val * L := by omega
          exact hne (Fin.ext (Nat.eq_of_mul_eq_mul_right hL this))
        · cases hx'
      · cases hx
    · refine List.Nodup.pairwise_of_forall_ne (List.nodup_finRange _) fun l _ l' _ hne => ?_
      intro x hx hx'
      exact hne (Fin.ext ((hmem l x hx).1.symm.trans (hmem l' x hx').1))
  · constructor
    · intro hp
      obtain ⟨l, _, hx⟩ := List.mem_flatMap.mp hp
      exact List.mem_range.mpr (hmem l p hx).2
    · intro hp
      have hpn := List.mem_range.mp hp
      have hq : p / L < (n + L - 1) / L := by
        have h1 := Nat.div_add_mod p L
        have h2 := Nat.mod_lt p hL
        rw [Nat.lt_div_iff_mul_lt hL]
        have : p / L * L = L * (p / L) := Nat.mul_comm _ _
        omega
      refine List.mem_flatMap.mpr ⟨⟨p % L, Nat.mod_lt _ hL⟩, List.mem_finRange _,
        List.mem_flatMap.mpr ⟨⟨p / L, hq⟩, List.mem_finRange _, ?_⟩⟩
      have e : p % L + p / L * L = p := by rw [Nat.mul_comm]; have := Nat.div_add_mod p L; omega
      simp only [e, hpn, ↓reduceIte, List.mem_singleton]

end GroupFor

end NumLean.KernelLang
