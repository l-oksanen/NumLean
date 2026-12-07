/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Kernel.Run.Stores

/-!
# Lists of stores: the long proofs

The proofs of the theorems of `Run/StoresLemmas.lean` that are long; the statements with their docstrings are
there, in the namespace `Stores.Lemmas`. Here each is `Stores.Internal.<name>`:

* `Internal.independent_of_inj`: stores whose destination determines the work item and the slot are independent;
* `Internal.runLive_eq` (with `Internal.run_of_not_inB_dest`): stores computed in place give the result of the
  stores computed from the initial contents;
* `Internal.runArray_getD`: the array update computes the sequential meaning.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Stores

variable {α : Type}

/-- The proof of `Lemmas.independent_of_inj`. -/
theorem Internal.independent_of_inj {m : Nat} (n : Nat) (cnt : Nat → Nat) (d : Nat → Nat → Int) (v : Nat → Nat → α)
    (h : ∀ i s i' s', i < n → s < cnt i → i' < n → s' < cnt i' → InB m (d i s) → d i s = d i' s' →
      i = i' ∧ s = s') :
    Independent m ((List.range n).flatMap fun i => (List.range (cnt i)).map fun s => (d i s, v i s)) := by
  -- the stores are the image of the list of the pairs (work item, slot), which has no duplicates
  let pairs : List (Nat × Nat) := (List.range n).flatMap fun i => (List.range (cnt i)).map fun s => (i, s)
  have hmem : ∀ p : Nat × Nat, p ∈ pairs ↔ p.1 < n ∧ p.2 < cnt p.1 := by
    intro ⟨i, s⟩
    simp only [pairs, List.mem_flatMap, List.mem_range, List.mem_map, Prod.mk.injEq]
    constructor
    · rintro ⟨i', hi', s', hs', rfl, rfl⟩
      exact ⟨hi', hs'⟩
    · rintro ⟨hi, hs⟩
      exact ⟨i, hi, s, hs, rfl, rfl⟩
  have hnd : pairs.Nodup := by
    refine List.nodup_flatMap.2 ⟨fun i _ => ?_, ?_⟩
    · exact List.nodup_range.map fun a b hab => (Prod.mk.inj hab).2
    · refine List.nodup_range.pairwise_of_forall_ne fun i _ i' _ hne => ?_
      intro p hp hp'
      simp only [List.mem_map] at hp hp'
      obtain ⟨_, _, rfl⟩ := hp
      obtain ⟨_, _, e⟩ := hp'
      exact hne (Prod.mk.inj e).1.symm
  have heq : ((List.range n).flatMap fun i => (List.range (cnt i)).map fun s => (d i s, v i s))
      = pairs.map fun p => (d p.1 p.2, v p.1 p.2) := by
    simp only [pairs, List.map_flatMap, List.map_map]
    rfl
  unfold Independent
  rw [heq, List.filter_map, List.map_map]
  refine List.Nodup.map_on ?_ (hnd.filter _)
  intro p hp q hq e
  simp only [List.mem_filter, Function.comp, decide_eq_true_eq] at hp hq
  obtain ⟨h1, h2⟩ := (hmem p).1 hp.1
  obtain ⟨h3, h4⟩ := (hmem q).1 hq.1
  obtain ⟨e1, e2⟩ := h p.1 p.2 q.1 q.2 h1 h2 h3 h4 hp.2 e
  exact Prod.ext e1 e2

/-- The proof of `Lemmas.run_of_not_inB_dest`. -/
theorem Internal.run_of_not_inB_dest (m : Nat) (ws : List (Int × α)) (f : Nat → α) (j : Nat)
    (h : ∀ w ∈ ws, ¬(InB m w.1 ∧ w.1.toNat = j)) : run m ws f j = f j := by
  unfold run
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih _ fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]
    unfold store
    by_cases hb : InB m w.1
    · rw [ite_eq_left hb, Function.update_of_ne]
      exact fun e => h w List.mem_cons_self ⟨hb, e.symm⟩
    · rw [ite_eq_right hb]

/-- The proof of `Lemmas.runLive_eq`. -/
theorem Internal.runLive_eq {ι : Type} (m : Nat) (comp : (Nat → α) → ι → Int × α) (orig : ι → Int × α)
    (cs : List ι) (f0 : Nat → α) (hind : Independent m (cs.map orig))
    (hsafe : ∀ c ∈ cs, ∀ f : Nat → α,
      (∀ p, (∀ c' ∈ cs, c' ≠ c → ¬(InB m (orig c').1 ∧ (orig c').1.toNat = p)) → f p = f0 p) →
        comp f c = orig c) :
    runLive m comp cs f0 = run m (cs.map orig) f0 := by
  suffices h : ∀ (suf pre : List ι), cs = pre ++ suf →
      suf.foldl (fun f c => store m f (comp f c)) (run m (pre.map orig) f0) = run m (cs.map orig) f0 from
    h cs [] rfl
  intro suf
  induction suf with
  | nil => intro pre e; rw [e, List.append_nil]; rfl
  | cons c suf ih =>
    intro pre e
    have hc : c ∈ cs := by rw [e]; exact List.mem_append_right _ List.mem_cons_self
    have key : comp (run m (pre.map orig) f0) c = orig c := by
      refine hsafe c hc _ fun p hp => ?_
      refine Internal.run_of_not_inB_dest m _ f0 p ?_
      intro w hw ⟨hb, hpw⟩
      obtain ⟨c', hc', rfl⟩ := List.mem_map.mp hw
      by_cases hcc : c' = c
      · -- the same computation twice, inside the output: the stores would not be independent
        subst hcc
        unfold Independent at hind
        rw [e, List.map_append, List.filter_append, List.map_append, List.map_cons] at hind
        have hl : (orig c').1 ∈ ((pre.map orig).filter fun w => decide (InB m w.1)).map Prod.fst :=
          List.mem_map.mpr ⟨orig c', List.mem_filter.mpr ⟨List.mem_map.mpr ⟨c', hc', rfl⟩, by simpa using hb⟩, rfl⟩
        have hr : (orig c').1 ∈ ((orig c' :: suf.map orig).filter fun w => decide (InB m w.1)).map Prod.fst :=
          List.mem_map.mpr ⟨orig c', List.mem_filter.mpr ⟨List.mem_cons_self, by simpa using hb⟩, rfl⟩
        exact (List.disjoint_of_nodup_append hind) hl hr
      · exact hp c' (by rw [e]; exact List.mem_append_left _ hc') hcc ⟨hb, hpw⟩
    rw [List.foldl_cons, key]
    have e' : cs = (pre ++ [c]) ++ suf := by rw [e, List.append_assoc]; rfl
    have := ih (pre ++ [c]) e'
    rw [List.map_append, List.map_singleton] at this
    unfold run at this ⊢
    rw [List.foldl_append] at this
    exact this

/-- The proof of `Lemmas.runArray_getD`. -/
theorem Internal.runArray_getD (ws : List (Int × α)) (a : Array α) (d : α) (j : Nat) :
    (runArray ws a).getD j d = run a.size ws (fun j => a.getD j d) j := by
  unfold runArray run
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, List.foldl_cons]
    by_cases hi : InB a.size w.1
    · simp only [hi, ite_true]
      rw [ih]
      have hs : (a.setIfInBounds w.1.toNat w.2).size = a.size := by simp
      rw [hs]
      have hf : (fun j => (a.setIfInBounds w.1.toNat w.2).getD j d) = store a.size (fun j => a.getD j d) w := by
        funext j'
        unfold store
        simp only [hi, ite_true]
        unfold InB at hi
        by_cases hj : j' = w.1.toNat
        · subst hj
          rw [Function.update_self]
          simp [Array.getD, show w.1.toNat < a.size by omega]
        · rw [Function.update_of_ne hj]
          simp only [Array.getD_eq_getD_getElem?]
          rw [Array.getElem?_setIfInBounds_ne (Ne.symm hj)]
      rw [hf]
    · simp only [hi, ite_false]
      rw [ih]
      have hf : (fun j => a.getD j d) = store a.size (fun j => a.getD j d) w := by
        unfold store
        simp only [hi, ite_false]
      rw [← hf]

end Stores

end NumLean.KernelLang
