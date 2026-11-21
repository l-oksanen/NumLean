module

public import NumLean.Kernel.Run.Stores
public import NumLean.Kernel.IR.EvalLemmas

/-!
# Lemmas about lists of stores

In the namespace `Stores.Lemmas`, about a list of single stores `(destination, value)`:

* `store_comm`, `Independent.eq_of_dest`, `Independent.perm`: independent stores commute;
* `run_perm`: **the result does not depend on the order** of independent stores (every schedule of the device);
* `run_eq_writer`, `run_of_not_dest`: the value of a location is the one of its unique writer, or the initial one;
* `runLive_eq`: stores computed while the output is read give the same result when no store goes where a later
  read goes;
* `run_congr_at`, `runArray_size`, `runArray_getD`: the fold on arrays.
-/

@[expose] public section

namespace NumLean.KernelLang

namespace Stores

variable {α : Type}

theorem Lemmas.store_comm (m : Nat) (f : Nat → α) (a b : Int × α) (h : InB m a.1 → InB m b.1 → a.1 ≠ b.1) :
    store m (store m f a) b = store m (store m f b) a := by
  unfold store
  by_cases ha : InB m a.1 <;> by_cases hb : InB m b.1 <;> simp only [ha, hb, ite_true, ite_false]
  have hne : a.1.toNat ≠ b.1.toNat := by
    have := h ha hb
    unfold InB at ha hb
    omega
  exact Function.update_comm hne _ _ _

/-- Two stores of an independent list with the same destination inside the output are the same store. -/
theorem Lemmas.Independent.eq_of_dest {m : Nat} {ws : List (Int × α)} (h : Independent m ws) {a b : Int × α}
    (ha : a ∈ ws) (hb : b ∈ ws) (hia : InB m a.1) (hab : a.1 = b.1) : a = b := by
  have hib : InB m b.1 := hab ▸ hia
  exact List.inj_on_of_nodup_map h (List.mem_filter.2 ⟨ha, by simpa using hia⟩)
    (List.mem_filter.2 ⟨hb, by simpa using hib⟩) hab

theorem Lemmas.Independent.perm {m : Nat} {ws ws' : List (Int × α)} (h : Independent m ws) (p : ws.Perm ws') :
    Independent m ws' :=
  (((p.filter _).map _).nodup_iff).1 h

/-- **Order independence.** The stores of an independent list give the same array in every order: for every
permutation of the single stores, hence for every order and every interleaving of the work items. -/
theorem Lemmas.run_perm {m : Nat} {ws ws' : List (Int × α)} (h : Independent m ws) (p : ws.Perm ws') (f : Nat → α) :
    run m ws f = run m ws' f := by
  unfold run
  refine List.Perm.foldl_eq' p ?_ f
  intro a ha b hb g
  by_cases hab : a = b
  · rw [hab]
  · exact Lemmas.store_comm m g a b fun hia _ e => hab ((Stores.Lemmas.Independent.eq_of_dest h) ha hb hia e)

/-- A location that no store names keeps its initial value (no independence needed). -/
theorem Lemmas.run_of_not_dest (m : Nat) (ws : List (Int × α)) (f : Nat → α) (j : Nat)
    (h : ∀ w ∈ ws, w.1 ≠ (j : Int)) : run m ws f j = f j := by
  unfold run
  induction ws generalizing f with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih _ fun w' hw' => h w' (List.mem_cons_of_mem _ hw')]
    unfold store
    split
    · next hi =>
      have := h w List.mem_cons_self
      unfold InB at hi
      exact Function.update_of_ne (by omega) _ _
    · rfl

/-- A location that no store inside the output goes to keeps its content. -/
theorem Lemmas.run_of_not_inB_dest (m : Nat) (ws : List (Int × α)) (f : Nat → α) (j : Nat)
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

/-- **In place is the same as from the initial contents.** The computations `cs` have the stores `orig` when
they read the initial contents `f0`, and these are independent. If every computation gives its store `orig c`
whenever the output agrees with `f0` at the locations **that no other computation stores to** (it may read its
own destination and what nobody writes), then computing every store from the contents at its turn gives the
result of the stores `orig`. With `Lemmas.run_perm` this holds for every order of the computations. -/
theorem Lemmas.runLive_eq {ι : Type} (m : Nat) (comp : (Nat → α) → ι → Int × α) (orig : ι → Int × α)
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
      refine Lemmas.run_of_not_inB_dest m _ f0 p ?_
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

/-- **The unique writer.** After the stores of an independent list, the destination of each store inside the
output holds the value of that store. With `Lemmas.run_of_not_dest`: the result is the function that maps a location to
the value of its unique writer, and to the initial value when there is none. -/
theorem Lemmas.run_eq_writer {m : Nat} {ws : List (Int × α)} (h : Independent m ws) (f : Nat → α) {w : Int × α}
    (hw : w ∈ ws) (hi : InB m w.1) : run m ws f w.1.toNat = w.2 := by
  obtain ⟨s, t, rfl⟩ := List.append_of_mem hw
  have p : (s ++ w :: t).Perm ((s ++ t) ++ [w]) :=
    List.perm_middle.trans (List.perm_append_singleton w (s ++ t)).symm
  rw [Lemmas.run_perm h p]
  unfold run
  rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
  unfold store
  simp only [hi, ite_true, Function.update_self]

/-- The value at a location depends on the initial contents at that location only. -/
theorem Lemmas.run_congr_at (m : Nat) (ws : List (Int × α)) (f g : Nat → α) (j : Nat) (h : f j = g j) :
    run m ws f j = run m ws g j := by
  unfold run
  induction ws generalizing f g with
  | nil => exact h
  | cons w ws ih =>
    rw [List.foldl_cons, List.foldl_cons]
    apply ih
    unfold store
    split
    · by_cases hj : j = w.1.toNat
      · subst hj
        rw [Function.update_self, Function.update_self]
      · rw [Function.update_of_ne hj, Function.update_of_ne hj, h]
    · exact h

theorem Lemmas.runArray_size (ws : List (Int × α)) (a : Array α) : (runArray ws a).size = a.size := by
  unfold runArray
  induction ws generalizing a with
  | nil => rfl
  | cons w ws ih =>
    rw [List.foldl_cons, ih]
    split <;> simp

/-- The array update computes the sequential meaning. -/
theorem Lemmas.runArray_getD (ws : List (Int × α)) (a : Array α) (d : α) (j : Nat) :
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
