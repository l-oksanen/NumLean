module

public import NumLean.Kernel.IR.AxesLemmas
public import NumLean.Kernel.Lib.Internal.UpdateN
public import NumLean.Kernel.Run.Layout
public import NumLean.Kernel.Scatter.Ordered

/-!
# The ordered scatter-add through layouts: the proofs

The theorems about the definitions of `Scatter/Ordered.lean`, listed in `Scatter/OrderedLemmas.lean`:

* `Internal.fold_eq`: **the fold of the scatter-add over the positions of the axes, restricted to the positions
  whose indices along the axes along which the destination moves are `u`, is the fold over the axis along which
  it does not move**, in the order of that axis;
* `Internal.dot_keptDig`, `Internal.inBox_keptDig`: the destination position of indices depends only on their
  indices along the axes along which the destination moves, which are inside those axes;
* `Internal.dot_inj`: under `injCheck`, different indices along the axes have different positions;
* `Internal.inBox_dig`, `Internal.posN_inj`: the work items of a launch over the axes along which the destination
  moves have different destinations (the independence of `scatterRedN`).
-/

@[expose] public section

namespace NumLean.KernelLang.ScatterAdd

open Axes

/-! ### Lists -/

theorem Internal.range_mul (a b : Nat) :
    List.range (a * b) = (List.range a).flatMap fun i => (List.range b).map fun j => i * b + j := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [Nat.succ_mul, List.range_add, ih, List.range_succ, List.flatMap_append]
    simp

theorem Internal.foldl_flatMap' {α β γ : Type} (l : List α) (h : α → List β) (f : γ → β → γ) (v : γ) :
    (l.flatMap h).foldl f v = l.foldl (fun acc a => (h a).foldl f acc) v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih => simp only [List.flatMap_cons, List.foldl_append, List.foldl_cons, ih]

theorem Internal.foldl_congr' {α γ : Type} (l : List α) (f g : γ → α → γ) (v : γ)
    (h : ∀ acc a, a ∈ l → f acc a = g acc a) : l.foldl f v = l.foldl g v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h v a List.mem_cons_self]
    exact ih _ fun acc b hb => h acc b (List.mem_cons_of_mem a hb)

/-- A fold whose steps leave the state are the identity. -/
theorem Internal.foldl_id {α γ : Type} (l : List α) (f : γ → α → γ) (v : γ) (h : ∀ acc a, a ∈ l → f acc a = acc) :
    l.foldl f v = v := by
  induction l generalizing v with
  | nil => rfl
  | cons a l ih =>
    simp only [List.foldl_cons]
    rw [h v a List.mem_cons_self]
    exact ih _ fun acc b hb => h acc b (List.mem_cons_of_mem a hb)

/-- A fold over `0, …, n - 1` in which only the step `u0` changes the state. -/
theorem Internal.foldl_range_single {γ : Type} (n u0 : Nat) (hu : u0 < n) (B : Nat → γ → γ)
    (hB : ∀ i, i ≠ u0 → ∀ acc, B i acc = acc) (v : γ) :
    (List.range n).foldl (fun acc i => B i acc) v = B u0 v := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    by_cases hn : n = u0
    · subst hn
      rw [foldl_id _ _ _ fun acc i hi => hB i (by rw [List.mem_range] at hi; omega) acc]
    · rw [ih (by omega), hB n hn]

/-! ### Digits of a position on axes with a first axis -/

theorem Internal.dig_cons_mul_add (e : Nat) (es : List Nat) (i j : Nat) (hj : j < es.prod) :
    dig (e :: es) (i * es.prod + j) = i :: dig es j := by
  have hP : 0 < es.prod := by omega
  show (i * es.prod + j) / es.prod :: dig es ((i * es.prod + j) % es.prod) = i :: dig es j
  rw [Nat.mul_comm i, Nat.mul_add_div hP, Nat.div_eq_of_lt hj, Nat.add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hj]

theorem Internal.strides_cons (a : Nat × List Int) (A : List (Nat × List Int)) (l : Nat) :
    strides (a :: A) l = a.2.getD l 0 :: strides A l := rfl

theorem Internal.dot_cons (d : Nat) (ds : List Nat) (s : Int) (ss : List Int) :
    dot (d :: ds) (s :: ss) = (d : Int) * s + dot ds ss := rfl

/-! ### The fold of the scatter-add -/

/-- **The ordered fold of the contributions to one destination.** -/
theorem Internal.fold_eq {R : Type} [Add R] : ∀ (A : List (Nat × List Int)) (_hred : (red A).length ≤ 1)
    (g : Int → R) (u : List Nat) (_hu : InBox ((kept A).map (·.1)) u) (v : R),
    (List.range (A.map (·.1)).prod).foldl (fun acc e =>
        if keptDig A (dig (A.map (·.1)) e) = u then acc + g (dot (dig (A.map (·.1)) e) (strides A 0)) else acc) v
      = (List.range (count A)).foldl (fun acc (t : Nat) =>
          acc + g (dot u (strides (kept A) 0) + ((t : Nat) : Int) * redStride A)) v
  | [], _, g, u, hu, v => by
    have hu0 : u = [] := List.forall₂_nil_right_iff.mp hu
    subst hu0
    simp [count, red, redStride, keptDig, dig, dot]
  | a :: A, hred, g, u, hu, v => by
    simp only [List.map_cons, List.prod_cons]
    rw [Internal.range_mul, Internal.foldl_flatMap']
    by_cases ha : dstr a ≠ 0
    · -- the destination moves along the first axis
      have hk : kept (a :: A) = a :: kept A := List.filter_cons_of_pos (by simpa using ha)
      have hr : red (a :: A) = red A := List.filter_cons_of_neg (by simpa using ha)
      rw [hk, List.map_cons] at hu
      obtain ⟨u0, u', hu0, hu', rfl⟩ := List.forall₂_cons_right_iff.mp hu
      rw [Internal.foldl_range_single a.1 u0 hu0]
      · rw [List.foldl_map]
        rw [Internal.foldl_congr' _ _ (fun acc j =>
            if keptDig A (dig (A.map (·.1)) j) = u' then
              acc + (fun z => g ((u0 : Int) * sstr a + z)) (dot (dig (A.map (·.1)) j) (strides A 0))
            else acc) _ (fun acc j hj => by
              rw [List.mem_range] at hj
              rw [Internal.dig_cons_mul_add _ _ _ _ hj, Internal.strides_cons, Internal.dot_cons]
              simp only [keptDig, ha, ne_eq, not_false_eq_true, ↓reduceIte, List.cons.injEq, true_and]
              rfl)]
        refine (Internal.fold_eq A (by rw [← hr]; exact hred) (fun z => g ((u0 : Int) * sstr a + z)) u' hu' v).trans ?_
        rw [hk]
        simp only [count, redStride, hr, Internal.strides_cons, Internal.dot_cons]
        refine Internal.foldl_congr' _ _ _ _ fun acc t _ => ?_
        rw [Int.add_assoc]
        rfl
      · intro i hi acc
        rw [List.foldl_map]
        refine Internal.foldl_id _ _ _ fun acc' j hj => ?_
        rw [List.mem_range] at hj
        rw [Internal.dig_cons_mul_add _ _ _ _ hj]
        simp [keptDig, ha, hi]
    · -- the destination does not move along the first axis
      have ha' : dstr a = 0 := by simpa using ha
      have hk : kept (a :: A) = kept A := List.filter_cons_of_neg (by simpa using ha')
      have hr : red (a :: A) = a :: red A := List.filter_cons_of_pos (by simpa using ha')
      have hrA : red A = [] := by
        rw [hr, List.length_cons] at hred
        exact List.eq_nil_of_length_eq_zero (by omega)
      rw [hk] at hu
      rw [Internal.foldl_congr' _ _ (fun acc (i : Nat) => acc + g (dot u (strides (kept A) 0) + (i : Int) * sstr a)) _
        (fun acc i _ => ?_)]
      · simp only [count, redStride, hr, hk, List.head?_cons, Option.map_some, Option.getD_some]
      · rw [List.foldl_map]
        rw [Internal.foldl_congr' _ _ (fun acc j =>
            if keptDig A (dig (A.map (·.1)) j) = u then
              acc + (fun z => g ((i : Int) * sstr a + z)) (dot (dig (A.map (·.1)) j) (strides A 0))
            else acc) _ (fun acc j hj => by
              rw [List.mem_range] at hj
              rw [Internal.dig_cons_mul_add _ _ _ _ hj, Internal.strides_cons, Internal.dot_cons]
              simp only [keptDig, ha', ne_eq, not_true_eq_false, ↓reduceIte]
              rfl)]
        refine (Internal.fold_eq A (by rw [hrA]; simp) (fun z => g ((i : Int) * sstr a + z)) u hu acc).trans ?_
        simp only [count, redStride, hrA, List.head?_nil, Option.map_none, Option.getD_none, List.range_one,
          List.foldl_cons, List.foldl_nil]
        congr 2
        push_cast
        ring

/-! ### The destination position -/

theorem Internal.dot_keptDig : ∀ (A : List (Nat × List Int)) (ds : List Nat), ds.length = A.length →
    dot ds (strides A 1) = dot (keptDig A ds) (strides (kept A) 1)
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | a :: A, d :: ds, h => by
    have ih := Internal.dot_keptDig A ds (by simpa using h)
    by_cases ha : dstr a ≠ 0
    · have hk : kept (a :: A) = a :: kept A := List.filter_cons_of_pos (by simpa using ha)
      rw [hk, Internal.strides_cons, Internal.strides_cons, Internal.dot_cons]
      simp only [keptDig, ha, ne_eq, not_false_eq_true, ↓reduceIte, Internal.dot_cons, ih]
    · have ha' : dstr a = 0 := by simpa using ha
      have hk : kept (a :: A) = kept A := List.filter_cons_of_neg (by simpa using ha')
      rw [hk, Internal.strides_cons, Internal.dot_cons]
      simp only [keptDig, ha', ne_eq, not_true_eq_false, ↓reduceIte, ← ih]
      have : a.2.getD 1 0 = 0 := ha'
      rw [this, Int.mul_zero, Int.zero_add]

theorem Internal.inBox_keptDig : ∀ (A : List (Nat × List Int)) (ds : List Nat), InBox (A.map (·.1)) ds →
    InBox ((kept A).map (·.1)) (keptDig A ds)
  | [], [], _ => List.Forall₂.nil
  | [], _ :: _, h => by simp [InBox] at h
  | _ :: _, [], h => by simp [InBox] at h
  | a :: A, d :: ds, h => by
    rw [List.map_cons] at h
    obtain ⟨hd, h'⟩ := List.forall₂_cons.mp h
    have ih := Internal.inBox_keptDig A ds h'
    by_cases ha : dstr a ≠ 0
    · have hk : kept (a :: A) = a :: kept A := List.filter_cons_of_pos (by simpa using ha)
      simp only [keptDig, ha, ne_eq, not_false_eq_true, ↓reduceIte, hk, List.map_cons]
      exact List.Forall₂.cons hd ih
    · have ha' : dstr a = 0 := by simpa using ha
      have hk : kept (a :: A) = kept A := List.filter_cons_of_neg (by simpa using ha')
      simp only [keptDig, ha', ne_eq, not_true_eq_false, ↓reduceIte, hk]
      exact ih

/-! ### Injectivity -/

theorem Internal.dot_bounds : ∀ (l : List (Nat × Int)) (_h : nestedDesc l = true) (u : List Nat)
    (_hu : InBox (l.map (·.1)) u), 0 ≤ dot u (l.map (·.2)) ∧ dot u (l.map (·.2)) ≤ span l
  | [], _, u, hu => by
    have : u = [] := List.forall₂_nil_right_iff.mp hu
    subst this
    simp [dot, span]
  | (e, s) :: rest, h, u, hu => by
    simp only [nestedDesc, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨⟨hs, -⟩, hrest⟩ := h
    rw [List.map_cons] at hu
    obtain ⟨d, ds, hd, hds, rfl⟩ := List.forall₂_cons_right_iff.mp hu
    obtain ⟨h0, h1⟩ := Internal.dot_bounds rest hrest ds hds
    simp only [List.map_cons, Internal.dot_cons, span]
    have hd' : (d : Int) ≤ (e : Int) - 1 := by simp only at hd; omega
    constructor
    · have : 0 ≤ (d : Int) * s := Int.mul_nonneg (by omega) (by omega)
      omega
    · have : (d : Int) * s ≤ ((e : Int) - 1) * s := Int.mul_le_mul_of_nonneg_right hd' (by omega)
      omega

theorem Internal.dot_inj_desc : ∀ (l : List (Nat × Int)) (_h : nestedDesc l = true) (u u' : List Nat)
    (_hu : InBox (l.map (·.1)) u) (_hu' : InBox (l.map (·.1)) u'),
    dot u (l.map (·.2)) = dot u' (l.map (·.2)) → u = u'
  | [], _, u, u', hu, hu', _ => by
    rw [List.forall₂_nil_right_iff.mp hu, List.forall₂_nil_right_iff.mp hu']
  | (e, s) :: rest, h, u, u', hu, hu', he => by
    have h' := h
    simp only [nestedDesc, Bool.and_eq_true, decide_eq_true_eq] at h'
    obtain ⟨⟨hs, hspan⟩, hrest⟩ := h'
    rw [List.map_cons] at hu hu'
    obtain ⟨d, ds, -, hds, rfl⟩ := List.forall₂_cons_right_iff.mp hu
    obtain ⟨d', ds', -, hds', rfl⟩ := List.forall₂_cons_right_iff.mp hu'
    obtain ⟨a0, a1⟩ := Internal.dot_bounds rest hrest ds hds
    obtain ⟨b0, b1⟩ := Internal.dot_bounds rest hrest ds' hds'
    simp only [List.map_cons, Internal.dot_cons] at he
    have hdd : (d : Int) = d' := by
      have k1 : ((d : Int) * s + dot ds (rest.map (·.2))) / s = d := by
        rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt a0 (by omega), Int.zero_add]
      have k2 : ((d' : Int) * s + dot ds' (rest.map (·.2))) / s = d' := by
        rw [Int.add_comm, Int.add_mul_ediv_right _ _ (by omega), Int.ediv_eq_zero_of_lt b0 (by omega), Int.zero_add]
      rw [← k1, ← k2, he]
    have hd : d = d' := by exact_mod_cast hdd
    subst hd
    have hrest' : dot ds (rest.map (·.2)) = dot ds' (rest.map (·.2)) := by omega
    rw [Internal.dot_inj_desc rest hrest ds ds' hds hds' hrest']

theorem Internal.dot_reverse : ∀ (u : List Nat) (ss : List Int), u.length = ss.length →
    dot u.reverse ss.reverse = dot u ss
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | d :: ds, s :: ss, h => by
    rw [List.reverse_cons, List.reverse_cons, Axes.Lemmas.dot_append _ _ _ _ (by simpa using h), Internal.dot_reverse ds ss
      (by simpa using h), Internal.dot_cons]
    simp [dot]
    ring

/-- **Under `injCheck`, different indices along the axes have different positions.** -/
theorem Internal.dot_inj (l : List (Nat × Int)) (h : injCheck l = true) (u u' : List Nat)
    (hu : InBox (l.map (·.1)) u) (hu' : InBox (l.map (·.1)) u') (he : dot u (l.map (·.2)) = dot u' (l.map (·.2))) :
    u = u' := by
  unfold injCheck at h
  rcases Bool.or_eq_true_iff.mp h with h | h
  · exact Internal.dot_inj_desc l h u u' hu hu' he
  · have hl : u.length = (l.map (·.2)).length := by rw [hu.length_eq]; simp
    have hl' : u'.length = (l.map (·.2)).length := by rw [hu'.length_eq]; simp
    have hr := Internal.dot_inj_desc l.reverse h u.reverse u'.reverse
      (by rw [List.map_reverse]; exact List.forall₂_reverse_iff.mpr hu)
      (by rw [List.map_reverse]; exact List.forall₂_reverse_iff.mpr hu')
      (by rw [List.map_reverse, Internal.dot_reverse _ _ hl, Internal.dot_reverse _ _ hl']; exact he)
    exact List.reverse_injective hr

/-! ### The plan -/

theorem Internal.red_le_of_ok {A : List (Nat × List Int)} (h : ok A = true) : (red A).length ≤ 1 := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1

theorem Internal.injCheck_of_ok {A : List (Nat × List Int)} (h : ok A = true) : injCheck (keptAxes A) = true := by
  simp only [ok, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.2

/-! ### The launch over the axes along which the destination moves -/

/-- The indices by division of a position on the axes are inside the axes. -/
theorem Internal.inBox_dig : ∀ (dims : List Nat) (i : Nat), i < dims.prod → InBox dims (dig dims i)
  | [], _, _ => List.Forall₂.nil
  | e :: es, i, hi => by
    rw [List.prod_cons] at hi
    have hP : 0 < es.prod := Nat.pos_of_ne_zero fun h0 => by rw [h0] at hi; omega
    exact List.Forall₂.cons (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hi))
      (Internal.inBox_dig es _ (Nat.mod_lt _ hP))

/-- The extents of the axes along which the destination moves, with their destination strides. -/
theorem Internal.keptAxes_fst (A : List (Nat × List Int)) : (keptAxes A).map (·.1) = (kept A).map (·.1) := by
  simp [keptAxes]

theorem Internal.keptAxes_snd (A : List (Nat × List Int)) : (keptAxes A).map (·.2) = strides (kept A) 1 := by
  simp [keptAxes, strides, dstr]

/-- **The work items of the launch over the axes along which the destination moves have different
destinations**, under `injCheck`. -/
theorem Internal.posN_inj (A : List (Nat × List Int)) (h : injCheck (keptAxes A) = true) (off : Int)
    (post : List Int) (w w' : Nat) (hw : w < (Grid.ofDims ((kept A).map (·.1))).n)
    (hw' : w' < (Grid.ofDims ((kept A).map (·.1))).n)
    (he : Update.posN (fun j => (off :: strides (kept A) 1 ++ post).getD j 0)
        (Grid.ofDims ((kept A).map (·.1))).dims.length 0 (Grid.ofDims ((kept A).map (·.1))) w
      = Update.posN (fun j => (off :: strides (kept A) 1 ++ post).getD j 0)
        (Grid.ofDims ((kept A).map (·.1))).dims.length 0 (Grid.ofDims ((kept A).map (·.1))) w') : w = w' := by
  have hl : (strides (kept A) 1).length = (Grid.ofDims ((kept A).map (·.1))).dims.length := by
    simp [strides, Grid.ofDims]
  have k1 := Update.Lemmas.posN_getD [] post off (strides (kept A) 1) (Grid.ofDims ((kept A).map (·.1))) hl w
  have k2 := Update.Lemmas.posN_getD [] post off (strides (kept A) 1) (Grid.ofDims ((kept A).map (·.1))) hl w'
  simp only [List.nil_append, List.length_nil, List.cons_append] at k1 k2 he
  rw [k1, k2] at he
  have hn : ∀ v, v < (Grid.ofDims ((kept A).map (·.1))).n → v < ((kept A).map (·.1)).prod := by
    intro v hv
    simpa [Grid.ofDims, Lemmas.axesSize_eq_prod] using hv
  have hd : dot (dig ((kept A).map (·.1)) w) (strides (kept A) 1)
      = dot (dig ((kept A).map (·.1)) w') (strides (kept A) 1) := by
    have he' := Int.add_left_cancel he
    simp only [Grid.ofDims] at he'
    rwa [Lemmas.digits_eq_dig _ _ (hn w hw), Lemmas.digits_eq_dig _ _ (hn w' hw')] at he'
  have key := Internal.dot_inj (keptAxes A) h _ _
    (by rw [Internal.keptAxes_fst]; exact Internal.inBox_dig _ _ (hn w hw))
    (by rw [Internal.keptAxes_fst]; exact Internal.inBox_dig _ _ (hn w' hw'))
    (by rw [Internal.keptAxes_snd]; exact hd)
  rw [← Lemmas.flat_dig _ w (hn w hw), ← Lemmas.flat_dig _ w' (hn w' hw'), key]

end NumLean.KernelLang.ScatterAdd
