module

public import NumLean.Sparse.Internal.SparseVector.Union
public import NumLean.Tensor.Algebra.Module
public import NumLean.Tensor.Internal.Compressed.Entry

/-!
# `SparseVector.add`: the values of the merge

The facts behind `SparseVector.add` (`NumLean/Sparse/SparseVector.lean`), on the components: the
indices of the two vectors, their values, and the sorted union of the indices
(`Internal/SparseVector/Union.lean`). At a union position the merged value is the sum of the two
entries found, one of them `0` when the position is on one side only.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

universe u v

section MergeList

variable {X : Type*} [Add X]

/-- The two-pointer merge of two lists of (key, value), with the branch order of `mergeLoop`: the entry
with the smaller key first, two entries with equal keys once with the sum of their values, and the
leftover of either list last. -/
def mergeList (A B : List (Nat × X)) : List (Nat × X) :=
  match A, B with
  | [], B => B
  | e :: A', [] => e :: A'
  | e :: A', f :: B' =>
    if e.1 < f.1 then e :: mergeList A' (f :: B')
    else if f.1 < e.1 then f :: mergeList (e :: A') B'
    else (e.1, e.2 + f.2) :: mergeList A' B'
termination_by A.length + B.length

@[simp] theorem mergeList_nil_left (B : List (Nat × X)) : mergeList [] B = B := by
  rw [mergeList]

@[simp] theorem mergeList_nil_right (A : List (Nat × X)) : mergeList A [] = A := by
  cases A <;> rw [mergeList]

theorem mergeList_cons_cons (e f : Nat × X) (A B : List (Nat × X)) :
    mergeList (e :: A) (f :: B) =
      if e.1 < f.1 then e :: mergeList A (f :: B)
      else if f.1 < e.1 then f :: mergeList (e :: A) B
      else (e.1, e.2 + f.2) :: mergeList A B := by
  rw [mergeList]

end MergeList

section MergeListSorted

variable {X : Type*} [Add X]

/-- The keys of `mergeList A B` are those of `A` and those of `B`. -/
theorem mem_keys_mergeList (A B : List (Nat × X)) (v : Nat) :
    v ∈ (mergeList A B).map (·.1) ↔ v ∈ A.map (·.1) ∨ v ∈ B.map (·.1) := by
  fun_induction mergeList A B with
  | case1 B => simp
  | case2 e A' => simp
  | case3 e A' f B' h ih =>
    simp only [List.map_cons, List.mem_cons] at ih ⊢
    rw [ih]; tauto
  | case4 e A' f B' h1 h2 ih =>
    simp only [List.map_cons, List.mem_cons] at ih ⊢
    rw [ih]; tauto
  | case5 e A' f B' h1 h2 ih =>
    have hef : e.1 = f.1 := by omega
    simp only [List.map_cons, List.mem_cons] at ih ⊢
    rw [ih, ← hef]; tauto

/-- The keys of `mergeList A B` depend only on the keys of `A` and of `B`: lists with the same keys
(and any values, in any type `Y` with `+`) merge to lists with the same keys. -/
theorem map_fst_mergeList {Y : Type*} [Add Y] (A B : List (Nat × X)) (A' B' : List (Nat × Y))
    (hA : A.map (·.1) = A'.map (·.1)) (hB : B.map (·.1) = B'.map (·.1)) :
    (mergeList A B).map (·.1) = (mergeList A' B').map (·.1) := by
  revert A' B' hA hB
  fun_induction mergeList A B with
  | case1 B =>
    intro A' B' hA hB
    obtain rfl : A' = [] := List.map_eq_nil_iff.1 hA.symm
    simp [hB]
  | case2 e A' =>
    intro A'' B'' hA hB
    obtain rfl : B'' = [] := List.map_eq_nil_iff.1 hB.symm
    simp [hA]
  | case3 e A' f B' h ih =>
    intro A'' B'' hA hB
    obtain ⟨e', A3, rfl⟩ : ∃ e' A3, A'' = e' :: A3 := by
      cases A'' with
      | nil => simp at hA
      | cons e' A3 => exact ⟨e', A3, rfl⟩
    obtain ⟨f', B3, rfl⟩ : ∃ f' B3, B'' = f' :: B3 := by
      cases B'' with
      | nil => simp at hB
      | cons f' B3 => exact ⟨f', B3, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hA hB
    have c1 : e'.1 < f'.1 := by rw [← hA.1, ← hB.1]; exact h
    rw [mergeList_cons_cons e' f']; simp only [c1, ite_true]
    simp only [List.map_cons]
    rw [hA.1, ih A3 (f' :: B3) hA.2 (by simp [hB])]
  | case4 e A' f B' h1 h2 ih =>
    intro A'' B'' hA hB
    obtain ⟨e', A3, rfl⟩ : ∃ e' A3, A'' = e' :: A3 := by
      cases A'' with
      | nil => simp at hA
      | cons e' A3 => exact ⟨e', A3, rfl⟩
    obtain ⟨f', B3, rfl⟩ : ∃ f' B3, B'' = f' :: B3 := by
      cases B'' with
      | nil => simp at hB
      | cons f' B3 => exact ⟨f', B3, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hA hB
    have c1 : ¬ e'.1 < f'.1 := by rw [← hA.1, ← hB.1]; omega
    have c2 : f'.1 < e'.1 := by rw [← hA.1, ← hB.1]; exact h2
    rw [mergeList_cons_cons e' f']; simp only [c1, c2, ite_false, ite_true]
    simp only [List.map_cons]
    rw [hB.1, ih (e' :: A3) B3 (by simp [hA]) hB.2]
  | case5 e A' f B' h1 h2 ih =>
    intro A'' B'' hA hB
    obtain ⟨e', A3, rfl⟩ : ∃ e' A3, A'' = e' :: A3 := by
      cases A'' with
      | nil => simp at hA
      | cons e' A3 => exact ⟨e', A3, rfl⟩
    obtain ⟨f', B3, rfl⟩ : ∃ f' B3, B'' = f' :: B3 := by
      cases B'' with
      | nil => simp at hB
      | cons f' B3 => exact ⟨f', B3, rfl⟩
    simp only [List.map_cons, List.cons.injEq] at hA hB
    have c1 : ¬ e'.1 < f'.1 := by rw [← hA.1, ← hB.1]; omega
    have c2 : ¬ f'.1 < e'.1 := by rw [← hA.1, ← hB.1]; omega
    rw [mergeList_cons_cons e' f']; simp only [c1, c2, ite_false]
    simp only [List.map_cons]
    rw [hA.1, ih A3 B3 hA.2 hB.2]

omit [Add X] in
/-- In a list with strictly increasing keys, a key has one value. -/
theorem snd_eq_of_mem_of_mem {L : List (Nat × X)} (hL : L.Pairwise (·.1 < ·.1)) {v : Nat} {x y : X}
    (hx : (v, x) ∈ L) (hy : (v, y) ∈ L) : x = y := by
  induction L with
  | nil => simp at hx
  | cons g L ih =>
    rw [List.pairwise_cons] at hL
    rcases List.mem_cons.1 hx with hx | hx <;> rcases List.mem_cons.1 hy with hy | hy
    · rw [← hx] at hy; exact (Prod.ext_iff.1 hy).2.symm
    · exact absurd (hL.1 _ hy) (by rw [← hx]; exact Nat.lt_irrefl _)
    · exact absurd (hL.1 _ hx) (by rw [← hy]; exact Nat.lt_irrefl _)
    · exact ih hL.2 hx hy

omit [Add X] in
/-- Every key of a list with strictly increasing keys `f :: B` is at least `f.1`. -/
private theorem le_of_mem_keys_cons {f : Nat × X} {B : List (Nat × X)}
    (hB : (f :: B).Pairwise (·.1 < ·.1)) {v : Nat} (hv : v ∈ (f :: B).map (·.1)) : f.1 ≤ v := by
  rw [List.pairwise_cons] at hB
  simp only [List.map_cons, List.mem_cons, List.mem_map] at hv
  rcases hv with rfl | ⟨g, hg, rfl⟩
  · exact Nat.le_refl _
  · exact Nat.le_of_lt (hB.1 g hg)

omit [Add X] in
/-- A key below the first key of `f :: B` (strictly increasing keys) is not a key of it. -/
private theorem not_mem_of_lt_head {f : Nat × X} {B : List (Nat × X)}
    (hB : (f :: B).Pairwise (·.1 < ·.1)) {v : Nat} (hv : v < f.1) (y : X) : (v, y) ∉ f :: B :=
  fun h => absurd (le_of_mem_keys_cons hB (List.mem_map_of_mem (f := (·.1)) h)) (by simpa using hv)

/-- If `A` and `B` have strictly increasing keys, so does `mergeList A B`. -/
theorem pairwise_mergeList (A B : List (Nat × X)) (hA : A.Pairwise (·.1 < ·.1))
    (hB : B.Pairwise (·.1 < ·.1)) : (mergeList A B).Pairwise (·.1 < ·.1) := by
  revert hA hB
  fun_induction mergeList A B with
  | case1 B => exact fun _ hB => hB
  | case2 e A' => exact fun hA _ => hA
  | case3 e A' f B' h ih =>
    intro hA hB
    refine List.pairwise_cons.2 ⟨fun g hg => ?_, ih (List.pairwise_cons.1 hA).2 hB⟩
    rcases (mem_keys_mergeList _ _ g.1).1 (List.mem_map_of_mem hg) with hk | hk
    · obtain ⟨g', hg', e'⟩ := List.mem_map.1 hk
      exact e' ▸ (List.pairwise_cons.1 hA).1 g' hg'
    · exact Nat.lt_of_lt_of_le h (le_of_mem_keys_cons hB hk)
  | case4 e A' f B' h1 h2 ih =>
    intro hA hB
    refine List.pairwise_cons.2 ⟨fun g hg => ?_, ih hA (List.pairwise_cons.1 hB).2⟩
    rcases (mem_keys_mergeList _ _ g.1).1 (List.mem_map_of_mem hg) with hk | hk
    · exact Nat.lt_of_lt_of_le h2 (le_of_mem_keys_cons hA hk)
    · obtain ⟨g', hg', e'⟩ := List.mem_map.1 hk
      exact e' ▸ (List.pairwise_cons.1 hB).1 g' hg'
  | case5 e A' f B' h1 h2 ih =>
    intro hA hB
    refine List.pairwise_cons.2 ⟨fun g hg => ?_, ih (List.pairwise_cons.1 hA).2
      (List.pairwise_cons.1 hB).2⟩
    rcases (mem_keys_mergeList _ _ g.1).1 (List.mem_map_of_mem hg) with hk | hk
    · obtain ⟨g', hg', e'⟩ := List.mem_map.1 hk
      exact e' ▸ (List.pairwise_cons.1 hA).1 g' hg'
    · obtain ⟨g', hg', e'⟩ := List.mem_map.1 hk
      have := (List.pairwise_cons.1 hB).1 g' hg'
      show e.1 < g.1
      omega

/-- The value of the entry `g` of the merge, from the values of its key in `A` and in `B`: the sum when
the key is on both sides, the one value when it is on one side. -/
def MergedValue (A B : List (Nat × X)) (g : Nat × X) : Prop :=
  (∀ x y, (g.1, x) ∈ A → (g.1, y) ∈ B → g.2 = x + y) ∧
  (∀ x, (g.1, x) ∈ A → (∀ y, (g.1, y) ∉ B) → g.2 = x) ∧
  (∀ y, (g.1, y) ∈ B → (∀ x, (g.1, x) ∉ A) → g.2 = y)

omit [Add X] in
private theorem mem_cons_self_mk (e : Nat × X) (A : List (Nat × X)) : (e.1, e.2) ∈ e :: A :=
  List.mem_cons_self

omit [Add X] in
private theorem mem_cons_iff_of_ne {e : Nat × X} {A : List (Nat × X)} {v : Nat} (hv : v ≠ e.1)
    (x : X) : (v, x) ∈ e :: A ↔ (v, x) ∈ A := by
  rw [List.mem_cons]
  constructor
  · rintro (h | h)
    · exact absurd (congrArg Prod.fst h) hv
    · exact h
  · exact Or.inr

private theorem mergedValue_cons_left {e : Nat × X} {A B : List (Nat × X)} {g : Nat × X}
    (hg : g.1 ≠ e.1) (h : MergedValue A B g) : MergedValue (e :: A) B g := by
  simp only [MergedValue, mem_cons_iff_of_ne hg] at h ⊢
  exact h

private theorem mergedValue_cons_right {f : Nat × X} {A B : List (Nat × X)} {g : Nat × X}
    (hg : g.1 ≠ f.1) (h : MergedValue A B g) : MergedValue A (f :: B) g := by
  simp only [MergedValue, mem_cons_iff_of_ne hg] at h ⊢
  exact h

/-- If `A` and `B` have strictly increasing keys, every entry of `mergeList A B` has the merged value of
its key (`MergedValue`). -/
theorem mergedValue_of_mem_mergeList (A B : List (Nat × X)) (hA : A.Pairwise (·.1 < ·.1))
    (hB : B.Pairwise (·.1 < ·.1)) (g : Nat × X) (hg : g ∈ mergeList A B) : MergedValue A B g := by
  revert hA hB g
  fun_induction mergeList A B with
  | case1 B =>
    intro _ hB g hg
    refine ⟨fun x y hx _ => by simp at hx, fun x hx _ => by simp at hx, fun y hy _ => ?_⟩
    exact snd_eq_of_mem_of_mem hB hg hy
  | case2 e A' =>
    intro hA _ g hg
    refine ⟨fun x y _ hy => by simp at hy, fun x hx _ => ?_, fun y hy _ => by simp at hy⟩
    exact snd_eq_of_mem_of_mem hA hg hx
  | case3 e A' f B' h ih =>
    intro hA hB g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · have hn := not_mem_of_lt_head hB h
      refine ⟨fun x y _ hy => absurd hy (hn y), fun x hx _ => ?_, fun y hy _ => absurd hy (hn y)⟩
      exact snd_eq_of_mem_of_mem hA (mem_cons_self_mk _ _) hx
    · have hlt : ∀ g' ∈ mergeList A' (f :: B'), e.1 < g'.1 := fun g' hg' => by
        rcases (mem_keys_mergeList _ _ g'.1).1 (List.mem_map_of_mem hg') with hk | hk
        · obtain ⟨g'', hg'', e'⟩ := List.mem_map.1 hk
          exact e' ▸ (List.pairwise_cons.1 hA).1 g'' hg''
        · exact Nat.lt_of_lt_of_le h (le_of_mem_keys_cons hB hk)
      exact mergedValue_cons_left (Nat.ne_of_gt (hlt g hg))
        (ih (List.pairwise_cons.1 hA).2 hB g hg)
  | case4 e A' f B' h1 h2 ih =>
    intro hA hB g hg
    rcases List.mem_cons.1 hg with rfl | hg
    · have hn := not_mem_of_lt_head hA h2
      refine ⟨fun x y hx _ => absurd hx (hn x), fun x hx _ => absurd hx (hn x), fun y hy _ => ?_⟩
      exact snd_eq_of_mem_of_mem hB (mem_cons_self_mk _ _) hy
    · have hlt : ∀ g' ∈ mergeList (e :: A') B', f.1 < g'.1 := fun g' hg' => by
        rcases (mem_keys_mergeList _ _ g'.1).1 (List.mem_map_of_mem hg') with hk | hk
        · exact Nat.lt_of_lt_of_le h2 (le_of_mem_keys_cons hA hk)
        · obtain ⟨g'', hg'', e'⟩ := List.mem_map.1 hk
          exact e' ▸ (List.pairwise_cons.1 hB).1 g'' hg''
      exact mergedValue_cons_right (Nat.ne_of_gt (hlt g hg))
        (ih hA (List.pairwise_cons.1 hB).2 g hg)
  | case5 e A' f B' h1 h2 ih =>
    intro hA hB g hg
    have hef : e.1 = f.1 := by omega
    rcases List.mem_cons.1 hg with rfl | hg
    · refine ⟨fun x y hx hy => ?_, fun x _ hn => absurd ?_ (hn f.2),
        fun y _ hn => absurd (mem_cons_self_mk e A') (hn e.2)⟩
      · have hfx : (e.1, f.2) ∈ f :: B' := by rw [hef]; exact mem_cons_self_mk f B'
        show e.2 + f.2 = x + y
        rw [snd_eq_of_mem_of_mem hA (mem_cons_self_mk e A') hx, snd_eq_of_mem_of_mem hB hfx hy]
      · show (e.1, f.2) ∈ f :: B'
        rw [hef]; exact mem_cons_self_mk f B'
    · have hlt : ∀ g' ∈ mergeList A' B', e.1 < g'.1 := fun g' hg' => by
        rcases (mem_keys_mergeList _ _ g'.1).1 (List.mem_map_of_mem hg') with hk | hk
        · obtain ⟨g'', hg'', e'⟩ := List.mem_map.1 hk
          exact e' ▸ (List.pairwise_cons.1 hA).1 g'' hg''
        · obtain ⟨g'', hg'', e'⟩ := List.mem_map.1 hk
          rw [hef]; exact e' ▸ (List.pairwise_cons.1 hB).1 g'' hg''
      exact mergedValue_cons_left (Nat.ne_of_gt (hlt g hg)) (mergedValue_cons_right
        (by rw [← hef]; exact Nat.ne_of_gt (hlt g hg))
        (ih (List.pairwise_cons.1 hA).2 (List.pairwise_cons.1 hB).2 g hg))

end MergeListSorted

variable {X : Type u} {Ks : Type} {K : Type} {nX : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX] [Add X] [Zero X] {n p q : Nat}

/-- The merged entry from the two searches: sum if found on both sides, the one entry if on one side,
`0` (which cannot occur at a union position) if on neither. -/
def mergeEntry (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) (rx : Option (Fin p))
    (ry : Option (Fin q)) : X :=
  match rx, ry with
  | some k, some l => xv[k] + yv[l]
  | some k, none => xv[k]
  | none, some l => yv[l]
  | none, none => 0

/-- The values of the merge, indexed by the union positions. -/
def mergeValues (a : IndexArray p) (b : IndexArray q)
    (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) :
    Tensor X (Fin (unionList a b).length) :=
  Tensor.ofFn fun u =>
    mergeEntry xv yv (a.findSorted 0 p (unionList a b)[u]) (b.findSorted 0 q (unionList a b)[u])

/-- `mergeEntry` is the sum of the entries found, given `v + 0 = v` and `0 + v = v`. -/
theorem mergeEntry_eq (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) (rx : Option (Fin p))
    (ry : Option (Fin q)) (h1 : ∀ w : X, w + 0 = w) (h2 : ∀ w : X, 0 + w = w) (h0 : (0 : X) + 0 = 0) :
    mergeEntry xv yv rx ry = Tensor.Internal.entry xv rx + Tensor.Internal.entry yv ry := by
  rcases rx with _ | k <;> rcases ry with _ | l
  · exact h0.symm
  · exact (h2 _).symm
  · exact (h1 _).symm
  · rfl

/-- At a position `v` of the union, the entry of the merged values is the sum of the entries of the
two vectors. -/
theorem entry_mergeValues (n : Nat) (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n)
    (xv : Tensor X (Fin p) (Ks := Ks) (K := K) (nX := nX) (nI := p))
    (yv : Tensor X (Fin q) (Ks := Ks) (K := K) (nX := nX) (nI := q)) (v : Nat)
    (hv : (∃ k : Fin p, a[k] = v) ∨ ∃ k : Fin q, b[k] = v) (h1 : ∀ w : X, w + 0 = w)
    (h2 : ∀ w : X, 0 + w = w) (h0 : (0 : X) + 0 = 0) :
    Tensor.Internal.entry (mergeValues a b xv yv) ((unionIndices n a b ha hb).findSorted 0 (unionList a b).length v) =
      Tensor.Internal.entry xv (a.findSorted 0 p v) + Tensor.Internal.entry yv (b.findSorted 0 q v) := by
  obtain ⟨u, hu⟩ := (exists_unionIndices_iff n a b ha hb v).2 hv
  have e := IndexArray.findSorted_getElem (sorted_unionIndices n a b ha hb) u (Nat.zero_le _) u.2
  rw [hu] at e
  have hl : (unionList a b)[u] = v := (getElem_unionIndices n a b ha hb u).symm.trans hu
  have hm : Tensor.Internal.entry (mergeValues a b xv yv) (some u) =
      mergeEntry xv yv (a.findSorted 0 p v) (b.findSorted 0 q v) := by
    show (mergeValues a b xv yv)[u] = _
    unfold mergeValues
    rw [Tensor.getElem_ofFn]
    simp only [hl]
  rw [e, hm, mergeEntry_eq xv yv _ _ h1 h2 h0]

/-- A tensor `a` equals `b + c` if it does so at the positions with `P`, and all three are `0` at the
others. -/
theorem eq_add_of_cases {I : Type v} {nI : Nat} [IndexType I nI] [HasDefaultFlatRepr K Ks] [RingOps K]
    [Star K] [TensorRingOps Ks K] [LawfulRingOps K] [LawfulTensorRingOps Ks K]
    [HasFlatRepr.LawfulAdd X Ks] (a b c : Tensor X I) (P : I → Prop)
    (hin : ∀ i, P i → a[i] = b[i] + c[i])
    (hout : ∀ i, ¬ P i → a[i] = 0 ∧ b[i] = 0 ∧ c[i] = 0) (h0 : (0 : X) + 0 = 0) :
    a = b + c :=
  Tensor.ext fun i => by
    rw [Tensor.getElem_add]
    by_cases hi : P i
    · exact hin i hi
    · obtain ⟨h1, h2, h3⟩ := hout i hi
      rw [h1, h2, h3, h0]

end SparseVector.Internal

end NumLean
