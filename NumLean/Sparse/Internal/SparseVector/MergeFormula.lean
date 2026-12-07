/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Storage.IndexArrayLemmas
public import Mathlib.Algebra.Group.PUnit

/-!
# `SparseVector.add`: the list model of the merge

The meaning of `SparseVector.add` (`NumLean/Sparse/SparseVector.lean`) and of `SparseVector.Pattern.union`, on
lists of (key, value) pairs, without `SparseVector`:

* `mergeList A B`: the two-pointer merge of two lists of (key, value), with the branch order of the merge kernel
  `mergeLoop` (`Internal/SparseVector/MergeKernels.lean`): the smaller key first, an equal key once with the sum of the
  two values (`X`'s `+`), and the leftover of either side last. No sortedness is assumed.
* For lists with strictly increasing keys: the keys of `mergeList A B` are strictly increasing
  (`pairwise_mergeList`), they are the keys of `A` and of `B` (`mem_keys_mergeList`), they do not depend on the
  values (`map_fst_mergeList`), and the value of each entry is the sum of the values of its key on both sides, or
  the one value of a key on one side (`mergedValue_of_mem_mergeList`, `MergedValue`).
* `entries a v`: the (key, value) list of an index array `a` with the values `v`. `unionKeys a b` is the list of
  the keys of the merge of the entries of `a` and `b` without values (`Unit`): the positions of `Pattern.union`.
  `map_fst_mergeList_entries`: with any values the keys of the merge are `unionKeys a b`.
* `sorted_bounded_of_entries_eq_mergeList`: an index array whose entries are the merge of the entries of two
  sorted arrays bounded by `n` is sorted and bounded by `n`; the pattern of the result of the merge kernel is
  proved by it (`Internal/SparseVector/MergeDispatch.lean`).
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

section Entries

variable {X : Type*} {p q m n : Nat}

/-- The entries of the index array `a` with the values `v`, in order: entry `k` is `(a[k], v k)`. It is
`List.ofFn` (`entries_eq_ofFn`) written as its body `Fin.foldr` and `@[inline]`, so that a caller specialises the
loop to its `v` (core's `List.ofFn` is not `@[inline]`, and a call of it is passed a closure). -/
@[inline] def entries (a : IndexArray p) (v : Fin p → X) : List (Nat × X) :=
  Fin.foldr p (fun k acc => (a[k], v k) :: acc) []

theorem entries_eq_ofFn (a : IndexArray p) (v : Fin p → X) :
    entries a v = List.ofFn fun k => (a[k], v k) :=
  rfl

@[simp] theorem length_entries (a : IndexArray p) (v : Fin p → X) : (entries a v).length = p := by
  simp [entries_eq_ofFn]

theorem getElem_entries (a : IndexArray p) (v : Fin p → X) (k : Fin p) :
    (entries a v)[k.1]'(by simp) = (a[k], v k) := by
  simp [entries_eq_ofFn]

@[simp] theorem map_fst_entries (a : IndexArray p) (v : Fin p → X) :
    (entries a v).map (·.1) = a.toList := by
  simp [entries_eq_ofFn, IndexArray.toList, List.map_ofFn, Function.comp_def]

theorem mem_entries {a : IndexArray p} {v : Fin p → X} {w : Nat} {x : X} :
    (w, x) ∈ entries a v ↔ ∃ k : Fin p, a[k] = w ∧ v k = x := by
  simp [entries_eq_ofFn, List.mem_ofFn, Prod.ext_iff]

/-- The entries of a sorted array have strictly increasing keys. -/
theorem pairwise_entries (a : IndexArray p) (v : Fin p → X) (h : a.Sorted 0 p) :
    (entries a v).Pairwise (·.1 < ·.1) :=
  entries_eq_ofFn a v ▸ List.pairwise_ofFn.2 fun i j hij => h i j (Nat.zero_le _) hij j.2

/-- The keys of the merge of the entries of `a` and of `b`, without values: the positions of `a` and of `b`,
in increasing order and each once when `a` and `b` are sorted. -/
def unionKeys (a : IndexArray p) (b : IndexArray q) : List Nat :=
  (mergeList (entries a fun _ => ()) (entries b fun _ => ())).map (·.1)

theorem mem_unionKeys {a : IndexArray p} {b : IndexArray q} {v : Nat} :
    v ∈ unionKeys a b ↔ (∃ k : Fin p, a[k] = v) ∨ ∃ k : Fin q, b[k] = v := by
  rw [unionKeys, mem_keys_mergeList, map_fst_entries, map_fst_entries, IndexArray.Lemmas.mem_toList,
    IndexArray.Lemmas.mem_toList]

theorem pairwise_unionKeys {a : IndexArray p} {b : IndexArray q} (ha : a.Sorted 0 p)
    (hb : b.Sorted 0 q) : (unionKeys a b).Pairwise (· < ·) :=
  List.pairwise_map.2 (pairwise_mergeList _ _ (pairwise_entries a _ ha) (pairwise_entries b _ hb))

theorem lt_of_mem_unionKeys {a : IndexArray p} {b : IndexArray q} (ha : a.Bounded n)
    (hb : b.Bounded n) {v : Nat} (hv : v ∈ unionKeys a b) : v < n := by
  rcases mem_unionKeys.1 hv with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · exact ha k
  · exact hb k

/-- The union keys of `a` and `b`, bounded by `n`, as an `IndexArray` (the storage is chosen from the bound
`n`): the indices of `SparseVector.Pattern.unionImpl`. -/
def unionIndices (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n) (hb : b.Bounded n) :
    IndexArray (unionKeys a b).length :=
  let arr := (unionKeys a b).toArray
  IndexArray.ofFn n (fun j => arr[j.1]'(by simp [arr]))
    (fun j => lt_of_mem_unionKeys ha hb
      (by simp only [arr, List.getElem_toArray]; exact List.getElem_mem j.2))

/-- Entry `k` of `unionIndices` is entry `k` of `unionKeys`. -/
theorem getElem_unionIndices (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) (k : Fin (unionKeys a b).length) :
    (unionIndices a b ha hb)[k] = (unionKeys a b)[k.1]'k.2 :=
  (IndexArray.Lemmas.getElem_ofFn ..).trans (List.getElem_toArray _)

theorem sorted_unionIndices (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) (hsa : a.Sorted 0 p) (hsb : b.Sorted 0 q) :
    (unionIndices a b ha hb).Sorted 0 (unionKeys a b).length := fun i j _ hij _ => by
  rw [getElem_unionIndices, getElem_unionIndices]
  exact List.pairwise_iff_getElem.1 (pairwise_unionKeys hsa hsb) i j i.2 j.2 hij

theorem bounded_unionIndices (a : IndexArray p) (b : IndexArray q) (ha : a.Bounded n)
    (hb : b.Bounded n) : (unionIndices a b ha hb).Bounded n := fun j => by
  rw [getElem_unionIndices]
  exact lt_of_mem_unionKeys ha hb (List.getElem_mem j.2)

/-- With any values, the keys of the merge of the entries of `a` and `b` are `unionKeys a b`. -/
theorem map_fst_mergeList_entries [Add X] (a : IndexArray p) (b : IndexArray q) (v : Fin p → X)
    (w : Fin q → X) : (mergeList (entries a v) (entries b w)).map (·.1) = unionKeys a b :=
  map_fst_mergeList _ _ _ _ (by rw [map_fst_entries, map_fst_entries])
    (by rw [map_fst_entries, map_fst_entries])

/-- An index array `c` whose entries (with values `w`) are the merge of the entries of the sorted arrays `a`
and `b` bounded by `n` is sorted and bounded by `n`. -/
theorem sorted_bounded_of_entries_eq_mergeList [Add X] {a : IndexArray p} {b : IndexArray q}
    {c : IndexArray m} {u : Fin p → X} {v : Fin q → X} {w : Fin m → X}
    (h : entries c w = mergeList (entries a u) (entries b v)) (hsa : a.Sorted 0 p)
    (hsb : b.Sorted 0 q) (hba : a.Bounded n) (hbb : b.Bounded n) : c.Sorted 0 m ∧ c.Bounded n := by
  have hkeys : c.toList = unionKeys a b := by
    rw [← map_fst_entries c w, h, map_fst_mergeList_entries]
  refine ⟨fun i j _ hij _ => ?_, fun j => ?_⟩
  · have hp := pairwise_unionKeys hsa hsb
    rw [← hkeys] at hp
    simpa using List.pairwise_iff_getElem.1 hp i j (by simp) (by simp) hij
  · exact lt_of_mem_unionKeys hba hbb (hkeys ▸ (IndexArray.Lemmas.mem_toList c _).2 ⟨j, rfl⟩)

end Entries

end SparseVector.Internal

end NumLean
