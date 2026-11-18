module

public import NumLean.Sparse.Internal.SparseVector.Merge
public import NumLean.Storage.Internal.IndexArray.Dispatch
public import NumLean.Sparse.Internal.SparseVector.Add

/-!
# The merge loop of `SparseVector.add`: its specification

`mergeLoop` (`Internal/SparseVector/Merge.lean`) is a two-pointer pass over two stores of keys and their
flat values. This file states what it computes, on the stores, the flat data and `Nat` keys, without
`SparseVector`:

* `get_pushBlock`: the law of `pushBlock`, component by component. The components of `out` are kept and
  component `size out + c` is `src[off + c]`. At the width `nX`, `get_pushBlock_flat_lt` and
  `get_pushBlock_flat_size` read it by blocks (`HasFlatRepr.get`): earlier blocks are unchanged and the
  new block is the block of `src` at `off`.
* `mergeList`: the merge of two lists of (key, value), with the branch order of `mergeLoop`. The smaller key
  comes first, an equal key once with the sum of the two values (`X`'s `+`), and the leftover of either side
  comes last. No sortedness is assumed.
* `entryList s v hv`: the (key, value) list of a store `s` and its flat values `v`. Entry `j` is the key
  `(wrap s rfl).get j` (which is `toNat (uget s j)`, `toNat_uget`) and the block `j` of `v`.
* `entryList_mergeLoop`: the simulation. The entries of the result of `mergeLoop … i j idx vals` are those
  of `idx`/`vals` followed by `mergeList (A.drop i) (B.drop j)`, where `A` and `B` are the entry lists of the
  two inputs. It holds when `cast` into the output entry type `κ` is exact on the keys of both inputs
  (`hκ`, for keys below `nI`) and when every pushed position fits a `USize` (`hU`): `IndexInteger` reads
  a store only at `USize` positions, and the logic has no bound on the size of a store.

For inputs with strictly increasing keys (sorted arrays):

* `pairwise_mergeList`, `mem_keys_mergeList`, `mergedValue_of_mem_mergeList`: the keys of `mergeList A B` are
  strictly increasing, they are the keys of `A` and of `B`, and the value of each entry is the sum of the
  values of its key on both sides, or the one value of a key on one side (`MergedValue`).
* `map_fst_mergeList_entryList`, `snd_mem_mergeList_entryList`: through the links to `a`, `b`, the keys of the
  merge of the entries are `unionList a b` and the value of an entry is `mergeEntry` of the positions of its
  key in `a` and `b`, as in `mergeValues`.
* `mergeKernel_spec`: a result `c` of `mergeKernel` is the merge (`MergesTo`): `c.nnz` is the length of the
  union, entry `j` of the indices is entry `j` of the union, and block `j` of the values is entry `j` of
  `mergeValues`. Exact for every `X`: one-sided values are copies and two-sided values are `X`'s `+`.
  `getElem_of_mergesTo` and `sorted_bounded_of_mergesTo` read the indices as the array
  `Quot.mk _ c.indices`, sorted and bounded by `nI`.
-/

@[expose] public section

namespace NumLean

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

universe u v

section PushBlock

variable {Ks : Type u} {K : Type v} [ArrayType Ks K]

private theorem get_pushBlock_loop (src : Ks) (off w : USize)
    (hsrc : off.toNat + w.toNat ≤ ArrayType.size src) (hv : ArrayType.size src < USize.size)
    (m k : Nat) (d : Nat) :
    ∀ (c : USize) (hc : c.toNat ≤ w.toNat) (out : Ks) (hout : ArrayType.size out = m + c.toNat)
      (hk : k < m + w.toNat), w.toNat - c.toNat = d →
      ArrayType.get (pushBlock.loop src off w hsrc hv m c hc out hout).1 k
          (by rw [(pushBlock.loop src off w hsrc hv m c hc out hout).2]; exact hk) =
        if h : k < m + c.toNat then ArrayType.get out k (by omega)
        else ArrayType.get src (off.toNat + (k - m)) (by omega) := by
  induction d with
  | zero =>
    intro c hc out hout hk hd
    have hcw : ¬ c < w := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    have hl : (pushBlock.loop src off w hsrc hv m c hc out hout).1 = out := by
      rw [pushBlock.loop, dite_eq_right hcw]
    rw [ArrayType.get_of_eq hl _ _ (by omega), dite_eq_left (by omega)]
  | succ d ih =>
    intro c hc out hout hk hd
    have hcw : c < w := USize.lt_iff_toNat_lt.mpr (by omega)
    have hc' := USize.lt_iff_toNat_lt.mp hcw
    have e : (off + c).toNat = off.toNat + c.toNat := USize.toNat_add_of_lt_size (by omega)
    have e1 := USize.toNat_add_one_of_lt hcw
    have hl : (pushBlock.loop src off w hsrc hv m c hc out hout).1 =
        (pushBlock.loop src off w hsrc hv m (c + 1) (by omega)
          (ArrayType.push out (ArrayType.uget src (off + c) (by omega)))
          (by rw [ArrayType.size_push, hout, e1]; omega)).1 := by
      rw [pushBlock.loop, dite_eq_left hcw]
    rw [ArrayType.get_of_eq hl _ _ (by
      rw [(pushBlock.loop src off w hsrc hv m _ _ _ _).2]; exact hk)]
    rw [ih (c + 1) _ _ _ hk (by omega)]
    by_cases hk1 : k < m + c.toNat
    · rw [dite_eq_left (by omega), dite_eq_left hk1, ArrayType.get_push_lt _ _ (by omega)]
    · rw [dite_eq_right hk1]
      by_cases hk2 : k = m + c.toNat
      · rw [dite_eq_left (by omega), ArrayType.get_push, dite_eq_right (by omega),
          ArrayType.uget_eq]
        exact ArrayType.get_congr _ (by omega) _ _
      · rw [dite_eq_right (by omega)]

/-- **The law of `pushBlock`.** The components of `out` are kept, and component `size out + c` (`c < w`)
of the result is component `off + c` of `src`. -/
theorem get_pushBlock (src : Ks) (off w : USize) (hsrc : off.toNat + w.toNat ≤ ArrayType.size src)
    (hv : ArrayType.size src < USize.size) (out : Ks) (k : Nat)
    (hk : k < ArrayType.size (pushBlock src off w hsrc hv out).1) :
    ArrayType.get (pushBlock src off w hsrc hv out).1 k hk =
      if h : k < ArrayType.size out then ArrayType.get out k h
      else ArrayType.get src (off.toNat + (k - ArrayType.size out))
        (by rw [(pushBlock src off w hsrc hv out).2] at hk; omega) := by
  have hk' : k < ArrayType.size out + w.toNat := by
    rw [(pushBlock src off w hsrc hv out).2] at hk; exact hk
  refine (get_pushBlock_loop src off w hsrc hv (ArrayType.size out) k _ 0 (by simp) out (by simp)
    hk' rfl).trans ?_
  simp only [USize.toNat_zero, Nat.add_zero]

variable {X : Type*} {nX : Nat} [HasFlatRepr X Ks nX]

/-- At the width `nX`, the blocks of `out` are kept by `pushBlock`. -/
theorem get_pushBlock_flat_lt (src : Ks) (off w : USize)
    (hsrc : off.toNat + w.toNat ≤ ArrayType.size src) (hv : ArrayType.size src < USize.size)
    (out : Ks) (o : Nat) (ho : o + nX ≤ ArrayType.size out)
    (ho' : o + nX ≤ ArrayType.size (pushBlock src off w hsrc hv out).1) :
    HasFlatRepr.get (X := X) (pushBlock src off w hsrc hv out).1 o ho' =
      HasFlatRepr.get (X := X) out o ho := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [HasFlatRepr.getComp_get_eq_array_get, HasFlatRepr.getComp_get_eq_array_get, get_pushBlock,
    dite_eq_left (by omega)]

/-- At the width `w = nX`, the block that `pushBlock` appends is the block of `src` at `off`. -/
theorem get_pushBlock_flat_size (src : Ks) (off w : USize) (hw : w.toNat = nX)
    (hsrc : off.toNat + w.toNat ≤ ArrayType.size src) (hv : ArrayType.size src < USize.size)
    (out : Ks) (ho : ArrayType.size out + nX ≤ ArrayType.size (pushBlock src off w hsrc hv out).1) :
    HasFlatRepr.get (X := X) (pushBlock src off w hsrc hv out).1 (ArrayType.size out) ho =
      HasFlatRepr.get (X := X) src off.toNat (by omega) := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro c hc
  rw [HasFlatRepr.getComp_get_eq_array_get, HasFlatRepr.getComp_get_eq_array_get, get_pushBlock,
    dite_eq_right (by omega)]
  exact ArrayType.get_congr _ (by omega) _ _

end PushBlock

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

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {nX : Nat} [HasFlatRepr X Ks nX]
  {ι : Type} [IndexInteger ι]

/-- The entries of the store `s` with the flat values `v`, in order: entry `j` is the key
`(wrap s rfl).get j` (the value `toNat (uget s j)` of the entry read at `j`, `toNat_uget`) and the block
`j` of `v`. -/
def entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) : List (Nat × X) :=
  List.ofFn fun k : Fin (size s) =>
    ((wrap s rfl).get k,
      HasFlatRepr.get (X := X) v (k.1 * nX) (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ k.2))

@[simp] theorem length_entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) :
    (entryList (X := X) s v hv).length = size s := by
  simp [entryList]

/-- A store without entries has no entries. -/
theorem entryList_of_size_eq_zero (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX)
    (h : size s = 0) : entryList (X := X) s v hv = [] :=
  List.eq_nil_of_length_eq_zero (by simp [h])

/-- From the position `i < size s` on, the entries are entry `i` followed by those from `i + 1` on. -/
theorem drop_entryList (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) (i : Nat)
    (hi : i < size s) :
    (entryList (X := X) s v hv).drop i =
      ((wrap s rfl).get ⟨i, hi⟩,
        HasFlatRepr.get (X := X) v (i * nX) (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ hi)) ::
        (entryList (X := X) s v hv).drop (i + 1) := by
  rw [List.drop_eq_getElem_cons (by simpa using hi)]
  simp [entryList]

/-- From the position `size s` on, there are no entries. -/
theorem drop_entryList_of_le (s : Store ι) (v : Ks) (hv : ArrayType.size v = size s * nX) (i : Nat)
    (hi : size s ≤ i) : (entryList (X := X) s v hv).drop i = [] :=
  List.drop_eq_nil_of_le (by simpa using hi)

/-- Pushing the key `y` onto `idx` and a block onto the values, which keeps the old blocks and has
`e` as the new block, appends `(toNat y, e)` to the entries. -/
theorem entryList_push (idx : Store ι) (vals : Ks) (hv : ArrayType.size vals = size idx * nX) (y : ι)
    (vals' : Ks) (hv' : ArrayType.size vals' = size (push idx y) * nX) (hU : size idx < USize.size)
    (hold : ∀ (o : Nat) (ho : o + nX ≤ ArrayType.size vals) (ho' : o + nX ≤ ArrayType.size vals'),
      HasFlatRepr.get (X := X) vals' o ho' = HasFlatRepr.get (X := X) vals o ho)
    (e : X) (hnew : ∀ ho : ArrayType.size vals + nX ≤ ArrayType.size vals',
      HasFlatRepr.get (X := X) vals' (ArrayType.size vals) ho = e) :
    entryList (X := X) (push idx y) vals' hv' = entryList (X := X) idx vals hv ++ [(toNat y, e)] := by
  have hs := size_push idx y
  apply List.ext_getElem
  · simp [hs]
  · intro j hj1 hj2
    simp only [length_entryList] at hj1
    rw [List.getElem_append]
    simp only [entryList, List.getElem_ofFn, List.length_ofFn]
    split
    · rename_i hj
      rw [get_wrap_push_lt idx y j hj1 hj (by omega),
        hold _ (by rw [hv]; exact Nat.mul_add_le_mul_of_lt _ hj)]
    · rename_i hj
      have hj' : j = size idx := by omega
      simp only [hj', Nat.sub_self, List.getElem_cons_zero]
      rw [get_wrap_push_size idx y (size idx) (by omega) rfl hU, ← hnew (by rw [hv', hv, hs]; grind)]
      congr 2
      exact hv.symm

end Entries

section Loop

variable {Ks : Type u} {K : Type v} [ArrayType Ks K] {X : Type*} {nX : Nat}
  [HasFlatRepr X Ks nX] [Add X] {ι ι' κ : Type} [IndexInteger ι] [IndexInteger ι'] [IndexInteger κ]

/-- `cast` into `κ` keeps the value of an entry below `nI`, when `κ` represents the values below `nI`
(through `ofNatUSize`, as `cast` converts). -/
theorem toNat_cast_of_lt {nI : Nat} (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (x : ι)
    (hx : toNat x < nI) : toNat (IndexInteger.cast x : κ) = toNat x := by
  unfold IndexInteger.cast
  rw [toUSize_eq]
  exact hκ _ hx

/-- The entries of a result of the loop. -/
private def entriesOf (r : { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX }) :
    List (Nat × X) :=
  entryList (X := X) r.1.1 r.1.2 r.2

private theorem mergeLoop_sim (sa : Store ι) (sb : Store ι') (xv yv : Ks) (na nb : USize)
    (hna : na.toNat = size sa) (hnb : nb.toNat = size sb)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX)
    (hfit : MergeFits nX (size sa) (size sb))
    (hca : ∀ (k : USize) (hk : k.toNat < size sa),
      toNat (IndexInteger.cast (uget sa k hk) : κ) = toNat (uget sa k hk))
    (hcb : ∀ (k : USize) (hk : k.toNat < size sb),
      toNat (IndexInteger.cast (uget sb k hk) : κ) = toNat (uget sb k hk)) (d : Nat) :
    ∀ (i j : USize) (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX),
      (na.toNat - i.toNat) + (nb.toNat - j.toNat) ≤ d →
      size idx + (na.toNat - i.toNat) + (nb.toNat - j.toNat) < USize.size →
      entriesOf (X := X)
          (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv) =
        entryList (X := X) idx vals hv ++
          mergeList ((entryList (X := X) sa xv hxv).drop i.toNat)
            ((entryList (X := X) sb yv hyv).drop j.toNat) := by
  induction d with
  | zero =>
    intro i j idx vals hv hd hU
    have hi : ¬ i < na := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    have hj : ¬ j < nb := fun h => by have := USize.lt_iff_toNat_lt.mp h; omega
    rw [mergeLoop]
    simp only [hi, hj, ↓reduceDIte]
    rw [drop_entryList_of_le _ _ _ _ (by omega), drop_entryList_of_le _ _ _ _ (by omega)]
    simp [entriesOf]
  | succ d ih =>
    intro i j idx vals hv hd hU
    have hw : nX.toUSize.toNat = nX := USize.toNat_toUSize_of_lt nX hfit.1
    rw [mergeLoop]
    by_cases hi : i < na
    · have hi' : i.toNat < size sa := hna ▸ USize.lt_iff_toNat_lt.mp hi
      have hi1 := USize.toNat_add_one_of_lt hi
      have ox : (i * nX.toUSize).toNat = i.toNat * nX ∧ i.toNat * nX + nX ≤ size sa * nX := by
        have h := USize.toNat_mul_toUSize_block i nX (size sa) hi' hfit.2.2.2.1; omega
      have ka : toNat (IndexInteger.cast (uget sa i hi') : κ) = (wrap sa rfl).get ⟨i.toNat, hi'⟩ :=
        (hca i hi').trans (toNat_uget sa i hi')
      have hA := drop_entryList (X := X) sa xv hxv i.toNat hi'
      rw [dite_eq_left hi]
      dsimp only
      by_cases hj : j < nb
      · have hj' : j.toNat < size sb := hnb ▸ USize.lt_iff_toNat_lt.mp hj
        have hj1 := USize.toNat_add_one_of_lt hj
        have oy : (j * nX.toUSize).toNat = j.toNat * nX ∧ j.toNat * nX + nX ≤ size sb * nX := by
          have h := USize.toNat_mul_toUSize_block j nX (size sb) hj' hfit.2.2.2.2; omega
        have kb : toNat (IndexInteger.cast (uget sb j hj') : κ) =
            (wrap sb rfl).get ⟨j.toNat, hj'⟩ :=
          (hcb j hj').trans (toNat_uget sb j hj')
        have hB := drop_entryList (X := X) sb yv hyv j.toNat hj'
        rw [dite_eq_left hj]
        split
        · -- the key of `sa` is smaller
          rename_i hab
          rw [lt_iff_toNat_lt, ka, kb] at hab
          rw [ih (i + 1) j _ _ _ (by omega) (by rw [size_push]; omega),
            entryList_push idx vals hv _ _ _ (by omega)
              (fun o ho ho' => get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
              (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2))
              (fun ho => by
                rw [get_pushBlock_flat_size _ _ _ hw]
                congr 1
                exact ox.1),
            List.append_assoc, hi1, hA, hB, mergeList_cons_cons, ite_eq_left hab, ka]
          rfl
        · split
          · -- the key of `sb` is smaller
            rename_i hab hba
            rw [lt_iff_toNat_lt, ka, kb] at hba
            rw [ih i (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
              entryList_push idx vals hv _ _ _ (by omega)
                (fun o ho ho' => get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
                (HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
                (fun ho => by
                  rw [get_pushBlock_flat_size _ _ _ hw]
                  congr 1
                  exact oy.1),
              List.append_assoc, hj1, hA, hB, mergeList_cons_cons, ite_eq_right (by omega),
              ite_eq_left hba, kb]
            rfl
          · -- equal keys
            rename_i hab hba
            rw [lt_iff_toNat_lt, ka, kb] at hab hba
            rw [ih (i + 1) (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
              entryList_push idx vals hv _ _ _ (by omega)
                (fun o ho ho' => HasFlatRepr.get_push_lt _ _ _ ho)
                (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2) +
                  HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
                (fun ho => HasFlatRepr.get_push_eq _ _),
              List.append_assoc, hi1, hj1, hA, hB, mergeList_cons_cons, ite_eq_right hab,
              ite_eq_right hba, ka]
            rfl
      · -- `sb` is exhausted
        rw [dite_eq_right hj]
        have hB := drop_entryList_of_le (X := X) sb yv hyv j.toNat
          (by have := USize.lt_iff_toNat_lt.not.mp hj; omega)
        rw [ih (i + 1) j _ _ _ (by omega) (by rw [size_push]; omega),
          entryList_push idx vals hv _ _ _ (by omega)
            (fun o ho ho' => get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
            (HasFlatRepr.get (X := X) xv (i.toNat * nX) (by rw [hxv]; exact ox.2))
            (fun ho => by
              rw [get_pushBlock_flat_size _ _ _ hw]
              congr 1
              exact ox.1),
          List.append_assoc, hi1, hA, hB, mergeList_nil_right, mergeList_nil_right, ka]
        rfl
    · -- `sa` is exhausted
      have hA := drop_entryList_of_le (X := X) sa xv hxv i.toNat
        (by have := USize.lt_iff_toNat_lt.not.mp hi; omega)
      rw [dite_eq_right hi]
      by_cases hj : ¬ j < nb
      · rw [dite_eq_right hj, hA, drop_entryList_of_le _ _ _ _
          (by have := USize.lt_iff_toNat_lt.not.mp hj; omega)]
        simp [entriesOf]
      rw [not_not] at hj
      have hj' : j.toNat < size sb := hnb ▸ USize.lt_iff_toNat_lt.mp hj
      have hj1 := USize.toNat_add_one_of_lt hj
      have oy : (j * nX.toUSize).toNat = j.toNat * nX ∧ j.toNat * nX + nX ≤ size sb * nX := by
        have h := USize.toNat_mul_toUSize_block j nX (size sb) hj' hfit.2.2.2.2; omega
      have kb : toNat (IndexInteger.cast (uget sb j hj') : κ) = (wrap sb rfl).get ⟨j.toNat, hj'⟩ :=
        (hcb j hj').trans (toNat_uget sb j hj')
      have hB := drop_entryList (X := X) sb yv hyv j.toNat hj'
      rw [dite_eq_left hj]
      dsimp only
      rw [ih i (j + 1) _ _ _ (by omega) (by rw [size_push]; omega),
        entryList_push idx vals hv _ _ _ (by omega)
          (fun o ho ho' => get_pushBlock_flat_lt _ _ _ _ _ _ o ho ho')
          (HasFlatRepr.get (X := X) yv (j.toNat * nX) (by rw [hyv]; exact oy.2))
          (fun ho => by
            rw [get_pushBlock_flat_size _ _ _ hw]
            congr 1
            exact oy.1),
        List.append_assoc, hj1, hA, hB, mergeList_nil_left, mergeList_nil_left, kb]
      rfl

/-- **The merge loop.** The entries of a result of `mergeLoop … i j idx vals` are those of `idx`/`vals`
followed by the merge `mergeList` of the entries of the inputs from the positions `i` and `j` on.

`hκ`: `κ` represents the keys below `nI`, so that `cast` keeps the keys of both inputs (`hba`, `hbb`).
It is `toNat_ofNatUSize_uint32` at `UInt32` when `nI ≤ 2 ^ 31`, `toNat_ofNatUSize_uint64_of_le` at
`UInt64` when `nI ≤ USize.size` and `toNat_ofNatUSize_nat` at `Nat`. `hU`: every position that the loop
pushes fits a `USize`. No sortedness is needed. -/
theorem entryList_mergeLoop {nI : Nat} (sa : Store ι) (sb : Store ι') (xv yv : Ks) (na nb : USize)
    (hna : na.toNat = size sa) (hnb : nb.toNat = size sb)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX)
    (hfit : MergeFits nX (size sa) (size sb))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (hba : ∀ (k : USize) (hk : k.toNat < size sa), toNat (uget sa k hk) < nI)
    (hbb : ∀ (k : USize) (hk : k.toNat < size sb), toNat (uget sb k hk) < nI)
    (i j : USize) (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX)
    (hU : size idx + (size sa - i.toNat) + (size sb - j.toNat) < USize.size) :
    entryList (X := X)
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv).1.1
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv).1.2
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit i j idx vals hv).2 =
      entryList (X := X) idx vals hv ++
        mergeList ((entryList (X := X) sa xv hxv).drop i.toNat)
          ((entryList (X := X) sb yv hyv).drop j.toNat) :=
  mergeLoop_sim sa sb xv yv na nb hna hnb hxv hyv hfit
    (fun k hk => toNat_cast_of_lt hκ _ (hba k hk)) (fun k hk => toNat_cast_of_lt hκ _ (hbb k hk))
    _ i j idx vals hv (Nat.le_refl _) (by rw [hna, hnb]; exact hU)

/-- **The whole merge loop.** From the positions `0, 0` and an empty output, the entries of the result of
`mergeLoop` are the merge `mergeList A B` of the entries `A`, `B` of the two inputs, when `κ` represents the
keys (`hκ`, `hba`, `hbb`) and the `size sa + size sb` pushed positions fit a `USize`. -/
theorem entryList_mergeLoop_zero {nI : Nat} (sa : Store ι) (sb : Store ι') (xv yv : Ks)
    (na nb : USize) (hna : na.toNat = size sa) (hnb : nb.toNat = size sb)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX)
    (hfit : MergeFits nX (size sa) (size sb))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (hba : ∀ (k : USize) (hk : k.toNat < size sa), toNat (uget sa k hk) < nI)
    (hbb : ∀ (k : USize) (hk : k.toNat < size sb), toNat (uget sb k hk) < nI)
    (idx : Store κ) (vals : Ks) (hv : ArrayType.size vals = size idx * nX) (h0 : size idx = 0)
    (hU : size sa + size sb < USize.size) :
    entryList (X := X)
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit 0 0 idx vals hv).1.1
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit 0 0 idx vals hv).1.2
        (mergeLoop (X := X) sa sb xv yv na nb hna hnb hxv hyv hfit 0 0 idx vals hv).2 =
      mergeList (entryList (X := X) sa xv hxv) (entryList (X := X) sb yv hyv) := by
  rw [entryList_mergeLoop sa sb xv yv na nb hna hnb hxv hyv hfit hκ hba hbb 0 0 idx vals hv
    (by simp only [h0, USize.toNat_zero, Nat.sub_zero, Nat.zero_add]; exact hU),
    entryList_of_size_eq_zero idx vals hv h0]
  simp

end Loop

section Kernel

variable {Ks : Type} {K : Type} [ArrayType Ks K] {X : Type u} {nX : Nat} [HasDefaultFlatRepr X Ks]
  [HasFlatRepr X Ks nX] {ι ι' κ : Type} [IndexInteger ι] [IndexInteger ι'] [IndexInteger κ]
  {p q nI : Nat}

omit [HasDefaultFlatRepr X Ks] in
/-- Through the link `hla`, the keys of the entries of `sa` are the entries of `a`. -/
theorem map_fst_entryList {a : IndexArray p} (sa : Store ι) (ha : size sa = p)
    (hla : Quot.mk _ (wrap sa ha) = a) (xv : Ks) (hxv : ArrayType.size xv = size sa * nX) :
    (entryList (X := X) sa xv hxv).map (·.1) = a.toList := by
  subst ha
  simp only [entryList, List.map_ofFn, IndexArray.toList]
  congr 1
  funext k
  exact get_wrap_eq_entry hla k

/-- Through the link `hla`, `(v, x)` is an entry of `sa` with the values `xv` exactly when `v` is the entry
`k` of `a` and `x` the entry `k` of the value tensor. -/
theorem mem_entryList_iff {a : IndexArray p} (sa : Store ι) (ha : size sa = p)
    (hla : Quot.mk _ (wrap sa ha) = a) (xv : Ks) (hxv : ArrayType.size xv = p * nX)
    (hxv' : ArrayType.size xv = size sa * nX) (v : Nat) (x : X) :
    (v, x) ∈ entryList (X := X) sa xv hxv' ↔
      ∃ k : Fin p, a[k] = v ∧ (⟨xv, hxv⟩ : Tensor X (Fin p))[k] = x := by
  subst ha
  simp only [entryList, List.mem_ofFn, Prod.mk.injEq]
  constructor
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, (get_wrap_eq_entry hla k).symm.trans hk, hx⟩
  · rintro ⟨k, hk, hx⟩
    exact ⟨k, (get_wrap_eq_entry hla k).trans hk, hx⟩

omit [HasDefaultFlatRepr X Ks] in
/-- Through the link `hla`, the keys of the entries of `sa` are strictly increasing when `a` is sorted. -/
theorem pairwise_entryList {a : IndexArray p} (sa : Store ι) (ha : size sa = p)
    (hla : Quot.mk _ (wrap sa ha) = a) (hsa : a.Sorted 0 p) (xv : Ks)
    (hxv : ArrayType.size xv = size sa * nX) :
    (entryList (X := X) sa xv hxv).Pairwise (·.1 < ·.1) := by
  subst ha
  refine List.pairwise_ofFn.2 fun i j hij => ?_
  show (wrap sa rfl).get i < (wrap sa rfl).get j
  rw [get_wrap_eq_entry hla i, get_wrap_eq_entry hla j]
  exact hsa i j (Nat.zero_le _) hij j.2

variable [Add X]

omit [HasDefaultFlatRepr X Ks] in
/-- The keys of the merge of the entries of two sorted arrays are their sorted union. -/
theorem map_fst_mergeList_entryList {a : IndexArray p} {b : IndexArray q} (sa : Store ι)
    (ha : size sa = p) (hla : Quot.mk _ (wrap sa ha) = a) (hsa : a.Sorted 0 p) (sb : Store ι')
    (hb : size sb = q) (hlb : Quot.mk _ (wrap sb hb) = b) (hsb : b.Sorted 0 q) (xv yv : Ks)
    (hxv : ArrayType.size xv = size sa * nX) (hyv : ArrayType.size yv = size sb * nX) :
    (mergeList (entryList (X := X) sa xv hxv) (entryList (X := X) sb yv hyv)).map (·.1) =
      unionList a b := by
  refine List.SortedLT.eq_of_mem_iff ?_ (Finset.sortedLT_sort _) fun v => ?_
  · rw [List.sortedLT_iff_pairwise, List.pairwise_map]
    exact pairwise_mergeList _ _ (pairwise_entryList sa ha hla hsa xv hxv)
      (pairwise_entryList sb hb hlb hsb yv hyv)
  · rw [mem_keys_mergeList, map_fst_entryList sa ha hla, map_fst_entryList sb hb hlb, mem_toList,
      mem_toList, mem_unionList]

variable [Zero X]

/-- The value of an entry of the merge of the entries of two sorted arrays is the merged entry
(`mergeEntry`) of the positions of its key in the two arrays. -/
theorem snd_mem_mergeList_entryList {a : IndexArray p} {b : IndexArray q} (sa : Store ι)
    (ha : size sa = p) (hla : Quot.mk _ (wrap sa ha) = a) (hsa : a.Sorted 0 p) (sb : Store ι')
    (hb : size sb = q) (hlb : Quot.mk _ (wrap sb hb) = b) (hsb : b.Sorted 0 q) (xv yv : Ks)
    (hxv : ArrayType.size xv = p * nX) (hyv : ArrayType.size yv = q * nX)
    (hxv' : ArrayType.size xv = size sa * nX) (hyv' : ArrayType.size yv = size sb * nX)
    (g : Nat × X)
    (hg : g ∈ mergeList (entryList (X := X) sa xv hxv') (entryList (X := X) sb yv hyv')) :
    g.2 = mergeEntry (⟨xv, hxv⟩ : Tensor X (Fin p)) (⟨yv, hyv⟩ : Tensor X (Fin q))
      (a.findSorted 0 p g.1) (b.findSorted 0 q g.1) := by
  have hm := mergedValue_of_mem_mergeList _ _ (pairwise_entryList sa ha hla hsa xv hxv')
    (pairwise_entryList sb hb hlb hsb yv hyv') g hg
  have memA := mem_entryList_iff (X := X) sa ha hla xv hxv hxv' g.1
  have memB := mem_entryList_iff (X := X) sb hb hlb yv hyv hyv' g.1
  have hkey := (mem_keys_mergeList _ _ g.1).1 (List.mem_map_of_mem hg)
  rw [map_fst_entryList sa ha hla, map_fst_entryList sb hb hlb, mem_toList, mem_toList] at hkey
  rcases hfa : a.findSorted 0 p g.1 with _ | k <;> rcases hfb : b.findSorted 0 q g.1 with _ | l
  · exfalso
    rcases hkey with ⟨k, hk⟩ | ⟨l, hl⟩
    · exact (IndexArray.findSorted_eq_none_iff hsa _).1 hfa k (Nat.zero_le _) k.2 hk
    · exact (IndexArray.findSorted_eq_none_iff hsb _).1 hfb l (Nat.zero_le _) l.2 hl
  · have hl := ((IndexArray.findSorted_eq_some_iff hsb _ l).1 hfb).2.2
    exact hm.2.2 _ ((memB _).2 ⟨l, hl, rfl⟩) fun x hx => by
      obtain ⟨k, hk, _⟩ := (memA x).1 hx
      exact (IndexArray.findSorted_eq_none_iff hsa _).1 hfa k (Nat.zero_le _) k.2 hk
  · have hk := ((IndexArray.findSorted_eq_some_iff hsa _ k).1 hfa).2.2
    exact hm.2.1 _ ((memA _).2 ⟨k, hk, rfl⟩) fun y hy => by
      obtain ⟨l, hl, _⟩ := (memB y).1 hy
      exact (IndexArray.findSorted_eq_none_iff hsb _).1 hfb l (Nat.zero_le _) l.2 hl
  · have hk := ((IndexArray.findSorted_eq_some_iff hsa _ k).1 hfa).2.2
    have hl := ((IndexArray.findSorted_eq_some_iff hsb _ l).1 hfb).2.2
    exact hm.1 _ _ ((memA _).2 ⟨k, hk, rfl⟩) ((memB _).2 ⟨l, hl, rfl⟩)

/-- `c` is the merge of the sparse vectors with the indices `a`, `b` and the values `xv`, `yv`: its
number of entries is that of the sorted union of the indices, entry `j` of its indices is entry `j` of
the union, and block `j` of its values is the merged value there (`mergeValues`). The entry of the
indices is read with `Storage.get`, which is the entry of the array `Quot.mk _ c.indices`
(`getElem_of_mergesTo`). -/
structure MergesTo (c : Compacted Ks nX) (a : IndexArray p) (b : IndexArray q)
    (xv : Tensor X (Fin p)) (yv : Tensor X (Fin q)) : Prop where
  nnz_eq : c.nnz = (unionList a b).length
  indices_get : ∀ (j : Nat) (hj : j < (unionList a b).length),
    c.indices.get ⟨j, nnz_eq ▸ hj⟩ = (unionList a b)[j]
  values_get : ∀ (j : Nat) (hj : j < (unionList a b).length),
    HasFlatRepr.get (X := X) c.values (j * nX)
        (by rw [c.size_values, nnz_eq]; exact Nat.mul_add_le_mul_of_lt _ hj) =
      (mergeValues a b xv yv)[(⟨j, hj⟩ : Fin (unionList a b).length)]

/-- Entry `j` of the indices of a merge, as an array (`x = Quot.mk _ c.indices`), is entry `j` of the
sorted union. -/
theorem getElem_of_mergesTo {c : Compacted Ks nX} {a : IndexArray p} {b : IndexArray q}
    {xv : Tensor X (Fin p)} {yv : Tensor X (Fin q)} (h : MergesTo c a b xv yv)
    {x : IndexArray c.nnz} (hx : Quot.mk _ c.indices = x) (j : Nat) (hj : j < c.nnz) :
    x[j] = (unionList a b)[j]'(h.nnz_eq ▸ hj) := by
  subst hx
  exact h.indices_get j _

/-- The indices of a merge, as an array (`x = Quot.mk _ c.indices`), are sorted, and bounded by `nI`
when the inputs are. -/
theorem sorted_bounded_of_mergesTo {c : Compacted Ks nX} {a : IndexArray p} {b : IndexArray q}
    {xv : Tensor X (Fin p)} {yv : Tensor X (Fin q)} (h : MergesTo c a b xv yv) (ha : a.Bounded nI)
    (hb : b.Bounded nI) {x : IndexArray c.nnz} (hx : Quot.mk _ c.indices = x) :
    x.Sorted 0 c.nnz ∧ x.Bounded nI := by
  have hs := List.sortedLT_iff_pairwise.1 (Finset.sortedLT_sort (entrySet a ∪ entrySet b))
  refine ⟨fun i j _ hij _ => ?_, fun j => ?_⟩
  · show x[i.1] < x[j.1]
    rw [getElem_of_mergesTo h hx i i.2, getElem_of_mergesTo h hx j j.2]
    exact List.pairwise_iff_getElem.1 hs i j _ _ hij
  · show x[j.1] < nI
    rw [getElem_of_mergesTo h hx j j.2]
    rcases (mem_unionList a b _).1 (List.getElem_mem (by rw [← h.nnz_eq]; exact j.2)) with ⟨k, hk⟩ | ⟨k, hk⟩
    · exact hk ▸ ha k
    · exact hk ▸ hb k

/-- A result of the loop whose entries are the merge of the entries of two sorted arrays is their merge
(`MergesTo`). -/
private theorem mergesTo_of_entryList {a : IndexArray p} {b : IndexArray q} (sa : Store ι)
    (ha : size sa = p) (hla : Quot.mk _ (wrap sa ha) = a) (hsa : a.Sorted 0 p) (sb : Store ι')
    (hb : size sb = q) (hlb : Quot.mk _ (wrap sb hb) = b) (hsb : b.Sorted 0 q) (xv yv : Ks)
    (hxv : ArrayType.size xv = p * nX) (hyv : ArrayType.size yv = q * nX)
    (hxv' : ArrayType.size xv = size sa * nX) (hyv' : ArrayType.size yv = size sb * nX)
    (r : { r : Store κ × Ks // ArrayType.size r.2 = size r.1 * nX })
    (hr : entryList (X := X) r.1.1 r.1.2 r.2 =
      mergeList (entryList (X := X) sa xv hxv') (entryList (X := X) sb yv hyv')) :
    MergesTo (⟨size r.1.1, wrap r.1.1 rfl, r.1.2, r.2⟩ : Compacted Ks nX) a b
      (⟨xv, hxv⟩ : Tensor X (Fin p)) (⟨yv, hyv⟩ : Tensor X (Fin q)) := by
  have hkeys := map_fst_mergeList_entryList (X := X) sa ha hla hsa sb hb hlb hsb xv yv hxv' hyv'
  have hlen : size r.1.1 = (unionList a b).length := by
    rw [← hkeys, List.length_map, ← hr, length_entryList]
  -- entry `j` of the result is entry `j` of the merge
  have hent : ∀ (j : Nat) (hj : j < size r.1.1),
      ((wrap r.1.1 rfl).get ⟨j, hj⟩,
          HasFlatRepr.get (X := X) r.1.2 (j * nX)
            (by rw [r.2]; exact Nat.mul_add_le_mul_of_lt _ hj)) =
        (mergeList (entryList (X := X) sa xv hxv') (entryList (X := X) sb yv hyv'))[j]'(by
          rw [← hr, length_entryList]; exact hj) := by
    intro j hj
    refine Eq.trans ?_ (List.getElem_of_eq hr (by rw [length_entryList]; exact hj))
    simp [entryList]
  have hkey : ∀ (j : Nat) (hj : j < size r.1.1),
      (wrap r.1.1 rfl).get ⟨j, hj⟩ = (unionList a b)[j]'(hlen ▸ hj) := by
    intro j hj
    have hjL : j < ((mergeList (entryList (X := X) sa xv hxv')
        (entryList (X := X) sb yv hyv')).map (·.1)).length := by
      rw [List.length_map, ← hr, length_entryList]; exact hj
    refine (congrArg Prod.fst (hent j hj)).trans ?_
    exact (List.getElem_map (f := fun g : Nat × X => g.1) (h := hjL)).symm.trans
      (List.getElem_of_eq hkeys hjL)
  refine ⟨hlen, fun j hj => hkey j (hlen ▸ hj), fun j hj => ?_⟩
  have hj' : j < size r.1.1 := hlen ▸ hj
  refine (congrArg Prod.snd (hent j hj')).trans ?_
  rw [snd_mem_mergeList_entryList sa ha hla hsa sb hb hlb hsb xv yv hxv hyv hxv' hyv' _
    (List.getElem_mem _)]
  have h1 := (congrArg Prod.fst (hent j hj')).symm.trans (hkey j hj')
  rw [h1]
  unfold mergeValues
  rw [Tensor.getElem_ofFn]
  rfl

/-- **The merge kernel.** If `mergeKernel κ sa ha sb hb xv hxv yv hyv` returns `c`, the stores `sa`,
`sb` hold the sorted indices `a`, `b` (the links `hla`, `hlb`) bounded by `nI`, and `κ` represents
the values below `nI` (`hκ`, see `entryList_mergeLoop`), then `c` is the merge of the two sparse vectors:
the indices are the sorted union, the values are copies of the one-sided values and `X`'s `+` of the
two-sided ones. The `p + q` positions that the loop may push fit a `USize` by the size test of the
kernel. -/
theorem mergeKernel_spec (κ : Type) [IndexInteger κ] {a : IndexArray p} {b : IndexArray q}
    (sa : Store ι) (ha : size sa = p) (sb : Store ι') (hb : size sb = q) (xv : Ks)
    (hxv : ArrayType.size xv = p * nX) (yv : Ks) (hyv : ArrayType.size yv = q * nX)
    {c : Compacted Ks nX} (hc : mergeKernel (X := X) κ sa ha sb hb xv hxv yv hyv = some c)
    (hla : Quot.mk _ (wrap sa ha) = a) (hlb : Quot.mk _ (wrap sb hb) = b) (hsa : a.Sorted 0 p)
    (hsb : b.Sorted 0 q) (hba : a.Bounded nI) (hbb : b.Bounded nI)
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) :
    MergesTo c a b (⟨xv, hxv⟩ : Tensor X (Fin p)) (⟨yv, hyv⟩ : Tensor X (Fin q)) := by
  unfold mergeKernel at hc
  split at hc
  · rename_i hfit
    obtain rfl := Option.some.inj hc
    refine mergesTo_of_entryList sa ha hla hsa sb hb hlb hsb xv yv hxv hyv _ _ _
      (entryList_mergeLoop_zero (nI := nI) _ _ _ _ _ _ _ _ _ _ _ hκ
        (fun k hk => by rw [toNat_uget_eq_entry hla]; exact hba _)
        (fun k hk => by rw [toNat_uget_eq_entry hlb]; exact hbb _) _ _ _
        (size_emptyWithCapacity _) (by rw [ha, hb]; exact hfit.2))
  · cases hc

end Kernel

end SparseVector.Internal

end NumLean
