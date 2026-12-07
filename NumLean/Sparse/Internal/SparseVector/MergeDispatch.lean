/-
Copyright (c) 2026 NumLean contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import NumLean.Sparse.SparseVector.Pattern
public import NumLean.Sparse.SparseVector.PatternLemmas
public import NumLean.Storage.Internal.IndexArray.WithStorage
public import NumLean.Sparse.Internal.SparseVector.MergeFormula
public import NumLean.Sparse.Internal.SparseVector.MergeKernelsSpec
public import NumLean.Sparse.Internal.SparseVector.OfDenseDispatch
public import NumLean.Tensor.Internal.Compressed.Entry

/-!
# `SparseVector.Internal.add`: the dispatch of the merge kernel

`add px py xv yv` is the sum of the sparse vectors with the patterns `px`, `py` and the values `xv`, `yv`. Its
meaning (`addFormula`) is the model `mergeList` (`Internal/SparseVector/MergeFormula.lean`) of the merge of the entries
of the two vectors: the pattern is the sorted union `px.union py` (the keys of the merge,
`map_fst_mergeList_entries`) and the values are those of the merge, in order (`addValues`). At a position of
the union the value is the sum of the entries of the two vectors (`entry_addValues`, from
`mergedValue_of_mem_mergeList`). Its code is the two-input form of the template of `Storage/Internal/IndexArray/WithStorage.lean`, as `Tensor.Offsets.Internal.positions`:

* the output entry type `κ` is chosen from `nI` outside the loops, as `IndexArray.ofFn` chooses: `UInt32` if
  `nI ≤ 2 ^ 31`, `UInt64` if `nI ≤ 2 ^ 63` (and `nI ≤ USize.size`, so that `cast` is exact; the formula
  otherwise, only on a 32-bit platform), `Nat` otherwise. The test `nI ≤ 2 ^ 31` comes first, so a caller
  with a literal `nI` below it compiles to one dispatch;
* the outer `withStorage` on `px.indices.table` applies one call, `addInner`, which takes the store of `px.indices.table`
  and its link, and the exactness `hκ` of `κ`; its `withStorage` on `py.indices.table` applies one call, `addArray`,
  at each of the 9 pairs of storages;
* `addArray` runs the merge kernel (`Internal/SparseVector/MergeKernels.lean`) and falls back to the formula where it
  gives `none` (a size that does not fit a `USize`). The kernel's specification (`mergeKernel_spec`,
  `MergeKernelsSpec.lean`) says that the entries of its result are `mergeList` of the entries of the inputs, with the
  links of both stores. The sortedness and bound of the resulting pattern follow from it
  (`sorted_bounded_of_entries_eq_mergeList`), so no proof by assumption is used, and so does its equality with the
  formula (`eq_addFormula_of_entries`, `addArray_eq`); each level is the formula (`addInner_eq`, by
  `withStorage_eq`) and `add_eq` holds. `getElem_addValues_eq_ite` says that the values are those of the formula of
`SparseVector.add`, for every `X`, so that `SparseVector.Lemmas.add_eq_addImpl` holds.
-/

@[expose] public section

namespace NumLean

universe u

namespace SparseVector.Internal

open IndexInteger IndexArray.Internal

variable {X : Type u} {Ks : Type} {K : Type} {nX nI : Nat} [HasDefaultFlatRepr X Ks]
  [ArrayType Ks K] [HasFlatRepr X Ks nX] [Add X]

/-- The formula `union` is its run-time body `unionImpl` (`SparseVector.Lemmas.Pattern.union_eq_unionImpl`). -/
theorem union_eq (px py : Pattern nI) : px.union py = px.unionImpl py :=
  congrFun (congrFun (congrFun SparseVector.Lemmas.Pattern.union_eq_unionImpl nI) px) py

/-- The union has as many entries as `unionKeys`. -/
theorem nnz_union (px py : Pattern nI) :
    (px.union py).nnz = (unionKeys px.indices.table py.indices.table).length :=
  congrArg Pattern.nnz (union_eq px py)

/-- Entry `k` of the indices of the union is entry `k` of `unionKeys`. -/
theorem getElem_indices_union (px py : Pattern nI) (k : Fin (px.union py).nnz) :
    (px.union py).indices.table[k] = (unionKeys px.indices.table py.indices.table)[k.1]'(
      Nat.lt_of_lt_of_eq k.2 (nnz_union px py)) := by
  have aux : ∀ {r : Pattern nI} (h : r = px.unionImpl py) (k : Fin r.nnz),
      r.indices.table[k] = (unionKeys px.indices.table py.indices.table)[k.1]'(by subst h; exact k.2) := by
    intro r h
    subst h
    intro k
    exact getElem_unionIndices _ _ px.indices.bounded py.indices.bounded k
  exact aux (union_eq px py) k

/-- The merge of the entries of two patterns with their values has as many entries as the union. -/
theorem length_mergeList_entries {Y : Type*} [Add Y] (px py : Pattern nI) (v : Fin px.nnz → Y)
    (w : Fin py.nnz → Y) :
    (mergeList (entries px.indices.table v) (entries py.indices.table w)).length = (px.union py).nnz := by
  rw [← List.length_map (f := (·.1)), map_fst_mergeList_entries]
  exact (nnz_union px py).symm

/-- The key of entry `j` of the merge of the entries of two patterns with their values is position `j` of the
union. -/
theorem fst_getElem_mergeList_entries {Y : Type*} [Add Y] (px py : Pattern nI) (v : Fin px.nnz → Y)
    (w : Fin py.nnz → Y) (j : Nat) (hj : j < (mergeList (entries px.indices.table v) (entries py.indices.table w)).length) :
    ((mergeList (entries px.indices.table v) (entries py.indices.table w))[j]'hj).1 =
      (px.union py).indices.table[(⟨j, by rw [← length_mergeList_entries px py v w]; exact hj⟩ :
        Fin (px.union py).nnz)] := by
  refine Eq.trans ?_ (getElem_indices_union px py _).symm
  have hjL : j < ((mergeList (entries px.indices.table v) (entries py.indices.table w)).map (·.1)).length := by
    rw [List.length_map]; exact hj
  exact (List.getElem_map (f := fun g : Nat × Y => g.1) (h := hjL)).symm.trans
    (List.getElem_of_eq (map_fst_mergeList_entries px.indices.table py.indices.table v w) hjL)

/-- The values of the sum of the sparse vectors with the patterns `px`, `py` and the values `xv`, `yv`: the
values of the merge `mergeList` of their entries, in order. -/
def addValues (px py : Pattern nI) (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz)) :
    Tensor X (Fin (px.union py).nnz) :=
  let merged := (mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·]))).toArray
  Tensor.ofFn fun j =>
    (merged[j.1]'(by simp only [merged, List.size_toArray, length_mergeList_entries]; exact j.2)).2

/-- Entry `j` of `addValues` is the value of entry `j` of the merge. -/
theorem getElem_addValues (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (j : Fin (px.union py).nnz) :
    (addValues px py xv yv)[j] =
      ((mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·])))[j.1]'(by
        rw [length_mergeList_entries]; exact j.2)).2 := by
  rw [addValues, Tensor.Lemmas.getElem_ofFn, List.getElem_toArray]

/-- The meaning of `add`: the sorted union of the patterns, with the values of the merge of the entries. The
cold branch of the size rules and the fallback of the kernel. `nospecialize`: a specialised copy would build the
closures of `Tensor.ofFn` over the merged list, and the formula is called once per cold branch, so that the
compiled `add` has no copy of it. -/
@[noinline] def addFormula (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) : (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  ⟨px.union py, addValues px py xv yv⟩

/-- A pattern `p` with the values `v` whose entries are the merge of the entries of `px` with `xv` and of `py`
with `yv` is the formula. -/
theorem eq_addFormula_of_entries (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (p : Pattern nI) (v : Tensor X (Fin p.nnz))
    (h : entries p.indices.table (v[·]) =
      mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·]))) :
    (⟨p, v⟩ : (p : Pattern nI) × Tensor X (Fin p.nnz)) = addFormula px py xv yv := by
  have hn : p.nnz = (px.union py).nnz := by
    rw [← length_mergeList_entries px py (xv[·]) (yv[·]), ← h, length_entries]
  have e : ∀ j : Fin p.nnz, (p.indices.table[j], v[j]) =
      (mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·])))[j.1]'(by
        rw [← h, length_entries]; exact j.2) := fun j =>
    (getElem_entries p.indices.table (v[·]) j).symm.trans (List.getElem_of_eq h _)
  refine sigma_eq_of_entries _ _ hn (fun j => ?_) (fun j => ?_)
  · exact (congrArg Prod.fst (e j)).trans (fst_getElem_mergeList_entries px py _ _ _ _)
  · refine (congrArg Prod.snd (e j)).trans ?_
    show _ = (addValues px py xv yv)[_]
    rw [getElem_addValues]

section Zero

variable [Zero X]

/-- The value of an entry `g` of the merge of the entries of two sorted arrays is the sum of the entries of the
two value tensors at its key, given `w + 0 = w` and `0 + w = w`. -/
theorem snd_of_mem_mergeList_entries {p q : Nat} {a : IndexArray p} {b : IndexArray q}
    (hsa : a.Sorted 0 p) (hsb : b.Sorted 0 q) (xv : Tensor X (Fin p)) (yv : Tensor X (Fin q))
    (h1 : ∀ w : X, w + 0 = w) (h2 : ∀ w : X, 0 + w = w) (g : Nat × X)
    (hg : g ∈ mergeList (entries a (xv[·])) (entries b (yv[·]))) :
    g.2 = Tensor.Internal.entry xv (a.findSorted 0 p g.1) +
      Tensor.Internal.entry yv (b.findSorted 0 q g.1) := by
  have hm := mergedValue_of_mem_mergeList _ _ (pairwise_entries a _ hsa) (pairwise_entries b _ hsb) g hg
  have hkey := (mem_keys_mergeList _ _ g.1).1 (List.mem_map_of_mem hg)
  rw [map_fst_entries, map_fst_entries, IndexArray.Lemmas.mem_toList, IndexArray.Lemmas.mem_toList] at hkey
  rcases hfa : a.findSorted 0 p g.1 with _ | k <;> rcases hfb : b.findSorted 0 q g.1 with _ | l
  · exfalso
    rcases hkey with ⟨k, hk⟩ | ⟨l, hl⟩
    · exact (IndexArray.Lemmas.findSorted_eq_none_iff hsa _).1 hfa k (Nat.zero_le _) k.2 hk
    · exact (IndexArray.Lemmas.findSorted_eq_none_iff hsb _).1 hfb l (Nat.zero_le _) l.2 hl
  · have hl := ((IndexArray.Lemmas.findSorted_eq_some_iff hsb _ l).1 hfb).2.2
    rw [hm.2.2 _ (mem_entries.2 ⟨l, hl, rfl⟩) fun x hx => by
      obtain ⟨k, hk, _⟩ := mem_entries.1 hx
      exact (IndexArray.Lemmas.findSorted_eq_none_iff hsa _).1 hfa k (Nat.zero_le _) k.2 hk]
    exact (h2 _).symm
  · have hk := ((IndexArray.Lemmas.findSorted_eq_some_iff hsa _ k).1 hfa).2.2
    rw [hm.2.1 _ (mem_entries.2 ⟨k, hk, rfl⟩) fun y hy => by
      obtain ⟨l, hl, _⟩ := mem_entries.1 hy
      exact (IndexArray.Lemmas.findSorted_eq_none_iff hsb _).1 hfb l (Nat.zero_le _) l.2 hl]
    exact (h1 _).symm
  · have hk := ((IndexArray.Lemmas.findSorted_eq_some_iff hsa _ k).1 hfa).2.2
    have hl := ((IndexArray.Lemmas.findSorted_eq_some_iff hsb _ l).1 hfb).2.2
    exact hm.1 _ _ (mem_entries.2 ⟨k, hk, rfl⟩) (mem_entries.2 ⟨l, hl, rfl⟩)

/-- At a position `v` of the union, the entry of `addValues` is the sum of the entries of the two vectors,
given `w + 0 = w` and `0 + w = w`. -/
theorem entry_addValues (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (v : Nat) (hv : v ∈ px.union py) (h1 : ∀ w : X, w + 0 = w)
    (h2 : ∀ w : X, 0 + w = w) :
    Tensor.Internal.entry (addValues px py xv yv)
        ((px.union py).indices.table.findSorted 0 (px.union py).nnz v) =
      Tensor.Internal.entry xv (px.indices.table.findSorted 0 px.nnz v) +
        Tensor.Internal.entry yv (py.indices.table.findSorted 0 py.nnz v) := by
  obtain ⟨u, rfl⟩ := hv
  rw [IndexArray.Lemmas.findSorted_getElem (px.union py).sorted u (Nat.zero_le _) u.2]
  have hu : u.1 < (mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·]))).length := by
    rw [length_mergeList_entries]; exact u.2
  have hkey : ((mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·])))[u.1]'hu).1 =
      (px.union py).indices.table[u] :=
    fst_getElem_mergeList_entries px py _ _ _ _
  show (addValues px py xv yv)[u] = _
  rw [getElem_addValues, ← hkey]
  exact snd_of_mem_mergeList_entries px.sorted py.sorted xv yv h1 h2 _ (List.getElem_mem hu)

/-- Entry `k` of `addValues`, for every `X`: at the position `v = (px.union py).indices.table[k]` it is the sum of the
two stored entries if `v` is stored on both sides, and the one stored entry if it is stored on one side. This is
the formula of `SparseVector.add`, bit for bit (no `+ 0`). -/
theorem getElem_addValues_eq_ite (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (k : Fin (px.union py).nnz) :
    (addValues px py xv yv)[k] =
      if (px.union py).indices.table[k] ∈ px then
        (if (px.union py).indices.table[k] ∈ py then
          Tensor.Internal.entry xv (px.indices.table.findSorted 0 px.nnz (px.union py).indices.table[k]) +
            Tensor.Internal.entry yv (py.indices.table.findSorted 0 py.nnz (px.union py).indices.table[k])
        else Tensor.Internal.entry xv (px.indices.table.findSorted 0 px.nnz (px.union py).indices.table[k]))
      else Tensor.Internal.entry yv (py.indices.table.findSorted 0 py.nnz (px.union py).indices.table[k]) := by
  have hu : k.1 < (mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·]))).length := by
    rw [length_mergeList_entries]; exact k.2
  have hkey : ((mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·])))[k.1]'hu).1 =
      (px.union py).indices.table[k] :=
    fst_getElem_mergeList_entries px py _ _ _ _
  rw [getElem_addValues]
  have hm := mergedValue_of_mem_mergeList _ _ (pairwise_entries px.indices.table _ px.sorted)
    (pairwise_entries py.indices.table _ py.sorted) _ (List.getElem_mem hu)
  generalize (mergeList (entries px.indices.table (xv[·])) (entries py.indices.table (yv[·])))[k.1]'hu = g at hm hkey
  have hv : g.1 ∈ px.union py := ⟨k, hkey.symm⟩
  rw [← hkey]
  have entry_of : ∀ {q : Nat} {a : IndexArray q} (hs : a.Sorted 0 q) (w : Tensor X (Fin q)) (l : Fin q),
      a[l] = g.1 → Tensor.Internal.entry w (a.findSorted 0 q g.1) = w[l] := by
    intro q a hs w l hl
    rw [← hl, IndexArray.Lemmas.findSorted_getElem hs l (Nat.zero_le _) l.2]
    rfl
  by_cases hx : g.1 ∈ px <;> by_cases hy : g.1 ∈ py <;> simp only [hx, hy, ite_true, ite_false]
  · obtain ⟨kx, hkx⟩ := hx
    obtain ⟨ky, hky⟩ := hy
    rw [entry_of px.sorted xv kx hkx, entry_of py.sorted yv ky hky]
    exact hm.1 _ _ (mem_entries.2 ⟨kx, hkx, rfl⟩) (mem_entries.2 ⟨ky, hky, rfl⟩)
  · obtain ⟨kx, hkx⟩ := hx
    rw [entry_of px.sorted xv kx hkx]
    exact hm.2.1 _ (mem_entries.2 ⟨kx, hkx, rfl⟩) fun w hw => by
      obtain ⟨l, hl, _⟩ := mem_entries.1 hw
      exact hy ⟨l, hl⟩
  · obtain ⟨ky, hky⟩ := hy
    rw [entry_of py.sorted yv ky hky]
    exact hm.2.2 _ (mem_entries.2 ⟨ky, hky, rfl⟩) fun w hw => by
      obtain ⟨l, hl, _⟩ := mem_entries.1 hw
      exact hx ⟨l, hl⟩
  · exact absurd (SparseVector.Lemmas.Pattern.mem_union.1 hv) (by tauto)

end Zero

variable {ι ι' : Type} [IndexInteger ι] [IndexInteger ι']

/-- The merge kernel into `κ` entries on the stores `sa` of `px.indices.table` and `sb` of `py.indices.table` (linked by
`hla`, `hlb`), as a pattern and its values; the formula where the kernel gives `none`. `hκ`: `κ` holds the
positions below `nI`. -/
@[specialize] def addArray (κ : Type) [IndexInteger κ] (px py : Pattern nI)
    (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (sa : Store ι)
    (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices.table) (sb : Store ι')
    (hb : size sb = py.nnz) (hlb : Quot.mk _ (wrap sb hb) = py.indices.table) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  match hc : mergeKernel (X := X) κ sa ha sb hb xv.data xv.size_data yv.data yv.size_data with
  | some c =>
    ⟨⟨c.nnz, ⟨Quot.mk _ c.indices,
          (sorted_bounded_of_entries_eq_mergeList (mergeKernel_spec κ sa ha sb hb _ _ _ _ hc hla hlb
            px.indices.bounded py.indices.bounded hκ) px.sorted py.sorted px.indices.bounded
            py.indices.bounded).2⟩,
        (sorted_bounded_of_entries_eq_mergeList (mergeKernel_spec κ sa ha sb hb _ _ _ _ hc hla hlb
          px.indices.bounded py.indices.bounded hκ) px.sorted py.sorted px.indices.bounded py.indices.bounded).1⟩,
      ⟨c.values, c.size_values⟩⟩
  | none => addFormula px py xv yv

/-- On the stores of `px.indices.table` and `py.indices.table`, `addArray` is the formula. -/
theorem addArray_eq (κ : Type) [IndexInteger κ] (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (sa : Store ι) (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices.table) (sb : Store ι')
    (hb : size sb = py.nnz) (hlb : Quot.mk _ (wrap sb hb) = py.indices.table) :
    addArray κ px py xv yv hκ sa ha hla sb hb hlb = addFormula px py xv yv := by
  unfold addArray
  split
  · rename_i c hc
    exact eq_addFormula_of_entries px py xv yv _ _
      (mergeKernel_spec κ sa ha sb hb _ _ _ _ hc hla hlb px.indices.bounded py.indices.bounded hκ)
  · rfl

/-- The dispatch on the storage of `py.indices.table`, on the store `sa` of `px.indices.table` (linked by `hla`): the size
rule, then `addArray` at the entry type of `py.indices.table`. The function passed to `withStorage` is one call. -/
@[specialize] def addInner (κ : Type) [IndexInteger κ] (px py : Pattern nI)
    (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz))
    (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v) (sa : Store ι)
    (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices.table) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  withStorage py.indices.table (fun _ => addFormula px py xv yv)
    (fun sb hb _ hlb => addArray κ px py xv yv hκ sa ha hla sb hb hlb)
    (fun sb hb _ hlb => addArray_eq κ px py xv yv hκ sa ha hla sb hb hlb)

theorem addInner_eq (κ : Type) [IndexInteger κ] (px py : Pattern nI) (xv : Tensor X (Fin px.nnz))
    (yv : Tensor X (Fin py.nnz)) (hκ : ∀ v, v < nI → toNat (ofNatUSize v v.toUSize : κ) = v)
    (sa : Store ι) (ha : size sa = px.nnz) (hla : Quot.mk _ (wrap sa ha) = px.indices.table) :
    addInner κ px py xv yv hκ sa ha hla = addFormula px py xv yv :=
  withStorage_eq _ _ _ _

/-- The sum of two sparse vectors: the output entry type chosen from `nI` (module docstring), then the size
rule and one match on the storage of `px.indices.table`, whose branch runs the dispatch on `py.indices.table`.
`SparseVector.addImpl`, the run-time body of `SparseVector.add`, is this definition. -/
@[inline] def add (px py : Pattern nI) (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz)) :
    (p : Pattern nI) × Tensor X (Fin p.nnz) :=
  if h1 : nI ≤ 2 ^ 31 then
    withStorage px.indices.table (fun _ => addFormula px py xv yv)
      (fun sa ha _ hla => addInner UInt32 px py xv yv (toNat_ofNatUSize_uint32 h1) sa ha hla)
      (fun sa ha _ hla => addInner_eq UInt32 px py xv yv (toNat_ofNatUSize_uint32 h1) sa ha hla)
  else if nI ≤ 2 ^ 63 then
    if h3 : nI ≤ USize.size then
      withStorage px.indices.table (fun _ => addFormula px py xv yv)
        (fun sa ha _ hla => addInner UInt64 px py xv yv (toNat_ofNatUSize_uint64_of_le h3) sa ha hla)
        (fun sa ha _ hla => addInner_eq UInt64 px py xv yv (toNat_ofNatUSize_uint64_of_le h3) sa ha
          hla)
    else
      addFormula px py xv yv
  else
    withStorage px.indices.table (fun _ => addFormula px py xv yv)
      (fun sa ha _ hla => addInner Nat px py xv yv (fun v _ => toNat_ofNatUSize_nat v _) sa ha hla)
      (fun sa ha _ hla => addInner_eq Nat px py xv yv (fun v _ => toNat_ofNatUSize_nat v _) sa ha hla)

/-- `add` is its formula. -/
theorem add_eq (px py : Pattern nI) (xv : Tensor X (Fin px.nnz)) (yv : Tensor X (Fin py.nnz)) :
    add px py xv yv = addFormula px py xv yv := by
  unfold add
  split_ifs <;> first
    | rfl
    | exact withStorage_eq _ _ _ fun _ _ _ _ => addInner_eq ..

end SparseVector.Internal

end NumLean
