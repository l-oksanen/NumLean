module

public import NumLean.Tensor.Lookup
public import NumLean.Storage.IndexArrayLemmas

/-!
# Lemmas of checked index tables

The theorems about `Tensor/Lookup.lean`, in the namespace `NumLean.Tensor.Lemmas`: for `LookupMap`
(`Lemmas.LookupMap`) `mk?_eq_some`, `mk?_eq_none`, `get_val`, `getElem_table_lt`, `get_ofFn`, `getElem_table_ofFn`,
`get_identity`, `getElem_table_comp`, `get_comp`; and for the offsets, in `Lemmas.Offsets`: `mk?_eq_some`,
`mk?_eq_none`, `start_eq`, `finish_eq`, `getElem_zero`, `getElem_le_getElem`, `getElem_le`, `start_le_finish`,
`finish_le`. The bound of the table of `LookupMap.comp`, `LookupMap.comp_bounded`, is with its definition.
-/

@[expose] public section

namespace NumLean.Tensor.Lemmas

namespace LookupMap

open NumLean.Tensor.LookupMap

variable {l m n : Nat}

/-- A table whose entries are all below `n` is accepted. -/
@[simp]
theorem mk?_eq_some (table : IndexArray m) (h : table.Bounded n) :
    mk? n table = some ⟨table, h⟩ := by
  simp [mk?, h]

/-- A table with an entry that is not below `n` is rejected. -/
theorem mk?_eq_none (table : IndexArray m) (h : ¬ table.Bounded n) : mk? n table = none := by
  simp [mk?, h]

@[simp]
theorem get_val (map : LookupMap m n) (i : Fin m) : (map.get i).1 = map.table[i] := rfl

theorem getElem_table_lt (map : LookupMap m n) (i : Fin m) : map.table[i] < n :=
  map.bounded i

@[simp]
theorem getElem_table_ofFn (f : Fin m → Fin n) (i : Fin m) : (ofFn f).table[i] = (f i).1 :=
  IndexArray.Lemmas.getElem_ofFn n _ _ i

@[simp]
theorem get_ofFn (f : Fin m → Fin n) (i : Fin m) : (ofFn f).get i = f i :=
  Fin.ext (getElem_table_ofFn f i)

@[simp]
theorem get_identity (n : Nat) (i : Fin n) : (identity n).get i = i := get_ofFn id i

/-- Entry `i` of the table of the composition is the entry of the table of `outer` at the entry `inner i`. -/
theorem getElem_table_comp (outer : LookupMap m n) (inner : LookupMap l m) (i : Fin l) :
    (outer.comp inner).table[i] = outer.table[inner.get i] :=
  Tensor.LookupMap.Internal.getElem_comp outer.table inner.table inner.bounded i

/-- Entry `i` of the composition is entry `inner i` of `outer`. -/
theorem get_comp (outer : LookupMap m n) (inner : LookupMap l m) (i : Fin l) :
    (outer.comp inner).get i = outer.get (inner.get i) :=
  Fin.ext (getElem_table_comp outer inner i)

end LookupMap

namespace Offsets

open NumLean.Tensor.Offsets

variable {nSegments nValues : Nat}

/-- A table that is valid offsets with last entry `nValues` is accepted. -/
theorem mk?_eq_some (table : IndexArray (nSegments + 1)) (h : table.OffsetsValid nValues)
    (hl : table[nSegments] = nValues) : mk? nValues table = some ⟨table, h, hl⟩ := by
  simp [mk?, h, hl]

/-- A table that is not valid offsets, or whose last entry is not `nValues`, is rejected. -/
theorem mk?_eq_none (table : IndexArray (nSegments + 1))
    (h : ¬ (table.OffsetsValid nValues ∧ table[nSegments] = nValues)) : mk? nValues table = none := by
  unfold mk?
  split_ifs with h1 h2
  · exact absurd ⟨h1, h2⟩ h
  · rfl
  · rfl

@[simp] theorem start_eq (o : Offsets nSegments nValues) (i : Fin nSegments) :
    o.start i = o.table[i.castSucc] := rfl

@[simp] theorem finish_eq (o : Offsets nSegments nValues) (i : Fin nSegments) :
    o.finish i = o.table[i.succ] := rfl

/-- The first offset is `0`. -/
theorem getElem_zero (o : Offsets nSegments nValues) : o.table[0]'(Nat.succ_pos _) = 0 :=
  o.valid.getElem_zero

/-- The offsets do not decrease. -/
theorem getElem_le_getElem (o : Offsets nSegments nValues) {i j : Fin (nSegments + 1)} (hij : i ≤ j) :
    o.table[i] ≤ o.table[j] :=
  IndexArray.Lemmas.OffsetsValid.le_of_le o.valid hij

/-- Every offset is at most `nValues`. -/
theorem getElem_le (o : Offsets nSegments nValues) (i : Fin (nSegments + 1)) : o.table[i] ≤ nValues :=
  o.valid.getElem_le i

/-- A segment starts at or before its end. -/
theorem start_le_finish (o : Offsets nSegments nValues) (i : Fin nSegments) : o.start i ≤ o.finish i :=
  getElem_le_getElem o (Fin.castSucc_le_succ i)

/-- A segment ends at or before `nValues`. -/
theorem finish_le (o : Offsets nSegments nValues) (i : Fin nSegments) : o.finish i ≤ nValues :=
  getElem_le o i.succ

end Offsets

end NumLean.Tensor.Lemmas
