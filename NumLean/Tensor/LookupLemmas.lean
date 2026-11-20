module

public import NumLean.Tensor.Lookup
public import NumLean.Storage.IndexArrayLemmas

/-!
# Lemmas of packed lookup maps

The theorems about `Tensor/Lookup.lean`, in the namespace `NumLean.Tensor.Lemmas`: `LookupMap.mk?_eq_some`,
`mk?_eq_none`, `table_size`, `get_val`, `get_bound`, `ofFn_table`, `get_ofFn`, `identity_table`,
`get_identity`, `getNat!_table_eq_get`, `get_comp`; and for the offsets, in `Lemmas.Offsets`: `mk?_eq_some`,
`mk?_eq_none`, `start_eq`, `finish_eq`, `getElem_zero`, `getElem_le_getElem`, `getElem_le`, `start_le_finish`,
`finish_le`.
-/

@[expose] public section

namespace NumLean.Tensor.Lemmas

namespace LookupMap

open NumLean.Tensor.LookupMap

@[simp]
theorem mk?_eq_some (m n : Nat) (table : Buffer UInt64) (h : Valid m n table) :
    mk? m n table = some { table, valid := h } := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none (m n : Nat) (table : Buffer UInt64) (h : ¬ Valid m n table) :
    mk? m n table = none := by
  simp [mk?, h]

@[simp]
theorem table_size (map : LookupMap m n) : map.table.size = m :=
  map.valid.size_eq

@[simp]
theorem get_val (map : LookupMap m n) (i : Fin m) :
    (map.get i).1 = map.table.getNat! i.1 := rfl

@[simp]
theorem get_bound (map : LookupMap m n) (i : Fin m) : (map.get i).1 < n :=
  (map.get i).2

@[simp]
theorem ofFn_table (m n : Nat) (f : Fin m → Fin n) (hn : n < 2 ^ 64) :
    (ofFn m n f hn).table = Buffer.ofFn m fun i => (f i).1.toUInt64 := rfl

@[simp]
theorem get_ofFn (m n : Nat) (f : Fin m → Fin n) (hn : n < 2 ^ 64) (i : Fin m) :
    (ofFn m n f hn).get i = f i := by
  apply Fin.ext
  change (Buffer.ofFn m fun i => (f i).1.toUInt64).getNat! i.1 = (f i).1
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ (by simp), Buffer.Lemmas.get_ofFn]
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (f i).2 hn)

@[simp]
theorem identity_table (n : Nat) (hn : n < 2 ^ 64) :
    (identity n hn).table = Buffer.ofFn n fun i => i.1.toUInt64 := rfl

@[simp]
theorem get_identity (n : Nat) (hn : n < 2 ^ 64) (i : Fin n) :
    (identity n hn).get i = i := get_ofFn n n id hn i

/-- The word `i` of a table is the value that `get` reads, as a `UInt64` read of the buffer. -/
theorem getNat!_table_eq_get {m n : Nat} (map : LookupMap m n) (i : Nat) (hi : i < m) :
    map.table.getNat! i = (map.table.get i (by rw [table_size map]; exact hi)).toNat := by
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD,
    Buffer.Lemmas.getD_of_lt _ _ (by rw [table_size map]; exact hi)]

/-- Entry `i` of the composition is entry `inner i` of `outer`. -/
theorem get_comp {l m n : Nat} (outer : LookupMap m n) (inner : LookupMap l m) (i : Fin l) :
    (outer.comp inner).get i = outer.get (inner.get i) := by
  apply Fin.ext
  change (Buffer.ofFn l fun i =>
    outer.table.get (inner.get i).1 (by rw [table_size outer]; exact (inner.get i).2)).getNat! i.1 = _
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ (by simp),
    Buffer.Lemmas.get_ofFn]
  exact (getNat!_table_eq_get outer _ (inner.get i).2).symm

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
