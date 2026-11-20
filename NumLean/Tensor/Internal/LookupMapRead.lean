module

public import NumLean.Storage.IndexIntegerLemmas
public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas

/-!
# Reading the table of a lookup map as `USize` positions

The table of a `LookupMap m n` is a `Buffer UInt64` of `m` entries, each below `n`. A loop over the positions
`p < m` of a store reads `perm[p]` as a `USize` position of a store of `n` entries, with the bound carried in the
type, so that no read of the source needs a fact that the logic does not see:

* `uget_table_lt`: an entry of the table is below `n`;
* `sourceAt`: the source position of `p`, `perm[p]`, as a `USize` below `n` (it needs `n < USize.size`);
* `toNat_sourceAt`: `sourceAt` reads `perm.get`.
-/

@[expose] public section

namespace NumLean

namespace Tensor.LookupMap.Internal

open NumLean.Tensor.Lemmas NumLean.Tensor.Lemmas.LookupMap

open IndexInteger

variable {m n : Nat}

/-- An entry of the table of a lookup map is below its target size. -/
theorem uget_table_lt (map : LookupMap m n) (p : USize) (hp : p.toNat < map.table.size) :
    (map.table.uget p hp).toNat < n := by
  have h := map.valid.getNat!_lt ⟨p.toNat, by rw [← (Tensor.Lemmas.LookupMap.table_size map)]; exact hp⟩
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ hp] at h
  rw [Buffer.Lemmas.uget_eq_get]
  exact h

/-- The source position of the position `p`, `perm[p]`, as a `USize` below `n`. -/
@[inline] def sourceAt (perm : LookupMap m n) (hn : n < USize.size) (p : USize) (hp : p.toNat < m) :
    { src : USize // src.toNat < n } :=
  have hpt : p.toNat < perm.table.size := by rw [(Tensor.Lemmas.LookupMap.table_size perm)]; exact hp
  let w := perm.table.uget p hpt
  have hw : w.toNat < n := uget_table_lt perm p hpt
  ⟨w.toUSize, by
    have e : w.toUSize.toNat = w.toNat :=
      toNat_toUSize (ι := UInt64) w (show w.toNat < USize.size by omega)
    rw [e]
    exact hw⟩

/-- The source position read by `sourceAt` at the position `p` is `perm.get p`. -/
theorem toNat_sourceAt (perm : LookupMap m n) (hn : n < USize.size) (p : USize) (hp : p.toNat < m) :
    (sourceAt perm hn p hp).1.toNat = (perm.get ⟨p.toNat, hp⟩).1 := by
  have hpt : p.toNat < perm.table.size := by rw [(Tensor.Lemmas.LookupMap.table_size perm)]; exact hp
  have hw := uget_table_lt perm p hpt
  simp only [sourceAt, LookupMap.get_val]
  rw [show (perm.table.uget p hpt).toUSize.toNat = (perm.table.uget p hpt).toNat from
    toNat_toUSize (ι := UInt64) _ (by show (perm.table.uget p hpt).toNat < USize.size; omega)]
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ hpt, ← Buffer.Lemmas.uget_eq_get]

end Tensor.LookupMap.Internal

end NumLean
