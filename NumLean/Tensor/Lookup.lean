module

public import NumLean.Storage.Buffer.Build
public import NumLean.Storage.Buffer.BuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Mathlib.Data.Nat.All
public import NumLean.Storage.IndexArray

/-!
# Checked index tables: lookup maps and offsets

`LookupMap m n` is a packed `Buffer UInt64` table of `m` entries below `n`, checkable at run time
(`LookupMap.Valid`, `mk?`), for the non-affine index maps (permutations, gathers) that a `Layout`
cannot express. Indices and offsets are `UInt64` (`UInt64.toUSize` is free on 64-bit targets), read as a
`Nat` with `Buffer.getNat!`; `LookupMap`, `Ragged` and `Bucketed` each carry one `valid` field, of a `Prop`
structure with named fields, which `mk?` decides with `Nat.decideForallFin`. `get` reads an entry, `ofFn` and `identity` build tables, `comp` composes two maps (`get_comp`), and `Tensor.gather`
(`Tensor/Indirect.lean`) uses a map to read a tensor.

`Offsets nSegments nValues` is the table of the boundaries of `nSegments` consecutive segments of `nValues` values: an
`IndexArray (nSegments + 1)` that is `IndexArray.OffsetsValid nValues` (the one definition of valid offsets, whatever the
storage of the array) and whose last entry is `nValues`. `Offsets.mk?` checks a table with the compiled test
`IndexArray.isOffsetsValid` and one read, and `start`/`finish` are the first and the past-the-end position of a segment.

The theorems are in `Tensor/LookupLemmas.lean`, in the namespace `Tensor.Lemmas`: for `LookupMap`
`mk?_eq_some`, `mk?_eq_none`, `table_size`, `get_val`, `get_bound`, `ofFn_table`, `get_ofFn`, `identity_table`,
`get_identity`, `getNat!_table_eq_get`, `get_comp`, and for `Offsets` (namespace `Tensor.Lemmas.Offsets`) `mk?_eq_some`,
`mk?_eq_none`, `start_eq`, `finish_eq`, `getElem_zero`, `getElem_le_getElem`, `getElem_le`, `start_le_finish`, `finish_le`.
-/

@[expose] public section

namespace NumLean.Tensor

namespace LookupMap

/-- The runtime-checkable conditions for a packed lookup table: `m` entries, all below `n`. -/
@[mk_iff]
structure Valid (m n : Nat) (table : Buffer UInt64) : Prop where
  size_eq : table.size = m
  getNat!_lt : ∀ i : Fin m, table.getNat! i < n

/-- The compiler does not specialise the body of an `instance` declaration, which would leave the
`Buffer.getNat!` of the checker generic (a boxed `UInt64` and a call per element), so the decision
procedure is a `def` and the instance only names it. The `∀` is decided by the `Nat.all` loop
(`Nat.decideForallFin`), not by core's `Nat.decidableForallFin`, which calls the test through a
closure. -/
def decideValid (m n : Nat) (table : Buffer UInt64) : Decidable (Valid m n table) :=
  haveI := Nat.decideForallFin m fun i => table.getNat! i < n
  decidable_of_iff' _ (valid_iff m n table)

end LookupMap

/-- A rank-one lookup map stored as a packed table.

`Layout` intentionally remains the affine offset/stride representation used by tensor kernels.
This type represents the distinct, non-affine case needed for permutations and gathers. -/
structure LookupMap (m n : Nat) where
  table : Buffer UInt64
  valid : LookupMap.Valid m n table

namespace LookupMap

instance validDecidable (m n : Nat) (table : Buffer UInt64) : Decidable (Valid m n table) :=
  decideValid m n table

/-- Check a packed table before using it as a lookup map. -/
def mk? (m n : Nat) (table : Buffer UInt64) : Option (LookupMap m n) :=
  if h : Valid m n table then
    some { table, valid := h }
  else
    none

/-- Look up an in-range destination index. -/
def get (map : LookupMap m n) (i : Fin m) : Fin n :=
  ⟨map.table.getNat! i, map.valid.getNat!_lt i⟩

/-- The packed lookup table of a function `f : Fin m → Fin n`.

The bound `n < 2 ^ 64` makes every source index representable as a `UInt64`. -/
def ofFn (m n : Nat) (f : Fin m → Fin n) (hn : n < 2 ^ 64) : LookupMap m n where
  table := Buffer.ofFn m fun i => (f i).1.toUInt64
  valid := by
    refine ⟨by simp, fun i => ?_⟩
    rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ (by simp), Buffer.Lemmas.get_ofFn]
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (f i).2 hn)]
    exact (f i).2

/-- The packed identity lookup table: `ofFn` of `id`. -/
def identity (n : Nat) (hn : n < 2 ^ 64) : LookupMap n n := ofFn n n id hn

/-- The composition `i ↦ outer (inner i)` of two lookup maps. Its table is built directly, one word of the table
of `outer` per entry of `inner` (`Buffer.ofFn`), with no bound on `n`: the words are those of `outer`. -/
def comp {l m n : Nat} (outer : LookupMap m n) (inner : LookupMap l m) : LookupMap l n where
  table := Buffer.ofFn l fun i =>
    outer.table.get (inner.get i).1 (by rw [outer.valid.size_eq]; exact (inner.get i).2)
  valid := by
    refine ⟨by simp, fun i => ?_⟩
    rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ (by simp),
      Buffer.Lemmas.get_ofFn]
    have h := outer.valid.getNat!_lt (inner.get i)
    rwa [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD,
      Buffer.Lemmas.getD_of_lt _ _ (by rw [outer.valid.size_eq]; exact (inner.get i).2)] at h
end LookupMap

/-- The offsets of `nSegments` consecutive segments of `nValues` values: `nSegments + 1` valid offsets
(`IndexArray.OffsetsValid nValues`: the first is `0`, they do not decrease, none is above `nValues`) whose last
entry is `nValues`. Segment `i` is the positions `start i ≤ k < finish i`, and the segments cover all `nValues`
positions. The storage of the table is any storage of an `IndexArray`. -/
structure Offsets (nSegments nValues : Nat) where
  /-- The boundaries of the segments: entry `i` is the position where segment `i` starts. -/
  table : IndexArray (nSegments + 1)
  valid : table.OffsetsValid nValues
  getElem_last : table[nSegments] = nValues

namespace Offsets

/-- Check a table before using it as offsets: it is `IndexArray.OffsetsValid nValues`, decided by the compiled test
`IndexArray.isOffsetsValid`, and its last entry is `nValues` (one read). Its meaning is `Lemmas.Offsets.mk?_eq_some`
and `Lemmas.Offsets.mk?_eq_none`. -/
def mk? {nSegments : Nat} (nValues : Nat) (table : IndexArray (nSegments + 1)) :
    Option (Offsets nSegments nValues) :=
  if h : table.OffsetsValid nValues then
    if hl : table[nSegments] = nValues then some ⟨table, h, hl⟩ else none
  else none

/-- The position where segment `i` starts: entry `i` of the table. -/
def start {nSegments nValues : Nat} (o : Offsets nSegments nValues) (i : Fin nSegments) : Nat :=
  o.table[i.castSucc]

/-- The position where segment `i` ends (the start of the next one): entry `i + 1` of the table. -/
def finish {nSegments nValues : Nat} (o : Offsets nSegments nValues) (i : Fin nSegments) : Nat :=
  o.table[i.succ]

end Offsets

end NumLean.Tensor
