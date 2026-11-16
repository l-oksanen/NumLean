module

public import NumLean.Storage.BufferBuild
public import NumLean.Storage.BufferBuildLemmas
public import NumLean.Storage.Internal.BufferBuild
public import NumLean.Storage.Internal.BufferBuildMap
public import NumLean.Storage.Internal.BufferBuildBlocks
public import NumLean.Mathlib.Data.Nat.All

/-!
# Packed lookup maps

`LookupMap m n` is a packed `Buffer UInt64` table of `m` entries below `n`, checkable at run time
(`LookupMap.Valid`, `mk?`), for the non-affine index maps (permutations, gathers) that a `Layout`
cannot express. Indices and offsets are `UInt64` (`UInt64.toUSize` is free on 64-bit targets), read as a
`Nat` with `Buffer.getNat!`; `LookupMap`, `Ragged` and `Bucketed` each carry one `valid` field, of a `Prop`
structure with named fields, which `mk?` decides with `Nat.decideForallFin`. `get` reads an entry, `ofFn` and `identity` build tables, and `Tensor.gather`
(`Tensor/Gather.lean`) uses a map to read a tensor.
-/

@[expose] public section

namespace NumLean
namespace Tensor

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

/-- Look up an in-range destination index. -/
def get (map : LookupMap m n) (i : Fin m) : Fin n :=
  ⟨map.table.getNat! i, map.valid.getNat!_lt i⟩

@[simp]
theorem get_val (map : LookupMap m n) (i : Fin m) :
    (map.get i).1 = map.table.getNat! i.1 := rfl

@[simp]
theorem get_bound (map : LookupMap m n) (i : Fin m) : (map.get i).1 < n :=
  (map.get i).2

/-- The packed lookup table of a function `f : Fin m → Fin n`.

The bound `n < 2 ^ 64` makes every source index representable as a `UInt64`. -/
def ofFn (m n : Nat) (f : Fin m → Fin n) (hn : n < 2 ^ 64) : LookupMap m n where
  table := Buffer.ofFn m fun i => (f i).1.toUInt64
  valid := by
    refine ⟨by simp, fun i => ?_⟩
    rw [Buffer.getNat!_eq, Buffer.get!_eq_getD, Buffer.getD_of_lt _ _ (by simp), Buffer.get_ofFn]
    rw [UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (f i).2 hn)]
    exact (f i).2

@[simp]
theorem ofFn_table (m n : Nat) (f : Fin m → Fin n) (hn : n < 2 ^ 64) :
    (ofFn m n f hn).table = Buffer.ofFn m fun i => (f i).1.toUInt64 := rfl

@[simp]
theorem get_ofFn (m n : Nat) (f : Fin m → Fin n) (hn : n < 2 ^ 64) (i : Fin m) :
    (ofFn m n f hn).get i = f i := by
  apply Fin.ext
  change (Buffer.ofFn m fun i => (f i).1.toUInt64).getNat! i.1 = (f i).1
  rw [Buffer.getNat!_eq, Buffer.get!_eq_getD, Buffer.getD_of_lt _ _ (by simp), Buffer.get_ofFn]
  exact UInt64.toNat_ofNat_of_lt' (Nat.lt_trans (f i).2 hn)

/-- The packed identity lookup table: `ofFn` of `id`. -/
def identity (n : Nat) (hn : n < 2 ^ 64) : LookupMap n n := ofFn n n id hn

@[simp]
theorem identity_table (n : Nat) (hn : n < 2 ^ 64) :
    (identity n hn).table = Buffer.ofFn n fun i => i.1.toUInt64 := rfl

@[simp]
theorem get_identity (n : Nat) (hn : n < 2 ^ 64) (i : Fin n) :
    (identity n hn).get i = i := get_ofFn n n id hn i

end LookupMap
end Tensor
end NumLean
