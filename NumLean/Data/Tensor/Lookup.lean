module

public import NumLean.Data.Buffer.InPlace
public import NumLean.Data.Idx
public import NumLean.Mathlib.Data.Nat.All

@[expose] public section

namespace NumLean
namespace Tensor

/-- A rank-one lookup map stored as a packed table.

`Layout` intentionally remains the affine offset/stride representation used by tensor kernels.
This type represents the distinct, non-affine case needed for permutations and gathers. -/
structure LookupMap (m n : Nat) where
  table : Buffer UInt64
  table_size : table.size = m
  table_bound : ∀ i : Fin m, table.getNat! i.1 < n

namespace LookupMap

/-- The runtime-checkable conditions for a packed lookup table. -/
def Valid (m n : Nat) (table : Buffer UInt64) : Prop :=
  table.size = m ∧ ∀ i : Fin m, table.getNat! i.1 < n

/-- The compiler does not specialise the body of an `instance` declaration, which would leave the
`Buffer.getNat!` of the checker generic (a boxed `UInt64` and a call per element), so the decision
procedure is a `def` and the instance only names it. -/
def decideValid (m n : Nat) (table : Buffer UInt64) : Decidable (Valid m n table) := by
  apply decidable_of_iff
    (table.size = m ∧ Nat.all m (fun i hi =>
      decide (table.getNat! i < n)) = true)
  unfold Valid
  constructor
  · rintro ⟨hsize, hbound⟩
    exact ⟨hsize, (Nat.all_eq_true_iff_forall_fin (n := m) fun i =>
      table.getNat! i.1 < n).mp hbound⟩
  · rintro ⟨hsize, hbound⟩
    exact ⟨hsize, (Nat.all_eq_true_iff_forall_fin (n := m) fun i =>
      table.getNat! i.1 < n).mpr hbound⟩

instance validDecidable (m n : Nat) (table : Buffer UInt64) : Decidable (Valid m n table) :=
  decideValid m n table

/-- Check a packed table before using it as a lookup map. -/
def mk? (m n : Nat) (table : Buffer UInt64) : Option (LookupMap m n) :=
  if h : Valid m n table then
    some { table, table_size := h.1, table_bound := h.2 }
  else
    none

@[simp]
theorem mk?_eq_some (m n : Nat) (table : Buffer UInt64) (h : Valid m n table) :
    mk? m n table = some { table, table_size := h.1, table_bound := h.2 } := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none (m n : Nat) (table : Buffer UInt64) (h : ¬ Valid m n table) :
    mk? m n table = none := by
  simp [mk?, h]

/-- Look up an in-range destination index. -/
def get (map : LookupMap m n) (i : Fin m) : Fin n :=
  ⟨map.table.getNat! i.1, map.table_bound i⟩

attribute [simp] LookupMap.table_size

@[simp]
theorem get_val (map : LookupMap m n) (i : Fin m) :
    (map.get i).1 = map.table.getNat! i.1 := rfl

@[simp]
theorem get_bound (map : LookupMap m n) (i : Fin m) : (map.get i).1 < n :=
  (map.get i).2

/-- The packed identity lookup table.

The bound `n < 2 ^ 64` makes every source index representable as a `UInt64`. -/
def identity (n : Nat) (hn : n < 2 ^ 64) : LookupMap n n where
  table := Buffer.ofFn n fun i => i.1.toUInt64
  table_size := by simp
  table_bound := by
    intro i
    rw [Buffer.getNat!_eq, Buffer.get!_eq_getD, Buffer.getD_of_lt _ _ (by simp), Buffer.get_ofFn]
    rw [UInt64.toNat_toUInt64_of_lt (Nat.lt_trans i.2 hn)]
    exact i.2

@[simp]
theorem identity_table (n : Nat) (hn : n < 2 ^ 64) :
    (identity n hn).table = Buffer.ofFn n fun i => i.1.toUInt64 := rfl

@[simp]
theorem get_identity (n : Nat) (hn : n < 2 ^ 64) (i : Fin n) :
    (identity n hn).get i = i := by
  apply Fin.ext
  change (Buffer.ofFn n fun i => i.1.toUInt64).getNat! i.1 = i.1
  rw [Buffer.getNat!_eq, Buffer.get!_eq_getD, Buffer.getD_of_lt _ _ (by simp), Buffer.get_ofFn]
  exact UInt64.toNat_toUInt64_of_lt (Nat.lt_trans i.2 hn)

end LookupMap
end Tensor
end NumLean
