module

public import NumLean.Data.ScalarArrays

@[expose] public section

namespace NumLean
namespace Tensor

/-- A stack-safe Boolean check for a bounded universal quantifier.

`Nat.all` is compiled through its `allTR` csimp implementation, unlike the core decidable
instance for `∀ i : Fin n`, which recursively builds a proof term of depth `n`. -/
theorem nat_all_eq_true_iff_forall_fin {n : Nat} (p : Fin n → Prop)
    [∀ i, Decidable (p i)] :
    Nat.all n (fun i hi => decide (p ⟨i, hi⟩)) = true ↔ ∀ i, p i := by
  rw [Nat.all_eq_finRange_all]
  simp only [List.all_eq_true, decide_eq_true_eq]
  constructor
  · intro h i
    simpa using h i (by simp)
  · intro h i _
    simpa using h i

/-- The `Decidable` instance for a bounded universal quantifier backed by tail-recursive
`Nat.all`. -/
def decidableForallFin (p : Fin n → Prop) [∀ i, Decidable (p i)] : Decidable (∀ i, p i) :=
  decidable_of_iff
    (Nat.all n (fun i hi => decide (p ⟨i, hi⟩)) = true)
    (nat_all_eq_true_iff_forall_fin p)

/-- A rank-one lookup map stored as a packed table.

`Layout` intentionally remains the affine offset/stride representation used by tensor kernels.
This type represents the distinct, non-affine case needed for permutations and gathers. -/
structure LookupMap (m n : Nat) where
  table : USizeArray
  table_size : table.size = m
  table_bound : ∀ i : Fin m, (table.get! i.1).toNat < n

namespace LookupMap

/-- The runtime-checkable conditions for a packed lookup table. -/
def Valid (m n : Nat) (table : USizeArray) : Prop :=
  table.size = m ∧ ∀ i : Fin m, (table.get! i.1).toNat < n

instance validDecidable (m n : Nat) (table : USizeArray) : Decidable (Valid m n table) := by
  apply decidable_of_iff
    (table.size = m ∧ Nat.all m (fun i hi =>
      decide ((table.get! i).toNat < n)) = true)
  unfold Valid
  constructor
  · rintro ⟨hsize, hbound⟩
    exact ⟨hsize, (nat_all_eq_true_iff_forall_fin (n := m) fun i =>
      (table.get! i.1).toNat < n).mp hbound⟩
  · rintro ⟨hsize, hbound⟩
    exact ⟨hsize, (nat_all_eq_true_iff_forall_fin (n := m) fun i =>
      (table.get! i.1).toNat < n).mpr hbound⟩

/-- Check a packed table before using it as a lookup map. -/
def mk? (m n : Nat) (table : USizeArray) : Option (LookupMap m n) :=
  if h : Valid m n table then
    some { table, table_size := h.1, table_bound := h.2 }
  else
    none

@[simp]
theorem mk?_eq_some (m n : Nat) (table : USizeArray) (h : Valid m n table) :
    mk? m n table = some { table, table_size := h.1, table_bound := h.2 } := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none (m n : Nat) (table : USizeArray) (h : ¬ Valid m n table) :
    mk? m n table = none := by
  simp [mk?, h]

/-- Look up an in-range destination index. -/
def get (map : LookupMap m n) (i : Fin m) : Fin n :=
  ⟨(map.table.get! i.1).toNat, map.table_bound i⟩

@[simp]
theorem table_size_eq (map : LookupMap m n) : map.table.size = m :=
  map.table_size

@[simp]
theorem get_val (map : LookupMap m n) (i : Fin m) :
    (map.get i).1 = (map.table.get! i.1).toNat := rfl

@[simp]
theorem get_bound (map : LookupMap m n) (i : Fin m) : (map.get i).1 < n :=
  (map.get i).2

/-- The packed identity lookup table.

The bound is the native byte-capacity condition for the packed `USize` table; it also implies
that every source index is representable in `USize`. -/
def identity (n : Nat) (hn : USizeArray.FitsByteCapacity n) : LookupMap n n where
  table := USizeArray.iota n hn
  table_size := USizeArray.size_iota n hn
  table_bound := by
    intro i
    rw [USizeArray.get!_iota n hn i.1 i.2]
    have hn' : n < USize.size := by
      unfold USizeArray.FitsByteCapacity at hn
      omega
    change i.1 % (2 ^ System.Platform.numBits) < n
    rw [Nat.mod_eq_of_lt (Nat.lt_trans i.2 hn')]
    exact i.2

@[simp]
theorem identity_table (n : Nat) (hn : USizeArray.FitsByteCapacity n) :
    (identity n hn).table = USizeArray.iota n hn := rfl

@[simp]
theorem get_identity (n : Nat) (hn : USizeArray.FitsByteCapacity n) (i : Fin n) :
    (identity n hn).get i = i := by
  apply Fin.ext
  change ((USizeArray.iota n hn).get! i.1).toNat = i.1
  rw [USizeArray.get!_iota n hn i.1 i.2]
  have hn' : n < USize.size := by
    unfold USizeArray.FitsByteCapacity at hn
    omega
  change i.1 % (2 ^ System.Platform.numBits) = i.1
  exact Nat.mod_eq_of_lt (Nat.lt_trans i.2 hn')

end LookupMap
end Tensor
end NumLean
