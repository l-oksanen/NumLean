module

public import NumLean.Data.Tensor.Lookup

@[expose] public section

namespace NumLean
namespace Tensor

namespace Bucketed

/-- The checkable certificate carried by stable bucket metadata. -/
def Certificate (nBuckets n : Nat) (keys permutation inverse offsets : USizeArray) : Prop :=
  keys.size = n ∧
  permutation.size = n ∧
  inverse.size = n ∧
  (∀ i : Fin n, (keys.get! i.1).toNat < nBuckets) ∧
  (∀ i : Fin n, (permutation.get! i.1).toNat < n) ∧
  (∀ i : Fin n, (inverse.get! i.1).toNat < n) ∧
  (∀ i : Fin n, (inverse.get! (permutation.get! i.1).toNat).toNat = i.1) ∧
  (∀ i : Fin n, (permutation.get! (inverse.get! i.1).toNat).toNat = i.1) ∧
  (∀ i j : Fin n, i.1 ≤ j.1 →
    (keys.get! (permutation.get! i.1).toNat).toNat ≤
      (keys.get! (permutation.get! j.1).toNat).toNat) ∧
  (∀ i j : Fin n, i.1 < j.1 →
    (keys.get! (permutation.get! i.1).toNat).toNat =
      (keys.get! (permutation.get! j.1).toNat).toNat →
    (permutation.get! i.1).toNat < (permutation.get! j.1).toNat) ∧
  offsets.size = nBuckets + 1 ∧
  (offsets.get! 0).toNat = 0 ∧
  (offsets.get! nBuckets).toNat = n ∧
  (∀ i : Fin (nBuckets + 1), (offsets.get! i.1).toNat ≤ n) ∧
  (∀ i j : Fin (nBuckets + 1), i.1 ≤ j.1 →
    (offsets.get! i.1).toNat ≤ (offsets.get! j.1).toNat) ∧
  (∀ bucket : Fin nBuckets, ∀ position : Fin n,
    ((offsets.get! bucket.1).toNat ≤ position.1 ∧
      position.1 < (offsets.get! (bucket.1 + 1)).toNat)
    ↔ (keys.get! (permutation.get! position.1).toNat).toNat = bucket.1)

instance certificateDecidable (nBuckets n : Nat) (keys permutation inverse offsets : USizeArray) :
    Decidable (Certificate nBuckets n keys permutation inverse offsets) := by
  unfold Certificate
  infer_instance

namespace Certificate

theorem keys_size (h : Certificate nBuckets n keys permutation inverse offsets) : keys.size = n := h.1
theorem permutation_size (h : Certificate nBuckets n keys permutation inverse offsets) :
    permutation.size = n := h.2.1
theorem inverse_size (h : Certificate nBuckets n keys permutation inverse offsets) : inverse.size = n :=
  h.2.2.1
theorem key_bound (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i : Fin n, (keys.get! i.1).toNat < nBuckets := h.2.2.2.1
theorem permutation_bound (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i : Fin n, (permutation.get! i.1).toNat < n := h.2.2.2.2.1
theorem inverse_bound (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i : Fin n, (inverse.get! i.1).toNat < n := h.2.2.2.2.2.1
theorem inverse_permutation (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i : Fin n, (inverse.get! (permutation.get! i.1).toNat).toNat = i.1 := h.2.2.2.2.2.2.1
theorem permutation_inverse (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i : Fin n, (permutation.get! (inverse.get! i.1).toNat).toNat = i.1 :=
  h.2.2.2.2.2.2.2.1
theorem sortedness (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i j : Fin n, i.1 ≤ j.1 →
      (keys.get! (permutation.get! i.1).toNat).toNat ≤
        (keys.get! (permutation.get! j.1).toNat).toNat := h.2.2.2.2.2.2.2.2.1
theorem stability (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i j : Fin n, i.1 < j.1 →
      (keys.get! (permutation.get! i.1).toNat).toNat =
        (keys.get! (permutation.get! j.1).toNat).toNat →
      (permutation.get! i.1).toNat < (permutation.get! j.1).toNat := h.2.2.2.2.2.2.2.2.2.1
theorem offsets_size (h : Certificate nBuckets n keys permutation inverse offsets) :
    offsets.size = nBuckets + 1 := h.2.2.2.2.2.2.2.2.2.2.1
theorem offsets_zero (h : Certificate nBuckets n keys permutation inverse offsets) :
    (offsets.get! 0).toNat = 0 := h.2.2.2.2.2.2.2.2.2.2.2.1
theorem offsets_end (h : Certificate nBuckets n keys permutation inverse offsets) :
    (offsets.get! nBuckets).toNat = n := h.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem offsets_bound (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i : Fin (nBuckets + 1), (offsets.get! i.1).toNat ≤ n := h.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem offsets_nondecreasing (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ i j : Fin (nBuckets + 1), i.1 ≤ j.1 →
      (offsets.get! i.1).toNat ≤ (offsets.get! j.1).toNat := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
theorem offset_span_iff (h : Certificate nBuckets n keys permutation inverse offsets) :
    ∀ bucket : Fin nBuckets, ∀ position : Fin n,
      ((offsets.get! bucket.1).toNat ≤ position.1 ∧
        position.1 < (offsets.get! (bucket.1 + 1)).toNat)
      ↔ (keys.get! (permutation.get! position.1).toNat).toNat = bucket.1 :=
  h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2

end Certificate

end Bucketed

/-- Proof-carrying metadata for a stable bucket ordering of `n` source elements. -/
structure Bucketed (nBuckets n : Nat) where
  /-- The original bucket key for every source element. -/
  keys : USizeArray
  /-- Packed map from sorted position to source position. -/
  permutation : USizeArray
  /-- Packed inverse map from source position to sorted position. -/
  inverse : USizeArray
  /-- CSR bucket boundaries in sorted-position space. -/
  offsets : USizeArray
  certificate : Bucketed.Certificate nBuckets n keys permutation inverse offsets

namespace Bucketed

/-- Check raw packed arrays before treating them as stable bucket metadata. -/
def mk? (nBuckets n : Nat) (keys permutation inverse offsets : USizeArray) :
    Option (Bucketed nBuckets n) :=
  if h : Certificate nBuckets n keys permutation inverse offsets then
    some { keys, permutation, inverse, offsets, certificate := h }
  else
    none

@[simp]
theorem mk?_eq_some (nBuckets n : Nat) (keys permutation inverse offsets : USizeArray)
    (h : Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets =
      some { keys, permutation, inverse, offsets, certificate := h } := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none (nBuckets n : Nat) (keys permutation inverse offsets : USizeArray)
    (h : ¬ Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets = none := by
  simp [mk?, h]

@[simp]
theorem inverse_permutation (bucketed : Bucketed nBuckets n) (i : Fin n) :
    (bucketed.inverse.get! (bucketed.permutation.get! i.1).toNat).toNat = i.1 :=
  bucketed.certificate.inverse_permutation i

@[simp]
theorem permutation_inverse (bucketed : Bucketed nBuckets n) (i : Fin n) :
    (bucketed.permutation.get! (bucketed.inverse.get! i.1).toNat).toNat = i.1 :=
  bucketed.certificate.permutation_inverse i

theorem sortedness (bucketed : Bucketed nBuckets n) (i j : Fin n) (h : i.1 ≤ j.1) :
    (bucketed.keys.get! (bucketed.permutation.get! i.1).toNat).toNat ≤
      (bucketed.keys.get! (bucketed.permutation.get! j.1).toNat).toNat :=
  bucketed.certificate.sortedness i j h

theorem stability (bucketed : Bucketed nBuckets n) (i j : Fin n) (hij : i.1 < j.1)
    (hkey : (bucketed.keys.get! (bucketed.permutation.get! i.1).toNat).toNat =
      (bucketed.keys.get! (bucketed.permutation.get! j.1).toNat).toNat) :
    (bucketed.permutation.get! i.1).toNat < (bucketed.permutation.get! j.1).toNat :=
  bucketed.certificate.stability i j hij hkey

theorem offset_span_iff (bucketed : Bucketed nBuckets n) (bucket : Fin nBuckets)
    (position : Fin n) :
    ((bucketed.offsets.get! bucket.1).toNat ≤ position.1 ∧
      position.1 < (bucketed.offsets.get! (bucket.1 + 1)).toNat)
    ↔ (bucketed.keys.get! (bucketed.permutation.get! position.1).toNat).toNat = bucket.1 :=
  bucketed.certificate.offset_span_iff bucket position

/-- The size, endpoints, bounds, and monotonicity certificate of the packed CSR offsets. -/
theorem offsets_valid (bucketed : Bucketed nBuckets n) :
    bucketed.offsets.size = nBuckets + 1 ∧
    (bucketed.offsets.get! 0).toNat = 0 ∧
    (bucketed.offsets.get! nBuckets).toNat = n ∧
    (∀ i : Fin (nBuckets + 1), (bucketed.offsets.get! i.1).toNat ≤ n) ∧
    (∀ i j : Fin (nBuckets + 1), i.1 ≤ j.1 →
      (bucketed.offsets.get! i.1).toNat ≤ (bucketed.offsets.get! j.1).toNat) := by
  exact ⟨bucketed.certificate.offsets_size, bucketed.certificate.offsets_zero,
    bucketed.certificate.offsets_end, bucketed.certificate.offsets_bound,
    bucketed.certificate.offsets_nondecreasing⟩

/-- The certified packed source map from sorted positions to original positions. -/
def sourceMap (bucketed : Bucketed nBuckets n) : LookupMap n n where
  table := bucketed.permutation
  table_size := bucketed.certificate.permutation_size
  table_bound := bucketed.certificate.permutation_bound

@[simp]
theorem sourceMap_get (bucketed : Bucketed nBuckets n) (i : Fin n) :
    (bucketed.sourceMap.get i).1 = (bucketed.permutation.get! i.1).toNat := rfl

end Bucketed
end Tensor
end NumLean
