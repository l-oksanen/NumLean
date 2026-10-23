module

public import NumLean.Data.Tensor.Gather
public import NumLean.Data.Tensor.Ragged
import Mathlib.Order.Monotone.Basic

@[expose] public section

namespace NumLean
namespace Tensor

namespace Bucketed

/-- The checkable certificate carried by stable bucket metadata. -/
def Certificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) : Prop :=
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

/-- The compiler does not specialise the body of an `instance` declaration, which would leave the
`Buffer.get!` of the checker generic (a boxed `UInt64` and a call per element), so the decision
procedure is a `def` and the instance only names it. -/
def decideCertificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (Certificate nBuckets n keys permutation inverse offsets) := by
  unfold Certificate
  infer_instance

instance certificateDecidable (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (Certificate nBuckets n keys permutation inverse offsets) :=
  decideCertificate nBuckets n keys permutation inverse offsets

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
  keys : Buffer UInt64
  /-- Packed map from sorted position to source position. -/
  permutation : Buffer UInt64
  /-- Packed inverse map from source position to sorted position. -/
  inverse : Buffer UInt64
  /-- CSR bucket boundaries in sorted-position space. -/
  offsets : Buffer UInt64
  certificate : Bucketed.Certificate nBuckets n keys permutation inverse offsets

namespace Bucketed

/-- Check raw packed arrays before treating them as stable bucket metadata. -/
def mk? (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Option (Bucketed nBuckets n) :=
  if h : Certificate nBuckets n keys permutation inverse offsets then
    some { keys, permutation, inverse, offsets, certificate := h }
  else
    none

@[simp]
theorem mk?_eq_some (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64)
    (h : Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets =
      some { keys, permutation, inverse, offsets, certificate := h } := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64)
    (h : ¬ Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets = none := by
  simp [mk?, h]

/-- The linear-time local checks sufficient to establish a stable-bucket certificate.

Unlike `Certificate`, this uses only adjacent sorted positions and adjacent equal-key source
positions.  The CSR clauses check the lower and upper boundary of every bucket span. -/
def LinearCertificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) : Prop :=
  keys.size = n ∧
  permutation.size = n ∧
  inverse.size = n ∧
  (∀ i : Fin n, (keys.get! i.1).toNat < nBuckets) ∧
  (∀ i : Fin n, (permutation.get! i.1).toNat < n) ∧
  (∀ i : Fin n, (inverse.get! i.1).toNat < n) ∧
  (∀ i : Fin n, (inverse.get! (permutation.get! i.1).toNat).toNat = i.1) ∧
  (∀ i : Fin n, (permutation.get! (inverse.get! i.1).toNat).toNat = i.1) ∧
  (∀ i : Fin (n - 1),
    (keys.get! (permutation.get! i.1).toNat).toNat ≤
      (keys.get! (permutation.get! (i.1 + 1)).toNat).toNat) ∧
  (∀ i : Fin (n - 1),
    (keys.get! (permutation.get! i.1).toNat).toNat =
      (keys.get! (permutation.get! (i.1 + 1)).toNat).toNat →
    (permutation.get! i.1).toNat < (permutation.get! (i.1 + 1)).toNat) ∧
  offsets.size = nBuckets + 1 ∧
  (offsets.get! 0).toNat = 0 ∧
  (offsets.get! nBuckets).toNat = n ∧
  (∀ i : Fin (nBuckets + 1), (offsets.get! i.1).toNat ≤ n) ∧
  (∀ i : Fin nBuckets,
    (offsets.get! i.1).toNat ≤ (offsets.get! (i.1 + 1)).toNat) ∧
  (∀ bucket : Fin nBuckets,
    ((offsets.get! bucket.1).toNat = 0 ∨
      (keys.get! (permutation.get! ((offsets.get! bucket.1).toNat - 1)).toNat).toNat < bucket.1) ∧
    ((offsets.get! bucket.1).toNat = n ∨ bucket.1 ≤
      (keys.get! (permutation.get! (offsets.get! bucket.1).toNat).toNat).toNat) ∧
    ((offsets.get! (bucket.1 + 1)).toNat = 0 ∨
      (keys.get! (permutation.get! ((offsets.get! (bucket.1 + 1)).toNat - 1)).toNat).toNat ≤ bucket.1) ∧
    ((offsets.get! (bucket.1 + 1)).toNat = n ∨ bucket.1 <
      (keys.get! (permutation.get! (offsets.get! (bucket.1 + 1)).toNat).toNat).toNat))

/-- Stack-safe executable presentation of `LinearCertificate`.

Each bounded universal is represented by `Nat.all`, whose runtime implementation is tail
recursive.  The accompanying equivalence keeps `LinearCertificate` as the public proposition
and lets the checked constructor retain its proof-carrying interface. -/
def LinearCertificateChecked (nBuckets n : Nat)
    (keys permutation inverse offsets : Buffer UInt64) : Prop :=
  keys.size = n ∧
  permutation.size = n ∧
  inverse.size = n ∧
  Nat.all n (fun i _ => decide ((keys.get! i).toNat < nBuckets)) = true ∧
  Nat.all n (fun i _ => decide ((permutation.get! i).toNat < n)) = true ∧
  Nat.all n (fun i _ => decide ((inverse.get! i).toNat < n)) = true ∧
  Nat.all n (fun i _ => decide
    ((inverse.get! (permutation.get! i).toNat).toNat = i)) = true ∧
  Nat.all n (fun i _ => decide
    ((permutation.get! (inverse.get! i).toNat).toNat = i)) = true ∧
  Nat.all (n - 1) (fun i _ => decide
    ((keys.get! (permutation.get! i).toNat).toNat ≤
      (keys.get! (permutation.get! (i + 1)).toNat).toNat)) = true ∧
  Nat.all (n - 1) (fun i _ => decide
    ((keys.get! (permutation.get! i).toNat).toNat =
      (keys.get! (permutation.get! (i + 1)).toNat).toNat →
    (permutation.get! i).toNat < (permutation.get! (i + 1)).toNat)) = true ∧
  offsets.size = nBuckets + 1 ∧
  (offsets.get! 0).toNat = 0 ∧
  (offsets.get! nBuckets).toNat = n ∧
  Nat.all (nBuckets + 1) (fun i _ => decide ((offsets.get! i).toNat ≤ n)) = true ∧
  Nat.all nBuckets (fun i _ => decide
    ((offsets.get! i).toNat ≤ (offsets.get! (i + 1)).toNat)) = true ∧
  Nat.all nBuckets (fun bucket _ => decide
    (((offsets.get! bucket).toNat = 0 ∨
      (keys.get! (permutation.get! ((offsets.get! bucket).toNat - 1)).toNat).toNat < bucket) ∧
    ((offsets.get! bucket).toNat = n ∨ bucket ≤
      (keys.get! (permutation.get! (offsets.get! bucket).toNat).toNat).toNat) ∧
    ((offsets.get! (bucket + 1)).toNat = 0 ∨
      (keys.get! (permutation.get! ((offsets.get! (bucket + 1)).toNat - 1)).toNat).toNat ≤ bucket) ∧
    ((offsets.get! (bucket + 1)).toNat = n ∨ bucket <
      (keys.get! (permutation.get! (offsets.get! (bucket + 1)).toNat).toNat).toNat))) = true

theorem linearCertificateChecked_iff (nBuckets n : Nat)
    (keys permutation inverse offsets : Buffer UInt64) :
    LinearCertificateChecked nBuckets n keys permutation inverse offsets ↔
      LinearCertificate nBuckets n keys permutation inverse offsets := by
  unfold LinearCertificateChecked LinearCertificate
  constructor
  · rintro ⟨hkeys, hpermutation, hinverse, hkeyBound, hpermutationBound, hinverseBound,
      hinversePermutation, hpermutationInverse, hadjacentSorted, hadjacentStable, hoffsets,
      hoffsetsZero, hoffsetsEnd, hoffsetsBound, hoffsetsAdjacent, hboundaries⟩
    refine ⟨hkeys, hpermutation, hinverse,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hoffsets, hoffsetsZero, hoffsetsEnd, ?_, ?_, ?_⟩
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (keys.get! i.1).toNat < nBuckets).mp hkeyBound
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (permutation.get! i.1).toNat < n).mp hpermutationBound
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (inverse.get! i.1).toNat < n).mp hinverseBound
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (inverse.get! (permutation.get! i.1).toNat).toNat = i.1).mp hinversePermutation
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (permutation.get! (inverse.get! i.1).toNat).toNat = i.1).mp hpermutationInverse
    · exact (nat_all_eq_true_iff_forall_fin (n := n - 1) fun i =>
        (keys.get! (permutation.get! i.1).toNat).toNat ≤
          (keys.get! (permutation.get! (i.1 + 1)).toNat).toNat).mp hadjacentSorted
    · exact (nat_all_eq_true_iff_forall_fin (n := n - 1) fun i =>
        (keys.get! (permutation.get! i.1).toNat).toNat =
          (keys.get! (permutation.get! (i.1 + 1)).toNat).toNat →
        (permutation.get! i.1).toNat < (permutation.get! (i.1 + 1)).toNat).mp hadjacentStable
    · exact (nat_all_eq_true_iff_forall_fin (n := nBuckets + 1) fun i =>
        (offsets.get! i.1).toNat ≤ n).mp hoffsetsBound
    · exact (nat_all_eq_true_iff_forall_fin (n := nBuckets) fun i =>
        (offsets.get! i.1).toNat ≤ (offsets.get! (i.1 + 1)).toNat).mp hoffsetsAdjacent
    · exact (nat_all_eq_true_iff_forall_fin (n := nBuckets) fun bucket =>
        ((offsets.get! bucket.1).toNat = 0 ∨
          (keys.get! (permutation.get! ((offsets.get! bucket.1).toNat - 1)).toNat).toNat < bucket.1) ∧
        ((offsets.get! bucket.1).toNat = n ∨ bucket.1 ≤
          (keys.get! (permutation.get! (offsets.get! bucket.1).toNat).toNat).toNat) ∧
        ((offsets.get! (bucket.1 + 1)).toNat = 0 ∨
          (keys.get! (permutation.get! ((offsets.get! (bucket.1 + 1)).toNat - 1)).toNat).toNat ≤ bucket.1) ∧
        ((offsets.get! (bucket.1 + 1)).toNat = n ∨ bucket.1 <
          (keys.get! (permutation.get! (offsets.get! (bucket.1 + 1)).toNat).toNat).toNat)).mp hboundaries
  · rintro ⟨hkeys, hpermutation, hinverse, hkeyBound, hpermutationBound, hinverseBound,
      hinversePermutation, hpermutationInverse, hadjacentSorted, hadjacentStable, hoffsets,
      hoffsetsZero, hoffsetsEnd, hoffsetsBound, hoffsetsAdjacent, hboundaries⟩
    refine ⟨hkeys, hpermutation, hinverse,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, hoffsets, hoffsetsZero, hoffsetsEnd, ?_, ?_, ?_⟩
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (keys.get! i.1).toNat < nBuckets).mpr hkeyBound
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (permutation.get! i.1).toNat < n).mpr hpermutationBound
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (inverse.get! i.1).toNat < n).mpr hinverseBound
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (inverse.get! (permutation.get! i.1).toNat).toNat = i.1).mpr hinversePermutation
    · exact (nat_all_eq_true_iff_forall_fin (n := n) fun i =>
        (permutation.get! (inverse.get! i.1).toNat).toNat = i.1).mpr hpermutationInverse
    · exact (nat_all_eq_true_iff_forall_fin (n := n - 1) fun i =>
        (keys.get! (permutation.get! i.1).toNat).toNat ≤
          (keys.get! (permutation.get! (i.1 + 1)).toNat).toNat).mpr hadjacentSorted
    · exact (nat_all_eq_true_iff_forall_fin (n := n - 1) fun i =>
        (keys.get! (permutation.get! i.1).toNat).toNat =
          (keys.get! (permutation.get! (i.1 + 1)).toNat).toNat →
        (permutation.get! i.1).toNat < (permutation.get! (i.1 + 1)).toNat).mpr hadjacentStable
    · exact (nat_all_eq_true_iff_forall_fin (n := nBuckets + 1) fun i =>
        (offsets.get! i.1).toNat ≤ n).mpr hoffsetsBound
    · exact (nat_all_eq_true_iff_forall_fin (n := nBuckets) fun i =>
        (offsets.get! i.1).toNat ≤ (offsets.get! (i.1 + 1)).toNat).mpr hoffsetsAdjacent
    · exact (nat_all_eq_true_iff_forall_fin (n := nBuckets) fun bucket =>
        ((offsets.get! bucket.1).toNat = 0 ∨
          (keys.get! (permutation.get! ((offsets.get! bucket.1).toNat - 1)).toNat).toNat < bucket.1) ∧
        ((offsets.get! bucket.1).toNat = n ∨ bucket.1 ≤
          (keys.get! (permutation.get! (offsets.get! bucket.1).toNat).toNat).toNat) ∧
        ((offsets.get! (bucket.1 + 1)).toNat = 0 ∨
          (keys.get! (permutation.get! ((offsets.get! (bucket.1 + 1)).toNat - 1)).toNat).toNat ≤ bucket.1) ∧
        ((offsets.get! (bucket.1 + 1)).toNat = n ∨ bucket.1 <
          (keys.get! (permutation.get! (offsets.get! (bucket.1 + 1)).toNat).toNat).toNat)).mpr hboundaries

/-- The decision procedure of the instance of the same name, as a `def` (see `decideCertificate`). -/
def decideLinearCertificate (nBuckets n : Nat)
    (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (LinearCertificate nBuckets n keys permutation inverse offsets) := by
  let _ : Decidable (LinearCertificateChecked nBuckets n keys permutation inverse offsets) := by
    unfold LinearCertificateChecked
    infer_instance
  exact decidable_of_iff
    (LinearCertificateChecked nBuckets n keys permutation inverse offsets)
    (linearCertificateChecked_iff nBuckets n keys permutation inverse offsets)

instance linearCertificateDecidable (nBuckets n : Nat)
    (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (LinearCertificate nBuckets n keys permutation inverse offsets) :=
  decideLinearCertificate nBuckets n keys permutation inverse offsets

private theorem le_of_adjacent_le {f : Nat → Nat} {i j : Nat}
    (hstep : ∀ k, i ≤ k → k < j → f k ≤ f (k + 1)) (hij : i ≤ j) : f i ≤ f j := by
  revert hstep
  induction j, hij using Nat.le_induction with
  | base =>
    intro _
    exact le_rfl
  | succ k hk ih =>
    intro hstep
    exact (ih (fun l hil hlt => hstep l hil (by omega))).trans
      (hstep k (by omega) (by omega))

private theorem lt_of_adjacent_lt {f : Nat → Nat} {i j : Nat}
    (hstep : ∀ k, i ≤ k → k < j → f k < f (k + 1)) (hij : i < j) : f i < f j := by
  revert hstep
  refine Nat.le_induction ?_ ?_ j (Nat.succ_le_iff.mpr hij)
  · intro hstep
    simpa using hstep i le_rfl (by omega)
  · intro k hk ih hstep
    exact (ih (fun l hil hlt => hstep l hil (by omega))).trans
      (hstep k (by omega) (by omega))

theorem LinearCertificate.toCertificate {nBuckets n : Nat}
    {keys permutation inverse offsets : Buffer UInt64}
    (h : LinearCertificate nBuckets n keys permutation inverse offsets) :
    Certificate nBuckets n keys permutation inverse offsets := by
  rcases h with ⟨hkeys, hpermutation, hinverse, hkeyBound, hpermutationBound, hinverseBound,
    hinversePermutation, hpermutationInverse, hadjacentSorted, hadjacentStable, hoffsets,
    hoffsetsZero, hoffsetsEnd, hoffsetsBound, hoffsetsAdjacent, hboundaries⟩
  let keyAt : Nat → Nat := fun position =>
    (keys.get! (permutation.get! position).toNat).toNat
  let sourceAt : Nat → Nat := fun position => (permutation.get! position).toNat
  have keyAt_mono {i j : Nat} (hij : i ≤ j) (hj : j < n) : keyAt i ≤ keyAt j := by
    apply le_of_adjacent_le (i := i) (j := j)
    · intro k hik hkj
      have hk : k < n - 1 := by omega
      change keyAt k ≤ keyAt (k + 1)
      simpa [keyAt] using hadjacentSorted ⟨k, hk⟩
    · exact hij
  have sourceAt_strict {i j : Nat} (hij : i < j) (hkeysEq : keyAt i = keyAt j)
      (hj : j < n) : sourceAt i < sourceAt j := by
    refine lt_of_adjacent_lt (i := i) (j := j) ?_ hij
    intro k hik hkj
    have hk : k < n - 1 := by omega
    apply hadjacentStable ⟨k, hk⟩
    have hik' : keyAt i ≤ keyAt k := keyAt_mono hik (by omega)
    have hkj' : keyAt k ≤ keyAt j := keyAt_mono (by omega) hj
    change keyAt k = keyAt (k + 1)
    apply Nat.le_antisymm
    · calc
        keyAt k ≤ keyAt j := hkj'
        _ = keyAt i := hkeysEq.symm
        _ ≤ keyAt (k + 1) := keyAt_mono (by omega) (by omega)
    · calc
        keyAt (k + 1) ≤ keyAt j := keyAt_mono (by omega) hj
        _ = keyAt i := hkeysEq.symm
        _ ≤ keyAt k := hik'
  refine ⟨hkeys, hpermutation, hinverse, hkeyBound, hpermutationBound, hinverseBound,
    hinversePermutation, hpermutationInverse, ?_, ?_, hoffsets, hoffsetsZero, hoffsetsEnd,
    hoffsetsBound, ?_, ?_⟩
  · intro i j hij
    exact keyAt_mono hij j.2
  · intro i j hij hkeysEq
    exact sourceAt_strict hij hkeysEq j.2
  · intro i j hij
    apply le_of_adjacent_le (f := fun k => (offsets.get! k).toNat) (i := i.1) (j := j.1)
    · intro k hik hkj
      have hk : k < nBuckets := by omega
      simpa using hoffsetsAdjacent ⟨k, hk⟩
    · exact hij
  · intro bucket position
    rcases hboundaries bucket with ⟨hbeforeStart, hatStart, hatEnd, hafterEnd⟩
    change (offsets.get! bucket.1).toNat = 0 ∨
      keyAt ((offsets.get! bucket.1).toNat - 1) < bucket.1 at hbeforeStart
    change (offsets.get! bucket.1).toNat = n ∨
      bucket.1 ≤ keyAt (offsets.get! bucket.1).toNat at hatStart
    change (offsets.get! (bucket.1 + 1)).toNat = 0 ∨
      keyAt ((offsets.get! (bucket.1 + 1)).toNat - 1) ≤ bucket.1 at hatEnd
    change (offsets.get! (bucket.1 + 1)).toNat = n ∨
      bucket.1 < keyAt (offsets.get! (bucket.1 + 1)).toNat at hafterEnd
    constructor
    · intro hspan
      rcases hspan with ⟨hstart, hend⟩
      have hlower : bucket.1 ≤ keyAt position.1 := by
        by_cases hstartEnd : (offsets.get! bucket.1).toNat = n
        · omega
        · exact (hatStart.resolve_left hstartEnd).trans (keyAt_mono hstart (by omega))
      have hupper : keyAt position.1 ≤ bucket.1 := by
        have hlast : position.1 ≤ (offsets.get! (bucket.1 + 1)).toNat - 1 := by omega
        have hendBound := hoffsetsBound ⟨bucket.1 + 1, by omega⟩
        change (offsets.get! (bucket.1 + 1)).toNat ≤ n at hendBound
        have hlastLt : (offsets.get! (bucket.1 + 1)).toNat - 1 < n := by omega
        exact (keyAt_mono hlast hlastLt).trans (hatEnd.resolve_left (by omega))
      exact Nat.le_antisymm hupper hlower
    · intro hkey
      change keyAt position.1 = bucket.1 at hkey
      constructor
      · by_contra hnot
        have hposition : position.1 < (offsets.get! bucket.1).toNat := by omega
        have hstartPositive : 0 < (offsets.get! bucket.1).toNat := by omega
        have hprevious : position.1 ≤ (offsets.get! bucket.1).toNat - 1 := by omega
        have hstartBound := hoffsetsBound ⟨bucket.1, by omega⟩
        change (offsets.get! bucket.1).toNat ≤ n at hstartBound
        have hpreviousLt : (offsets.get! bucket.1).toNat - 1 < n := by omega
        have hle := keyAt_mono hprevious hpreviousLt
        have hlt := hbeforeStart.resolve_left (by omega)
        omega
      · by_contra hnot
        have hendPosition : (offsets.get! (bucket.1 + 1)).toNat ≤ position.1 := by omega
        have hendLt : (offsets.get! (bucket.1 + 1)).toNat < n := by omega
        have hle := keyAt_mono hendPosition position.2
        have hlt := hafterEnd.resolve_left (by omega)
        omega

/-- Check raw packed bucket arrays in linear time before attaching the global certificate. -/
def mkLinear? (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Option (Bucketed nBuckets n) :=
  if h : LinearCertificate nBuckets n keys permutation inverse offsets then
    some { keys, permutation, inverse, offsets, certificate := LinearCertificate.toCertificate h }
  else
    none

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

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather source values into the packed stable bucket order. -/
def gather (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Tensor X (Fin n) :=
  Tensor.gather xs bucketed.sourceMap

/-- Reading a gathered bucket position reads its packed permutation source. -/
theorem gather_access (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) (i : Fin n) :
    (bucketed.gather xs)[i] = xs[bucketed.sourceMap.get i] :=
  Tensor.gather_access xs bucketed.sourceMap i

/-- The bucket offsets satisfy the ragged CSR validator without a second runtime check. -/
theorem offsets_valid_for_ragged (bucketed : Bucketed nBuckets n) :
    OffsetsValid n bucketed.offsets := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [bucketed.certificate.offsets_size]
    omega
  · apply UInt64.le_antisymm
    · rw [UInt64.le_iff_toNat_le, bucketed.certificate.offsets_zero]
      exact Nat.le_refl 0
    · rw [UInt64.le_iff_toNat_le]
      exact Nat.zero_le _
  · intro i
    have hsize := bucketed.certificate.offsets_size
    have hi : i.1 < nBuckets := by
      have hi' := i.2
      omega
    exact bucketed.certificate.offsets_nondecreasing ⟨i.1, by omega⟩
      ⟨i.1 + 1, by omega⟩ (Nat.le_succ _)
  · intro i
    have hsize := bucketed.certificate.offsets_size
    exact bucketed.certificate.offsets_bound ⟨i.1, by omega⟩

/-- The gathered values and certified CSR offsets viewed as a ragged tensor. -/
def toRagged (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Ragged X n where
  values := bucketed.gather xs
  offsets := bucketed.offsets
  valid := bucketed.offsets_valid_for_ragged

/-- The ragged segment index corresponding to a bucket index. -/
def raggedBucket (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n))
    (bucket : Fin nBuckets) : Fin (bucketed.toRagged xs).segmentCount :=
  ⟨bucket.1, by
    simp [toRagged, Ragged.segmentCount, bucketed.certificate.offsets_size]⟩

/-- Every position in a bucket's ragged CSR segment has that bucket's source key. -/
theorem toRagged_segment_key (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n))
    (bucket : Fin nBuckets) (position : Fin n)
    (h : (bucketed.toRagged xs).start (bucketed.raggedBucket xs bucket) ≤ position.1 ∧
      position.1 < (bucketed.toRagged xs).finish (bucketed.raggedBucket xs bucket)) :
    (bucketed.keys.get! (bucketed.permutation.get! position.1).toNat).toNat = bucket.1 := by
  simpa [toRagged, raggedBucket, Ragged.start, Ragged.finish] using
    (bucketed.offset_span_iff bucket position).mp h

end Bucketed

/-- All source keys are valid bucket indices. -/
def KeysInRange (nBuckets : Nat) (keys : Buffer UInt64) : Prop :=
  ∀ i : Fin keys.size, (keys.get! i.1).toNat < nBuckets

/-- The decision procedure of the instance of the same name, as a `def` (see `decideCertificate`). -/
def decideKeysInRange (nBuckets : Nat) (keys : Buffer UInt64) :
    Decidable (KeysInRange nBuckets keys) := by
  exact decidable_of_iff
    (Nat.all keys.size (fun i _ => decide ((keys.get! i).toNat < nBuckets)) = true)
    (by
      unfold KeysInRange
      exact nat_all_eq_true_iff_forall_fin (n := keys.size) fun i =>
        (keys.get! i.1).toNat < nBuckets)

instance keysInRangeDecidable (nBuckets : Nat) (keys : Buffer UInt64) :
    Decidable (KeysInRange nBuckets keys) :=
  decideKeysInRange nBuckets keys

/-- Count source keys into a packed bucket-count buffer. -/
def bucketCounts (nBuckets : Nat) (keys : Buffer UInt64) : Buffer UInt64 :=
  let rec loop (i : Nat) (counts : Buffer UInt64) : Buffer UInt64 :=
    if i < keys.size then
      let key := (keys.get! i).toNat
      loop (i + 1) (counts.set! key (counts.get! key + 1))
    else
      counts
  termination_by keys.size - i
  decreasing_by omega
  loop 0 (Buffer.replicate nBuckets 0)

/-- Turn packed bucket counts into CSR offsets. -/
def bucketOffsets (nBuckets : Nat) (counts : Buffer UInt64) : Buffer UInt64 :=
  let rec loop (bucket : Nat) (total : UInt64) (offsets : Buffer UInt64) : Buffer UInt64 :=
    if bucket < nBuckets then
      loop (bucket + 1) (total + counts.get! bucket) (offsets.set! bucket total)
    else
      offsets.set! nBuckets total
  termination_by nBuckets - bucket
  decreasing_by omega
  loop 0 0 (Buffer.replicate (nBuckets + 1) 0)

/-- Copy the first `nBuckets` CSR offsets into the packed cursor buffer. -/
def bucketCursors (nBuckets : Nat) (offsets : Buffer UInt64) : Buffer UInt64 :=
  let rec loop (bucket : Nat) (cursors : Buffer UInt64) : Buffer UInt64 :=
    if bucket < nBuckets then
      loop (bucket + 1) (cursors.set! bucket (offsets.get! bucket))
    else
      cursors
  termination_by nBuckets - bucket
  decreasing_by omega
  loop 0 (Buffer.replicate nBuckets 0)

/-- Fill stable source-order permutation and inverse buffers using packed cursors. -/
def bucketMaps (keys : Buffer UInt64) (cursors : Buffer UInt64) : Buffer UInt64 × Buffer UInt64 :=
  let rec loop (source : Nat) (cursors permutation inverse : Buffer UInt64) :
      Buffer UInt64 × Buffer UInt64 :=
    if source < keys.size then
      let key := (keys.get! source).toNat
      let position := cursors.get! key
      loop (source + 1) (cursors.set! key (position + 1))
        (permutation.set! position.toNat source.toUInt64)
        (inverse.set! source position)
    else
      (permutation, inverse)
  termination_by keys.size - source
  decreasing_by omega
  loop 0 cursors (Buffer.replicate keys.size 0) (Buffer.replicate keys.size 0)

/-- Stably bucket packed source indices by packed integer key.

The kernel first validates key bounds, then uses packed count, offset, cursor, permutation, and
inverse buffers.  The final checked constructor attaches the stable-bucketing certificate. -/
def bucket? (nBuckets : Nat) (keys : Buffer UInt64) : Option (Bucketed nBuckets keys.size) :=
  if _ : KeysInRange nBuckets keys then
    let counts := bucketCounts nBuckets keys
    let offsets := bucketOffsets nBuckets counts
    let cursors := bucketCursors nBuckets offsets
    let (permutation, inverse) := bucketMaps keys cursors
    Bucketed.mkLinear? nBuckets keys.size keys permutation inverse offsets
  else
    none

/-- A source key outside the requested bucket range makes `bucket?` reject the input. -/
theorem bucket?_eq_none_of_key_out_of_range (nBuckets : Nat) (keys : Buffer UInt64)
    (i : Fin keys.size) (h : nBuckets ≤ (keys.get! i.1).toNat) :
    bucket? nBuckets keys = none := by
  unfold bucket?
  split
  · next hRange =>
    exact False.elim ((Nat.not_lt_of_ge h) (hRange i))
  · rfl

end Tensor
end NumLean
