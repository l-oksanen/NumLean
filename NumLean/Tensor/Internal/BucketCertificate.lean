module

public import NumLean.Storage.Buffer
public import NumLean.Mathlib.Data.Nat.All
import Mathlib.Order.Monotone.Basic

/-!
# Certificates of stable bucket metadata

The checkable certificates that `Tensor.Bucketed` (`Tensor/Indirect.lean`) carries, over packed
`Buffer UInt64` tables:
* `sourceAt` and `keyAt`, the two reads of the sorted position `p` (`@[macro_inline]`);
* `Tables`, the part that both certificates check (sizes, ranges, `permutation` and `inverse`
  mutually inverse, the shape of `offsets`);
* `Certificate`, the global certificate (sortedness, stability, and the bucket spans), and
  `LinearCertificate`, the same by checks on adjacent positions only, with `toCertificate`;
* the decision procedures `decideTables`, `decideCertificate`, `decideLinearCertificate` as `def`s,
  and the instances that call them. They are hand-assembled from `Nat.decideForallFin` loops so
  that the generated code reads each table once; the order of the `haveI`s matters for speed.
-/

@[expose] public section

namespace NumLean
namespace Tensor

namespace Bucketed

/-! `sourceAt` and `keyAt` are `@[macro_inline]`: the compiler expands them before its first
common-subexpression pass, so a check that reads `sourceAt permutation p` and
`keyAt keys permutation p` reads `permutation` at `p` once. Expanded later, as `@[inline]` is,
the two reads are no longer merged. -/

/-- The source position of sorted position `p`. -/
@[macro_inline] def sourceAt (permutation : Buffer UInt64) (p : Nat) : Nat := permutation.getNat! p

/-- The key of the source element at sorted position `p`. -/
@[macro_inline] def keyAt (keys permutation : Buffer UInt64) (p : Nat) : Nat :=
  keys.getNat! (sourceAt permutation p)

/-- The part of a bucket certificate that both `Certificate` and `LinearCertificate` check: the
buffers `keys`, `permutation`, `inverse` have `n` entries and `offsets` has `nBuckets + 1`, every key
is below `nBuckets`, `permutation` (sorted position to source position) and `inverse` (back) are
mutually inverse maps of `Fin n`, and `offsets` runs from `0` to `n`, each entry at most `n`. -/
@[mk_iff]
structure Tables (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) : Prop where
  keys_size : keys.size = n
  permutation_size : permutation.size = n
  inverse_size : inverse.size = n
  key_lt : ∀ i : Fin n, keys.getNat! i < nBuckets
  permutation_lt : ∀ p : Fin n, sourceAt permutation p < n
  inverse_lt : ∀ i : Fin n, inverse.getNat! i < n
  inverse_permutation : ∀ p : Fin n, inverse.getNat! (sourceAt permutation p) = p
  permutation_inverse : ∀ i : Fin n, sourceAt permutation (inverse.getNat! i) = i
  offsets_size : offsets.size = nBuckets + 1
  offsets_zero : offsets.getNat! 0 = 0
  offsets_last : offsets.getNat! nBuckets = n
  offsets_le : ∀ b : Fin (nBuckets + 1), offsets.getNat! b ≤ n

/-- The decision procedure of the instance of the same name, as a `def` (see
`LookupMap.decideValid`). -/
def decideTables (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (Tables nBuckets n keys permutation inverse offsets) :=
  haveI := Nat.decideForallFin n fun i => keys.getNat! i < nBuckets
  haveI := Nat.decideForallFin n fun p => sourceAt permutation p < n
  haveI := Nat.decideForallFin n fun i => inverse.getNat! i < n
  haveI := Nat.decideForallFin n fun p => inverse.getNat! (sourceAt permutation p) = p
  haveI := Nat.decideForallFin n fun i => sourceAt permutation (inverse.getNat! i) = i
  haveI := Nat.decideForallFin (nBuckets + 1) fun b => offsets.getNat! b ≤ n
  decidable_of_iff' _ (tables_iff nBuckets n keys permutation inverse offsets)

instance tablesDecidable (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (Tables nBuckets n keys permutation inverse offsets) :=
  decideTables nBuckets n keys permutation inverse offsets

/-- The checkable certificate carried by stable bucket metadata: `permutation` maps sorted
positions to source positions and `inverse` back, the keys are sorted along the sorted positions,
equal keys keep their source order, and bucket `b` occupies the sorted positions
`offsets[b] ≤ p < offsets[b + 1]`. -/
@[mk_iff]
structure Certificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Prop extends Tables nBuckets n keys permutation inverse offsets where
  sorted : ∀ p q : Fin n, p ≤ q → keyAt keys permutation p ≤ keyAt keys permutation q
  stable : ∀ p q : Fin n, p < q → keyAt keys permutation p = keyAt keys permutation q →
    sourceAt permutation p < sourceAt permutation q
  offsets_mono : ∀ b c : Fin (nBuckets + 1), b ≤ c → offsets.getNat! b ≤ offsets.getNat! c
  offset_span_iff : ∀ (b : Fin nBuckets) (p : Fin n),
    (offsets.getNat! b ≤ p ∧ p < offsets.getNat! (b + 1)) ↔ keyAt keys permutation p = b

/-- The decision procedure of the instance of the same name, as a `def` (see
`LookupMap.decideValid`). The bounded `∀`s are decided by the `Nat.all` loop; in the nested
`∀ p q`, the inner loop is an instance for each outer index `p`. -/
def decideCertificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (Certificate nBuckets n keys permutation inverse offsets) :=
  haveI := decideTables nBuckets n keys permutation inverse offsets
  haveI : ∀ p : Fin n, Decidable (∀ q : Fin n, p ≤ q →
      keyAt keys permutation p ≤ keyAt keys permutation q) := fun _ => Nat.decideForallFin n _
  haveI := Nat.decideForallFin n fun p => ∀ q : Fin n, p ≤ q →
    keyAt keys permutation p ≤ keyAt keys permutation q
  haveI : ∀ p : Fin n, Decidable (∀ q : Fin n, p < q →
      keyAt keys permutation p = keyAt keys permutation q →
      sourceAt permutation p < sourceAt permutation q) := fun _ => Nat.decideForallFin n _
  haveI := Nat.decideForallFin n fun p => ∀ q : Fin n, p < q →
    keyAt keys permutation p = keyAt keys permutation q →
    sourceAt permutation p < sourceAt permutation q
  haveI : ∀ b : Fin (nBuckets + 1), Decidable (∀ c : Fin (nBuckets + 1), b ≤ c →
      offsets.getNat! b ≤ offsets.getNat! c) := fun _ => Nat.decideForallFin (nBuckets + 1) _
  haveI := Nat.decideForallFin (nBuckets + 1) fun b => ∀ c : Fin (nBuckets + 1), b ≤ c →
    offsets.getNat! b ≤ offsets.getNat! c
  haveI : ∀ b : Fin nBuckets, Decidable (∀ p : Fin n,
      (offsets.getNat! b ≤ p ∧ p < offsets.getNat! (b + 1)) ↔ keyAt keys permutation p = b) :=
    fun _ => Nat.decideForallFin n _
  haveI := Nat.decideForallFin nBuckets fun b => ∀ p : Fin n,
    (offsets.getNat! b ≤ p ∧ p < offsets.getNat! (b + 1)) ↔ keyAt keys permutation p = b
  decidable_of_iff' _ (certificate_iff nBuckets n keys permutation inverse offsets)

instance certificateDecidable (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (Certificate nBuckets n keys permutation inverse offsets) :=
  decideCertificate nBuckets n keys permutation inverse offsets

/-- The linear-time local checks sufficient to establish a stable-bucket certificate.

Unlike `Certificate`, this uses only adjacent sorted positions (`sorted_succ`, `stable_succ`) and
adjacent offsets (`offsets_le_succ`). `boundaries` checks the keys on both sides of the lower and
the upper boundary of every bucket span. -/
@[mk_iff]
structure LinearCertificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Prop extends Tables nBuckets n keys permutation inverse offsets where
  sorted_succ : ∀ p : Fin (n - 1), keyAt keys permutation p ≤ keyAt keys permutation (p + 1)
  stable_succ : ∀ p : Fin (n - 1), keyAt keys permutation p = keyAt keys permutation (p + 1) →
    sourceAt permutation p < sourceAt permutation (p + 1)
  offsets_le_succ : ∀ b : Fin nBuckets, offsets.getNat! b ≤ offsets.getNat! (b + 1)
  boundaries : ∀ b : Fin nBuckets,
    (offsets.getNat! b = 0 ∨ keyAt keys permutation (offsets.getNat! b - 1) < b) ∧
    (offsets.getNat! b = n ∨ b ≤ keyAt keys permutation (offsets.getNat! b)) ∧
    (offsets.getNat! (b + 1) = 0 ∨ keyAt keys permutation (offsets.getNat! (b + 1) - 1) ≤ b) ∧
    (offsets.getNat! (b + 1) = n ∨ b < keyAt keys permutation (offsets.getNat! (b + 1)))

/-- The decision procedure of the instance of the same name, as a `def` (see
`LookupMap.decideValid`). The implication of `stable_succ` is decided
by an instance stated for each `p`: synthesised as a `DecidablePred`, its conclusion would sit
under a `(fun a => …) p` redex that the compiler reduces only after inlining the reads, so the
conclusion would read `permutation` again instead of reusing the reads of the premise. -/
def decideLinearCertificate (nBuckets n : Nat)
    (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (LinearCertificate nBuckets n keys permutation inverse offsets) :=
  haveI := decideTables nBuckets n keys permutation inverse offsets
  haveI := Nat.decideForallFin (n - 1) fun p =>
    keyAt keys permutation p ≤ keyAt keys permutation (p + 1)
  haveI : ∀ p : Fin (n - 1), Decidable (keyAt keys permutation p = keyAt keys permutation (p + 1) →
      sourceAt permutation p < sourceAt permutation (p + 1)) := fun _ => inferInstance
  haveI := Nat.decideForallFin (n - 1) fun p =>
    keyAt keys permutation p = keyAt keys permutation (p + 1) →
    sourceAt permutation p < sourceAt permutation (p + 1)
  haveI := Nat.decideForallFin nBuckets fun b => offsets.getNat! b ≤ offsets.getNat! (b + 1)
  haveI := Nat.decideForallFin nBuckets fun b =>
    (offsets.getNat! b = 0 ∨ keyAt keys permutation (offsets.getNat! b - 1) < b) ∧
    (offsets.getNat! b = n ∨ b ≤ keyAt keys permutation (offsets.getNat! b)) ∧
    (offsets.getNat! (b + 1) = 0 ∨ keyAt keys permutation (offsets.getNat! (b + 1) - 1) ≤ b) ∧
    (offsets.getNat! (b + 1) = n ∨ b < keyAt keys permutation (offsets.getNat! (b + 1)))
  decidable_of_iff' _ (linearCertificate_iff nBuckets n keys permutation inverse offsets)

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

namespace LinearCertificate

variable {nBuckets n : Nat} {keys permutation inverse offsets : Buffer UInt64}

/-- The adjacent sortedness gives sortedness between any two sorted positions. -/
theorem keyAt_le_keyAt (h : LinearCertificate nBuckets n keys permutation inverse offsets)
    {p q : Nat} (hpq : p ≤ q) (hq : q < n) :
    keyAt keys permutation p ≤ keyAt keys permutation q :=
  le_of_adjacent_le (fun k _ hk => h.sorted_succ ⟨k, by omega⟩) hpq

/-- The adjacent stability gives stability between any two sorted positions of the same key. -/
theorem sourceAt_lt_sourceAt (h : LinearCertificate nBuckets n keys permutation inverse offsets)
    {p q : Nat} (hpq : p < q) (hq : q < n)
    (hkey : keyAt keys permutation p = keyAt keys permutation q) :
    sourceAt permutation p < sourceAt permutation q := by
  refine lt_of_adjacent_lt (fun k hpk hkq => h.stable_succ ⟨k, by omega⟩ ?_) hpq
  have hpk' := h.keyAt_le_keyAt hpk (by omega)
  have hk1q := h.keyAt_le_keyAt (p := k + 1) (by omega) hq
  have hkk1 := h.keyAt_le_keyAt (p := k) (q := k + 1) (by omega) (by omega)
  have hkq' := h.keyAt_le_keyAt (Nat.le_of_lt hkq) hq
  change keyAt keys permutation k = keyAt keys permutation (k + 1)
  omega

/-- The boundary checks give the bucket span of every sorted position. -/
theorem offset_span_iff (h : LinearCertificate nBuckets n keys permutation inverse offsets)
    (b : Fin nBuckets) (p : Fin n) :
    (offsets.getNat! b ≤ p ∧ p < offsets.getNat! (b + 1)) ↔ keyAt keys permutation p = b := by
  obtain ⟨hbeforeStart, hatStart, hatEnd, hafterEnd⟩ := h.boundaries b
  have hstartLe := h.offsets_le ⟨b, by omega⟩
  have hendLe := h.offsets_le ⟨b + 1, by omega⟩
  simp only at hstartLe hendLe
  constructor
  · rintro ⟨hstart, hend⟩
    have hlower : b ≤ keyAt keys permutation p := by
      have := hatStart.resolve_left (by omega)
      exact this.trans (h.keyAt_le_keyAt hstart p.2)
    have hupper : keyAt keys permutation p ≤ b :=
      (h.keyAt_le_keyAt (q := offsets.getNat! (b + 1) - 1) (by omega) (by omega)).trans
        (hatEnd.resolve_left (by omega))
    omega
  · intro hkey
    constructor
    · by_contra hnot
      have hle := h.keyAt_le_keyAt (p := p) (q := offsets.getNat! b - 1) (by omega) (by omega)
      have hlt := hbeforeStart.resolve_left (by omega)
      omega
    · by_contra hnot
      have hle := h.keyAt_le_keyAt (p := offsets.getNat! (b + 1)) (q := p) (by omega) p.2
      have hlt := hafterEnd.resolve_left (by omega)
      omega

/-- The linear-time checks establish the certificate. -/
theorem toCertificate (h : LinearCertificate nBuckets n keys permutation inverse offsets) :
    Certificate nBuckets n keys permutation inverse offsets :=
  { h.toTables with
    sorted := fun p q hpq => h.keyAt_le_keyAt hpq q.2
    stable := fun p q hpq hkey => h.sourceAt_lt_sourceAt hpq q.2 hkey
    offsets_mono := fun b c hbc =>
      le_of_adjacent_le (f := offsets.getNat!) (fun k _ hk => h.offsets_le_succ ⟨k, by omega⟩) hbc
    offset_span_iff := h.offset_span_iff }

end LinearCertificate

end Bucketed

end Tensor
end NumLean
