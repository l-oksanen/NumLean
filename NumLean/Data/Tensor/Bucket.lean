module

public import NumLean.Data.Tensor.Gather
public import NumLean.Data.Tensor.Ragged
import Mathlib.Order.Monotone.Basic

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

/-- The checkable certificate carried by stable bucket metadata: `permutation` maps sorted
positions to source positions and `inverse` back, the keys are sorted along the sorted positions,
equal keys keep their source order, and bucket `b` occupies the sorted positions
`offsets[b] ≤ p < offsets[b + 1]`. -/
@[mk_iff]
structure Certificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Prop where
  keys_size : keys.size = n
  permutation_size : permutation.size = n
  inverse_size : inverse.size = n
  key_lt : ∀ i : Fin n, keys.getNat! i < nBuckets
  permutation_lt : ∀ p : Fin n, sourceAt permutation p < n
  inverse_lt : ∀ i : Fin n, inverse.getNat! i < n
  inverse_permutation : ∀ p : Fin n, inverse.getNat! (sourceAt permutation p) = p
  permutation_inverse : ∀ i : Fin n, sourceAt permutation (inverse.getNat! i) = i
  sorted : ∀ p q : Fin n, p ≤ q → keyAt keys permutation p ≤ keyAt keys permutation q
  stable : ∀ p q : Fin n, p < q → keyAt keys permutation p = keyAt keys permutation q →
    sourceAt permutation p < sourceAt permutation q
  offsets_size : offsets.size = nBuckets + 1
  offsets_zero : offsets.getNat! 0 = 0
  offsets_last : offsets.getNat! nBuckets = n
  offsets_le : ∀ b : Fin (nBuckets + 1), offsets.getNat! b ≤ n
  offsets_mono : ∀ b c : Fin (nBuckets + 1), b ≤ c → offsets.getNat! b ≤ offsets.getNat! c
  offset_span_iff : ∀ (b : Fin nBuckets) (p : Fin n),
    (offsets.getNat! b ≤ p ∧ p < offsets.getNat! (b + 1)) ↔ keyAt keys permutation p = b

/-- The compiler does not specialise the body of an `instance` declaration, which would leave the
`Buffer.getNat!` of the checker generic (a boxed `UInt64` and a call per element), so the decision
procedure is a `def` and the instance only names it. The bounded `∀`s are decided by the `Nat.all`
loop (`Nat.decideForallFin`), not by core's `Nat.decidableForallFin`, which calls the test through
a closure; in the nested `∀ p q`, the inner loop is an instance for each outer index `p`. -/
def decideCertificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (Certificate nBuckets n keys permutation inverse offsets) :=
  haveI := Nat.decideForallFin n fun i => keys.getNat! i < nBuckets
  haveI := Nat.decideForallFin n fun p => sourceAt permutation p < n
  haveI := Nat.decideForallFin n fun i => inverse.getNat! i < n
  haveI := Nat.decideForallFin n fun p => inverse.getNat! (sourceAt permutation p) = p
  haveI := Nat.decideForallFin n fun i => sourceAt permutation (inverse.getNat! i) = i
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
  haveI := Nat.decideForallFin (nBuckets + 1) fun b => offsets.getNat! b ≤ n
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
  valid : Bucketed.Certificate nBuckets n keys permutation inverse offsets

namespace Bucketed

/-- Check raw packed arrays before treating them as stable bucket metadata. -/
def mk? (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Option (Bucketed nBuckets n) :=
  if h : Certificate nBuckets n keys permutation inverse offsets then
    some { keys, permutation, inverse, offsets, valid := h }
  else
    none

@[simp]
theorem mk?_eq_some (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64)
    (h : Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets =
      some { keys, permutation, inverse, offsets, valid := h } := by
  simp [mk?, h]

@[simp]
theorem mk?_eq_none (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64)
    (h : ¬ Certificate nBuckets n keys permutation inverse offsets) :
    mk? nBuckets n keys permutation inverse offsets = none := by
  simp [mk?, h]

/-- The linear-time local checks sufficient to establish a stable-bucket certificate.

Unlike `Certificate`, this uses only adjacent sorted positions (`sorted_succ`, `stable_succ`) and
adjacent offsets (`offsets_le_succ`). `boundaries` checks the keys on both sides of the lower and
the upper boundary of every bucket span. -/
@[mk_iff]
structure LinearCertificate (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Prop where
  keys_size : keys.size = n
  permutation_size : permutation.size = n
  inverse_size : inverse.size = n
  key_lt : ∀ i : Fin n, keys.getNat! i < nBuckets
  permutation_lt : ∀ p : Fin n, sourceAt permutation p < n
  inverse_lt : ∀ i : Fin n, inverse.getNat! i < n
  inverse_permutation : ∀ p : Fin n, inverse.getNat! (sourceAt permutation p) = p
  permutation_inverse : ∀ i : Fin n, sourceAt permutation (inverse.getNat! i) = i
  sorted_succ : ∀ p : Fin (n - 1), keyAt keys permutation p ≤ keyAt keys permutation (p + 1)
  stable_succ : ∀ p : Fin (n - 1), keyAt keys permutation p = keyAt keys permutation (p + 1) →
    sourceAt permutation p < sourceAt permutation (p + 1)
  offsets_size : offsets.size = nBuckets + 1
  offsets_zero : offsets.getNat! 0 = 0
  offsets_last : offsets.getNat! nBuckets = n
  offsets_le : ∀ b : Fin (nBuckets + 1), offsets.getNat! b ≤ n
  offsets_le_succ : ∀ b : Fin nBuckets, offsets.getNat! b ≤ offsets.getNat! (b + 1)
  boundaries : ∀ b : Fin nBuckets,
    (offsets.getNat! b = 0 ∨ keyAt keys permutation (offsets.getNat! b - 1) < b) ∧
    (offsets.getNat! b = n ∨ b ≤ keyAt keys permutation (offsets.getNat! b)) ∧
    (offsets.getNat! (b + 1) = 0 ∨ keyAt keys permutation (offsets.getNat! (b + 1) - 1) ≤ b) ∧
    (offsets.getNat! (b + 1) = n ∨ b < keyAt keys permutation (offsets.getNat! (b + 1)))

/-- The decision procedure of the instance of the same name, as a `def` (see `decideCertificate`).
Every bounded `∀` is one stack-safe `Nat.all` loop. The implication of `stable_succ` is decided
by an instance stated for each `p`: synthesised as a `DecidablePred`, its conclusion would sit
under a `(fun a => …) p` redex that the compiler reduces only after inlining the reads, so the
conclusion would read `permutation` again instead of reusing the reads of the premise. -/
def decideLinearCertificate (nBuckets n : Nat)
    (keys permutation inverse offsets : Buffer UInt64) :
    Decidable (LinearCertificate nBuckets n keys permutation inverse offsets) :=
  haveI := Nat.decideForallFin n fun i => keys.getNat! i < nBuckets
  haveI := Nat.decideForallFin n fun p => sourceAt permutation p < n
  haveI := Nat.decideForallFin n fun i => inverse.getNat! i < n
  haveI := Nat.decideForallFin n fun p => inverse.getNat! (sourceAt permutation p) = p
  haveI := Nat.decideForallFin n fun i => sourceAt permutation (inverse.getNat! i) = i
  haveI := Nat.decideForallFin (n - 1) fun p =>
    keyAt keys permutation p ≤ keyAt keys permutation (p + 1)
  haveI : ∀ p : Fin (n - 1), Decidable (keyAt keys permutation p = keyAt keys permutation (p + 1) →
      sourceAt permutation p < sourceAt permutation (p + 1)) := fun _ => inferInstance
  haveI := Nat.decideForallFin (n - 1) fun p =>
    keyAt keys permutation p = keyAt keys permutation (p + 1) →
    sourceAt permutation p < sourceAt permutation (p + 1)
  haveI := Nat.decideForallFin (nBuckets + 1) fun b => offsets.getNat! b ≤ n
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
    Certificate nBuckets n keys permutation inverse offsets where
  keys_size := h.keys_size
  permutation_size := h.permutation_size
  inverse_size := h.inverse_size
  key_lt := h.key_lt
  permutation_lt := h.permutation_lt
  inverse_lt := h.inverse_lt
  inverse_permutation := h.inverse_permutation
  permutation_inverse := h.permutation_inverse
  sorted p q hpq := h.keyAt_le_keyAt hpq q.2
  stable p q hpq hkey := h.sourceAt_lt_sourceAt hpq q.2 hkey
  offsets_size := h.offsets_size
  offsets_zero := h.offsets_zero
  offsets_last := h.offsets_last
  offsets_le := h.offsets_le
  offsets_mono b c hbc :=
    le_of_adjacent_le (f := offsets.getNat!) (fun k _ hk => h.offsets_le_succ ⟨k, by omega⟩) hbc
  offset_span_iff := h.offset_span_iff

end LinearCertificate

/-- Check raw packed bucket arrays in linear time before attaching the global certificate. -/
def mkLinear? (nBuckets n : Nat) (keys permutation inverse offsets : Buffer UInt64) :
    Option (Bucketed nBuckets n) :=
  if h : LinearCertificate nBuckets n keys permutation inverse offsets then
    some { keys, permutation, inverse, offsets, valid := h.toCertificate }
  else
    none

/-- The certified packed source map from sorted positions to original positions. -/
def sourceMap (bucketed : Bucketed nBuckets n) : LookupMap n n where
  table := bucketed.permutation
  valid := ⟨bucketed.valid.permutation_size, bucketed.valid.permutation_lt⟩

@[simp]
theorem sourceMap_get (bucketed : Bucketed nBuckets n) (i : Fin n) :
    (bucketed.sourceMap.get i).1 = sourceAt bucketed.permutation i := rfl

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Gather source values into the packed stable bucket order. -/
def gather (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Tensor X (Fin n) :=
  Tensor.gather xs bucketed.sourceMap

/-- Reading a gathered bucket position reads its packed permutation source. -/
theorem getElem_gather (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) (i : Fin n) :
    (bucketed.gather xs)[i] = xs[bucketed.sourceMap.get i] :=
  Tensor.getElem_gather xs bucketed.sourceMap i

/-- The bucket offsets satisfy the ragged CSR validator without a second runtime check. -/
theorem offsetsValid (bucketed : Bucketed nBuckets n) :
    OffsetsValid n bucketed.offsets := by
  have hsize := bucketed.valid.offsets_size
  refine ⟨by omega, bucketed.valid.offsets_zero, fun i => ?_, fun i => ?_⟩
  · exact bucketed.valid.offsets_mono ⟨i, by omega⟩ ⟨i + 1, by omega⟩ (Nat.le_succ _)
  · exact bucketed.valid.offsets_le ⟨i, by omega⟩

/-- The gathered values and certified CSR offsets viewed as a ragged tensor. -/
def toRagged (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) : Ragged X n where
  values := bucketed.gather xs
  offsets := bucketed.offsets
  valid := bucketed.offsetsValid

/-- The ragged segment index corresponding to a bucket index. -/
def raggedBucket (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n))
    (bucket : Fin nBuckets) : Fin (bucketed.toRagged xs).segmentCount :=
  ⟨bucket.1, by
    simp [toRagged, Ragged.segmentCount, bucketed.valid.offsets_size]⟩

/-- Every position in a bucket's ragged CSR segment has that bucket's source key. -/
theorem toRagged_segment_key (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n))
    (bucket : Fin nBuckets) (position : Fin n)
    (h : (bucketed.toRagged xs).start (bucketed.raggedBucket xs bucket) ≤ position ∧
      position < (bucketed.toRagged xs).finish (bucketed.raggedBucket xs bucket)) :
    keyAt bucketed.keys bucketed.permutation position = bucket :=
  (bucketed.valid.offset_span_iff bucket position).mp h

end Bucketed

/-- All source keys are valid bucket indices. -/
def KeysInRange (nBuckets : Nat) (keys : Buffer UInt64) : Prop :=
  ∀ i : Fin keys.size, keys.getNat! i < nBuckets

/-- The decision procedure of the instance of the same name, as a `def` (see `decideCertificate`). -/
def decideKeysInRange (nBuckets : Nat) (keys : Buffer UInt64) :
    Decidable (KeysInRange nBuckets keys) :=
  Nat.decideForallFin keys.size fun i => keys.getNat! i < nBuckets

instance keysInRangeDecidable (nBuckets : Nat) (keys : Buffer UInt64) :
    Decidable (KeysInRange nBuckets keys) :=
  decideKeysInRange nBuckets keys

/-- Count source keys into a packed bucket-count buffer. A recursion, not a `for` loop: the `for`
version (`Std.Range` loop, same reads and writes) is 40 % slower on the `bucketCounts` row. -/
def bucketCounts (nBuckets : Nat) (keys : Buffer UInt64) : Buffer UInt64 :=
  let rec loop (i : Nat) (counts : Buffer UInt64) : Buffer UInt64 :=
    if i < keys.size then
      let key := keys.getNat! i
      loop (i + 1) (counts.set! key (counts.get! key + 1))
    else
      counts
  termination_by keys.size - i
  decreasing_by omega
  loop 0 (Buffer.replicate nBuckets 0)

/-- Turn packed bucket counts into CSR offsets: `offsets[b + 1] = offsets[b] + counts[b]`. The
running total is read back from the buffer, not carried as a second loop variable (a `UInt64` in a
loop tuple is boxed). -/
def bucketOffsets (nBuckets : Nat) (counts : Buffer UInt64) : Buffer UInt64 := Id.run do
  let mut offsets := Buffer.replicate (nBuckets + 1) 0
  for bucket in [0:nBuckets] do
    offsets := offsets.set! (bucket + 1) (offsets.get! bucket + counts.get! bucket)
  return offsets

/-- Copy the first `nBuckets` CSR offsets into the packed cursor buffer. -/
def bucketCursors (nBuckets : Nat) (offsets : Buffer UInt64) : Buffer UInt64 :=
  offsets.copyRange 0 (Buffer.replicate nBuckets 0) 0 (min nBuckets offsets.size)
    (by simp) (by simp)

/-- Fill stable source-order permutation and inverse buffers using packed cursors. A recursion, not
a `for` loop: the `for` version is 10 % slower on the `bucketMaps` row. -/
def bucketMaps (keys : Buffer UInt64) (cursors : Buffer UInt64) : Buffer UInt64 × Buffer UInt64 :=
  let rec loop (source : Nat) (cursors permutation inverse : Buffer UInt64) :
      Buffer UInt64 × Buffer UInt64 :=
    if source < keys.size then
      let key := keys.getNat! source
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
    (i : Fin keys.size) (h : nBuckets ≤ keys.getNat! i) :
    bucket? nBuckets keys = none := by
  unfold bucket?
  split
  · next hRange =>
    exact False.elim ((Nat.not_lt_of_ge h) (hRange i))
  · rfl

end Tensor
end NumLean
