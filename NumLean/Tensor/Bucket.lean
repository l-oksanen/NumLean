module

public import NumLean.Tensor.Gather
public import NumLean.Tensor.Ragged
public import NumLean.Tensor.Internal.BucketCertificate
public import NumLean.Tensor.Internal.BucketSort
public import NumLean.Tensor.Internal.CountOffsetsDispatch
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Stable bucketing of packed keys

`Tensor.bucket? nBuckets keys` sorts the source positions `0 … n - 1` stably by their key, a
packed `Buffer UInt64` of values below `nBuckets`, and returns the result as proof-carrying
metadata `Tensor.Bucketed nBuckets n`, or `none` when a key is out of range
(`bucket?_eq_none_of_key_out_of_range`).

`Bucketed` holds the four packed tables and `valid`, a `Bucketed.Certificate` of them. The
certificate guarantees, for the tables `keys`, `permutation` (sorted position to source position),
`inverse` and `offsets`:
* `permutation` and `inverse` are mutually inverse bijections of `Fin n`, and every key is
  `< nBuckets`;
* the keys are sorted along the sorted positions, and equal keys keep their source order
  (stability);
* bucket `b` is exactly the sorted positions `p` with `offsets[b] ≤ p < offsets[b + 1]`, and
  `offsets` runs monotonically from `0` to `n`.

Its fields are documented in `Tensor/Internal/BucketCertificate.lean`; the counting sort that fills
the tables is in `Tensor/Internal/BucketSort.lean`. `bucket?` checks the filled tables with the
linear-time `LinearCertificate` (`mkLinear?`), so the certificate is a run-time check, not a
trusted claim; `mk?` checks raw tables with the full `Certificate`.

`Tensor.countOffsets nBuckets keys h` is the counting step of a counting sort on keys in an `IndexArray` of any
storage (`bucket?` takes `Buffer UInt64` keys): entry `s` of the result is the number of keys below `s`
(`getElem_countOffsets`), they are valid offsets (`offsetsValid_countOffsets`), and for non-decreasing keys the
bucket `s` is exactly the positions with the key `s` (`countOffsets_le_and_lt_iff`). Its kernel and the proofs
are in `Tensor/Internal/CountOffsets*.lean`. `bucketCounts` and `bucketOffsets` of the counting sort above are
not defined through it.

`Tensor.StableSortOf key σ` says that the permutation `σ`, a map from a sorted position to a source position, reads the
keys `key` in non-decreasing order and keeps the source order of equal keys (`eq_sort` ties it to Mathlib's
`Tuple.sort`, `comp` is the step of an LSD radix sort). It is the specification of each `bucket?` pass and of
`Tensor.radixSortAt?` (`Tensor/RadixSort.lean`).

Consumers: `sourceMap` (the permutation as a `LookupMap`), `gather` (the values in bucket order),
`toRagged` (the gathered values with the certified offsets as a `Ragged` tensor) and `raggedBucket`.
-/

@[expose] public section

namespace NumLean
namespace Tensor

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

end Bucketed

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

/-! ### The specification of a sort permutation -/

/-- `σ` is a stable sort permutation of the keys `key`: `σ p` is the source position of the entry at the
sorted position `p` (the convention of the `LookupMap` tables), the entries read along
`σ` are non-decreasing, and equal keys keep their source order. -/
structure StableSortOf {n : Nat} (key : Fin n → Nat) (σ : Fin n → Fin n) : Prop where
  injective : Function.Injective σ
  monotone : ∀ p q : Fin n, p ≤ q → key (σ p) ≤ key (σ q)
  stable : ∀ p q : Fin n, p < q → key (σ p) = key (σ q) → σ p < σ q

namespace StableSortOf

variable {n : Nat} {key key' : Fin n → Nat} {σ : Fin n → Fin n}

theorem surjective (h : StableSortOf key σ) : Function.Surjective σ :=
  Finite.injective_iff_surjective.1 h.injective

theorem bijective (h : StableSortOf key σ) : Function.Bijective σ :=
  ⟨h.injective, h.surjective⟩

theorem congr (h : StableSortOf key σ) (hk : ∀ i, key i = key' i) : StableSortOf key' σ where
  injective := h.injective
  monotone p q hpq := by simpa [← hk] using h.monotone p q hpq
  stable p q hpq he := h.stable p q hpq (by simpa [hk] using he)

/-- A stable sort permutation is Mathlib's `Tuple.sort`. -/
theorem eq_sort (h : StableSortOf key σ) (p : Fin n) : σ p = Tuple.sort key p := by
  have h' := (Tuple.eq_sort_iff (f := key) (σ := Equiv.ofBijective σ h.bijective)).2
    ⟨fun p q hpq => h.monotone p q hpq, h.stable⟩
  exact congrArg (fun e : Equiv.Perm (Fin n) => e p) h'

/-- The key `d * M + low` with `low < M` is strictly monotone in `d`. -/
private theorem key_lt_of_lt {d d' M low low' : Nat} (hd : d < d') (hl : low < M) :
    d * M + low < d' * M + low' := by
  have : (d + 1) * M ≤ d' * M := Nat.mul_le_mul_right M hd
  rw [Nat.add_mul, Nat.one_mul] at this
  omega

/-- The step of the LSD radix sort: `σ` sorts by the lower key `low`, and `τ` sorts stably the digits
`d` read along `σ`, so that `σ ∘ τ` sorts by `d * M + low`. -/
theorem comp {low d : Fin n → Nat} {M : Nat} {σ τ : Fin n → Fin n} (hσ : StableSortOf low σ)
    (hτ : StableSortOf (fun p => d (σ p)) τ) (hlow : ∀ k, low k < M) :
    StableSortOf (fun k => d k * M + low k) (σ ∘ τ) where
  injective := hσ.injective.comp hτ.injective
  monotone p q hpq := by
    simp only [Function.comp]
    rcases hpq.eq_or_lt with rfl | hlt
    · exact le_rfl
    · have hd := hτ.monotone p q hlt.le
      rcases hd.eq_or_lt with he | hd
      · have := hτ.stable p q hlt he
        have := hσ.monotone _ _ this.le
        rw [he]
        exact Nat.add_le_add_left this _
      · exact (key_lt_of_lt hd (hlow _)).le
  stable p q hpq he := by
    simp only [Function.comp] at he ⊢
    have hM : 0 < M := Nat.lt_of_le_of_lt (Nat.zero_le _) (hlow (σ (τ p)))
    have key : ∀ k, (d k * M + low k) / M = d k ∧ (d k * M + low k) % M = low k := fun k =>
      (Nat.div_mod_unique hM).2 ⟨by rw [Nat.mul_comm M, Nat.add_comm], hlow k⟩
    have e1 := key (σ (τ p))
    have e2 := key (σ (τ q))
    rw [he] at e1
    obtain ⟨hd, hl⟩ : d (σ (τ p)) = d (σ (τ q)) ∧ low (σ (τ p)) = low (σ (τ q)) :=
      ⟨e1.1.symm.trans e2.1, e1.2.symm.trans e2.2⟩
    have hτpq := hτ.stable p q hpq hd
    exact hσ.stable _ _ hτpq hl

end StableSortOf

section CountOffsets

variable {n : Nat}

/-- The offsets of the buckets of the positions `k < n` by the key `keys[k] < nBuckets`: entry `s` is the
number of positions `k` with `keys[k] < s`. The keys need not be sorted; for non-decreasing keys the bucket
`s` holds the positions with the key `s`. The bound `h` is the one that the counting kernel needs. The storage
of the result is chosen from `n + 1` as in `IndexArray.ofFn`. At run time one pass counts the keys and one pass
sums the counts, `O(n + nBuckets)`. -/
def countOffsets (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets) :
    IndexArray (nBuckets + 1) :=
  Internal.countOffsets nBuckets keys h

variable (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)

/-- Entry `s` of `countOffsets` is the number of positions with a key below `s`. -/
theorem getElem_countOffsets (s : Fin (nBuckets + 1)) :
    (countOffsets nBuckets keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card :=
  Internal.getElem_countOffsets nBuckets keys h s

/-- The counts are valid offsets into `n` values: `0` first, non-decreasing, at most `n`. -/
theorem offsetsValid_countOffsets : (countOffsets nBuckets keys h).OffsetsValid n :=
  Internal.offsetsValid_countOffsets nBuckets keys h

/-- Every key is below `nBuckets`, so the last count is `n`. -/
theorem getElem_countOffsets_last : (countOffsets nBuckets keys h)[nBuckets] = n :=
  Internal.getElem_countOffsets_last nBuckets keys h

variable {nBuckets keys}

/-- For non-decreasing keys the positions with a key below `s` are the first `countOffsets[s]`. -/
theorem lt_countOffsets_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin (nBuckets + 1))
    (k : Fin n) : k.1 < (countOffsets nBuckets keys h)[s] ↔ keys[k] < s.1 :=
  Internal.lt_countOffsets_iff h hm s k

/-- For non-decreasing keys the bucket `s` is the positions with the key `s`. -/
theorem countOffsets_le_and_lt_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin nBuckets)
    (k : Fin n) :
    (countOffsets nBuckets keys h)[s.castSucc] ≤ k.1 ∧ k.1 < (countOffsets nBuckets keys h)[s.succ] ↔
      keys[k] = s.1 :=
  Internal.countOffsets_le_and_lt_iff h hm s k

attribute [irreducible] countOffsets

end CountOffsets

end Tensor
end NumLean
