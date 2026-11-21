module

public import NumLean.Tensor.Lookup
public import NumLean.Tensor.LookupLemmas
public import NumLean.Tensor.Internal.Bucket.Dispatch
public import NumLean.Tensor.Internal.Bucket.Formula
public import NumLean.Mathlib.Data.Nat.All
public import NumLean.Mathlib.Data.Nat.Chain

/-!
# Certificates of stable bucket tables

The certificate that `Tensor.Bucketed` (`Tensor/Indirect.lean`) carries, on the tables `keys`, `permutation`
(sorted position ↦ source position), `inverse` (source position ↦ sorted position), all `IndexArray n`, and the
`offsets : Offsets nBuckets n` of the buckets. The entries are read with `x[i]`. The shape of the offsets (`0` first,
non-decreasing, `n` last) is the invariant of `Offsets` and is not checked again.

* `Tables`: the part both certificates check: the keys are below `nBuckets`, the permutation and the inverse are
  below `n` and inverse to each other;
* `Certificate`: `Tables`, the stable sort `StableSortOf` (`Tensor/Lookup.lean`) of the keys along the permutation,
  and the bucket spans: the sorted position `p` is in the span of the bucket `b` iff its key is `b`;
* `LinearCertificate`: `Tables`, the sortedness and the stability on adjacent sorted positions, and the keys on
  both sides of the boundaries of every span; `LinearCertificate.toCertificate`;
* the decision procedures `decideTables`, `decideCertificate`, `decideLinearCertificate`, compiled `def`s of
  `Nat.decideForallFin` loops (the bounds by the compiled test `IndexArray.isBounded`), each read of an entry one
  branch on the storage, and the instances that name them. `Certificate` is quadratic in `n`, `LinearCertificate`
  linear in `n + nBuckets`;
* `certificate_bucketTables`: the tables of the counting sort `Tensor.Internal.bucketTables` satisfy `Certificate`
  (they are the tables of `Tuple.sort`, `bucketTables_eq`), with the offsets `bucketTablesOffsets`.
-/

@[expose] public section

namespace NumLean
namespace Tensor

namespace Bucketed

variable {nBuckets n : Nat}

/-- The part of a bucket certificate that both `Certificate` and `LinearCertificate` check: every key is below
`nBuckets`, and `permutation` (sorted position ↦ source position) and `inverse` (source position ↦ sorted position)
are maps of the positions below `n`, inverse to each other. -/
structure Tables (nBuckets : Nat) (keys permutation inverse : IndexArray n) : Prop where
  keys_lt : keys.Bounded nBuckets
  permutation_lt : permutation.Bounded n
  inverse_lt : inverse.Bounded n
  inverse_permutation : ∀ p : Fin n, inverse[permutation[p]]'(permutation_lt p) = p.1
  permutation_inverse : ∀ k : Fin n, permutation[inverse[k]]'(inverse_lt k) = k.1

/-- Two sorted positions with the same source position are equal: the inverse law. -/
theorem Tables.injective_permutation {keys permutation inverse : IndexArray n}
    (ht : Tables nBuckets keys permutation inverse) {p q : Fin n} (e : permutation[p] = permutation[q]) :
    p.1 = q.1 := by
  have hcongr : ∀ (i j : Nat) (hi : i < n) (hj : j < n), i = j → inverse[i] = inverse[j] := by
    rintro i _ _ _ rfl; rfl
  rw [← ht.inverse_permutation p, ← ht.inverse_permutation q]
  exact hcongr _ _ _ _ e

/-- The decision procedure of the instance of the same name, as a `def` (the compiler does not specialise the body
of an `instance`). The bounds are the compiled test `IndexArray.isBounded`, the inverse laws one loop each. -/
def decideTables (nBuckets : Nat) (keys permutation inverse : IndexArray n) :
    Decidable (Tables nBuckets keys permutation inverse) :=
  if h1 : keys.Bounded nBuckets then
    if h2 : permutation.Bounded n then
      if h3 : inverse.Bounded n then
        haveI := Nat.decideForallFin n fun p => inverse[permutation[p]]'(h2 p) = p.1
        haveI := Nat.decideForallFin n fun k => permutation[inverse[k]]'(h3 k) = k.1
        if h4 : ∀ p : Fin n, inverse[permutation[p]]'(h2 p) = p.1 then
          if h5 : ∀ k : Fin n, permutation[inverse[k]]'(h3 k) = k.1 then
            isTrue ⟨h1, h2, h3, h4, h5⟩
          else isFalse fun t => h5 t.permutation_inverse
        else isFalse fun t => h4 t.inverse_permutation
      else isFalse fun t => h3 t.inverse_lt
    else isFalse fun t => h2 t.permutation_lt
  else isFalse fun t => h1 t.keys_lt

instance tablesDecidable (nBuckets : Nat) (keys permutation inverse : IndexArray n) :
    Decidable (Tables nBuckets keys permutation inverse) :=
  decideTables nBuckets keys permutation inverse

/-- The certificate carried by stable bucket tables: `Tables`, the keys read along the permutation are a stable
sort (`StableSortOf`: non-decreasing, equal keys in source order), and the bucket `b` occupies exactly the sorted
positions `offsets.start b ≤ p < offsets.finish b`. -/
structure Certificate (keys permutation inverse : IndexArray n) (offsets : Offsets nBuckets n) : Prop
    extends Tables nBuckets keys permutation inverse where
  stableSortOf : StableSortOf (fun i => keys[i]) (fun p => ⟨permutation[p], permutation_lt p⟩)
  span_iff : ∀ (b : Fin nBuckets) (p : Fin n),
    offsets.start b ≤ p.1 ∧ p.1 < offsets.finish b ↔ keys[permutation[p]]'(permutation_lt p) = b.1

/-- The decision procedure of the instance of the same name, as a `def`. The injectivity of the permutation follows
from the inverse law of `Tables`; sortedness, stability and the spans are nested loops (quadratic). -/
def decideCertificate (keys permutation inverse : IndexArray n) (offsets : Offsets nBuckets n) :
    Decidable (Certificate keys permutation inverse offsets) :=
  match decideTables nBuckets keys permutation inverse with
  | isFalse ht => isFalse fun c => ht c.toTables
  | isTrue ht =>
    let key : Fin n → Nat := fun p => keys[permutation[p]]'(ht.permutation_lt p)
    haveI : ∀ p : Fin n, Decidable (∀ q : Fin n, p ≤ q → key p ≤ key q) :=
      fun _ => Nat.decideForallFin n _
    haveI := Nat.decideForallFin n fun p => ∀ q : Fin n, p ≤ q → key p ≤ key q
    haveI : ∀ p : Fin n, Decidable (∀ q : Fin n, p < q → key p = key q →
        permutation[p] < permutation[q]) := fun _ => Nat.decideForallFin n _
    haveI := Nat.decideForallFin n fun p => ∀ q : Fin n, p < q → key p = key q →
      permutation[p] < permutation[q]
    haveI : ∀ b : Fin nBuckets, Decidable (∀ p : Fin n,
        offsets.start b ≤ p.1 ∧ p.1 < offsets.finish b ↔ key p = b.1) := fun _ => Nat.decideForallFin n _
    haveI := Nat.decideForallFin nBuckets fun b => ∀ p : Fin n,
      offsets.start b ≤ p.1 ∧ p.1 < offsets.finish b ↔ key p = b.1
    if hm : ∀ p q : Fin n, p ≤ q → key p ≤ key q then
      if hs : ∀ p q : Fin n, p < q → key p = key q → permutation[p] < permutation[q] then
        if hb : ∀ (b : Fin nBuckets) (p : Fin n), offsets.start b ≤ p.1 ∧ p.1 < offsets.finish b ↔ key p = b.1 then
          isTrue
            { ht with
              stableSortOf :=
                { injective := fun p q e => Fin.ext (ht.injective_permutation (Fin.mk.inj e))
                  monotone := hm
                  stable := fun p q hpq hk => Fin.mk_lt_mk.mpr (hs p q hpq hk) }
              span_iff := hb }
        else isFalse fun c => hb c.span_iff
      else isFalse fun c => hs fun p q hpq hk => Fin.mk_lt_mk.mp (c.stableSortOf.stable p q hpq hk)
    else isFalse fun c => hm c.stableSortOf.monotone

instance certificateDecidable (keys permutation inverse : IndexArray n) (offsets : Offsets nBuckets n) :
    Decidable (Certificate keys permutation inverse offsets) :=
  decideCertificate keys permutation inverse offsets

/-- The linear-time checks that establish a `Certificate`: `Tables`, the keys read along the permutation do not
decrease from one sorted position to the next (`sorted_succ`), equal neighbouring keys keep their source order
(`stable_succ`), and around the start and the finish of the span of every bucket `b` the keys are on the right side
of `b` (`boundaries`). -/
structure LinearCertificate (keys permutation inverse : IndexArray n) (offsets : Offsets nBuckets n) : Prop
    extends Tables nBuckets keys permutation inverse where
  sorted_succ : ∀ (p : Fin n) (h : p.1 + 1 < n),
    keys[permutation[p]]'(permutation_lt p) ≤ keys[permutation[p.1 + 1]'h]'(permutation_lt ⟨_, h⟩)
  stable_succ : ∀ (p : Fin n) (h : p.1 + 1 < n),
    keys[permutation[p]]'(permutation_lt p) = keys[permutation[p.1 + 1]'h]'(permutation_lt ⟨_, h⟩) →
      permutation[p] < permutation[p.1 + 1]'h
  boundaries : ∀ b : Fin nBuckets,
    (∀ h : 0 < offsets.start b, keys[permutation[offsets.start b - 1]'(by
        have := Lemmas.Offsets.start_le_finish offsets b; have := Lemmas.Offsets.finish_le offsets b; omega)]'(
        permutation_lt ⟨_, _⟩) < b.1) ∧
    (∀ h : offsets.start b < n, b.1 ≤ keys[permutation[offsets.start b]'h]'(permutation_lt ⟨_, h⟩)) ∧
    (∀ h : 0 < offsets.finish b, keys[permutation[offsets.finish b - 1]'(by
        have := Lemmas.Offsets.finish_le offsets b; omega)]'(permutation_lt ⟨_, _⟩) ≤ b.1) ∧
    (∀ h : offsets.finish b < n, b.1 < keys[permutation[offsets.finish b]'h]'(permutation_lt ⟨_, h⟩))

/-- The decision procedure of the instance of the same name, as a `def`: `decideTables`, then one loop over the
sorted positions and one over the buckets. -/
def decideLinearCertificate (keys permutation inverse : IndexArray n) (offsets : Offsets nBuckets n) :
    Decidable (LinearCertificate keys permutation inverse offsets) :=
  match decideTables nBuckets keys permutation inverse with
  | isFalse ht => isFalse fun c => ht c.toTables
  | isTrue ht =>
    haveI := Nat.decideForallFin n fun p => ∀ h : p.1 + 1 < n,
      keys[permutation[p]]'(ht.permutation_lt p) ≤ keys[permutation[p.1 + 1]'h]'(ht.permutation_lt ⟨_, h⟩)
    haveI := Nat.decideForallFin n fun p => ∀ h : p.1 + 1 < n,
      keys[permutation[p]]'(ht.permutation_lt p) = keys[permutation[p.1 + 1]'h]'(ht.permutation_lt ⟨_, h⟩) →
        permutation[p] < permutation[p.1 + 1]'h
    haveI := Nat.decideForallFin nBuckets fun b =>
      (∀ h : 0 < offsets.start b, keys[permutation[offsets.start b - 1]'(by
          have := Lemmas.Offsets.start_le_finish offsets b; have := Lemmas.Offsets.finish_le offsets b; omega)]'(
          ht.permutation_lt ⟨_, _⟩) < b.1) ∧
      (∀ h : offsets.start b < n, b.1 ≤ keys[permutation[offsets.start b]'h]'(ht.permutation_lt ⟨_, h⟩)) ∧
      (∀ h : 0 < offsets.finish b, keys[permutation[offsets.finish b - 1]'(by
          have := Lemmas.Offsets.finish_le offsets b; omega)]'(ht.permutation_lt ⟨_, _⟩) ≤ b.1) ∧
      (∀ h : offsets.finish b < n, b.1 < keys[permutation[offsets.finish b]'h]'(ht.permutation_lt ⟨_, h⟩))
    if h1 : ∀ (p : Fin n) (h : p.1 + 1 < n),
        keys[permutation[p]]'(ht.permutation_lt p) ≤ keys[permutation[p.1 + 1]'h]'(ht.permutation_lt ⟨_, h⟩) then
      if h2 : ∀ (p : Fin n) (h : p.1 + 1 < n),
          keys[permutation[p]]'(ht.permutation_lt p) = keys[permutation[p.1 + 1]'h]'(ht.permutation_lt ⟨_, h⟩) →
            permutation[p] < permutation[p.1 + 1]'h then
        if h3 : ∀ b : Fin nBuckets,
            (∀ h : 0 < offsets.start b, keys[permutation[offsets.start b - 1]'(by
                have := Lemmas.Offsets.start_le_finish offsets b; have := Lemmas.Offsets.finish_le offsets b
                omega)]'(ht.permutation_lt ⟨_, _⟩) < b.1) ∧
            (∀ h : offsets.start b < n, b.1 ≤ keys[permutation[offsets.start b]'h]'(ht.permutation_lt ⟨_, h⟩)) ∧
            (∀ h : 0 < offsets.finish b, keys[permutation[offsets.finish b - 1]'(by
                have := Lemmas.Offsets.finish_le offsets b; omega)]'(ht.permutation_lt ⟨_, _⟩) ≤ b.1) ∧
            (∀ h : offsets.finish b < n, b.1 < keys[permutation[offsets.finish b]'h]'(ht.permutation_lt ⟨_, h⟩)) then
          isTrue { ht with sorted_succ := h1, stable_succ := h2, boundaries := h3 }
        else isFalse fun c => h3 c.boundaries
      else isFalse fun c => h2 c.stable_succ
    else isFalse fun c => h1 c.sorted_succ

instance linearCertificateDecidable (keys permutation inverse : IndexArray n) (offsets : Offsets nBuckets n) :
    Decidable (LinearCertificate keys permutation inverse offsets) :=
  decideLinearCertificate keys permutation inverse offsets

namespace LinearCertificate

variable {keys permutation inverse : IndexArray n} {offsets : Offsets nBuckets n}

/-- The key at the sorted position `p`, `0` past the end: the total form of the reads of the certificate, for the
induction along the sorted positions. -/
private def keyOf (h : LinearCertificate keys permutation inverse offsets) (p : Nat) : Nat :=
  if hp : p < n then keys[permutation[p]'hp]'(h.permutation_lt ⟨p, hp⟩) else 0

private theorem keyOf_of_lt (h : LinearCertificate keys permutation inverse offsets) {p : Nat} (hp : p < n) :
    h.keyOf p = keys[permutation[p]'hp]'(h.permutation_lt ⟨p, hp⟩) := by
  simp only [keyOf, hp, ↓reduceDIte]

/-- The source position of the sorted position `p`, `0` past the end. -/
private def sourceOf (p : Nat) : Nat := if hp : p < n then permutation[p]'hp else 0

/-- The adjacent sortedness gives sortedness between any two sorted positions. -/
private theorem keyOf_le_keyOf (h : LinearCertificate keys permutation inverse offsets)
    {p q : Nat} (hpq : p ≤ q) (hq : q < n) : h.keyOf p ≤ h.keyOf q :=
  Nat.rel_of_forall_rel_succ_of_Icc (· ≤ ·) (f := h.keyOf)
    (fun k _ hk => by
      rw [h.keyOf_of_lt (by omega), h.keyOf_of_lt (by omega)]
      exact h.sorted_succ ⟨k, by omega⟩ (by simp only; omega)) hpq

/-- The adjacent stability gives stability between any two sorted positions of the same key. -/
private theorem sourceOf_lt_sourceOf (h : LinearCertificate keys permutation inverse offsets)
    {p q : Nat} (hpq : p < q) (hq : q < n) (hkey : h.keyOf p = h.keyOf q) :
    sourceOf (permutation := permutation) p < sourceOf (permutation := permutation) q := by
  refine Nat.rel_of_forall_rel_succ_of_Ico (· < ·) (f := sourceOf (permutation := permutation))
    (fun k hpk hkq => ?_) hpq
  have hpk' := h.keyOf_le_keyOf hpk (by omega)
  have hk1q := h.keyOf_le_keyOf (p := k + 1) (by omega) hq
  have hkk1 := h.keyOf_le_keyOf (p := k) (q := k + 1) (by omega) (by omega)
  have hkq' := h.keyOf_le_keyOf (Nat.le_of_lt hkq) hq
  have e : h.keyOf k = h.keyOf (k + 1) := by omega
  rw [h.keyOf_of_lt (by omega), h.keyOf_of_lt (by omega)] at e
  simp only [sourceOf, show k < n by omega, show k + 1 < n by omega, ↓reduceDIte]
  exact h.stable_succ ⟨k, by omega⟩ (by simp only; omega) e

/-- The boundary checks give the bucket span of every sorted position. -/
private theorem span_iff (h : LinearCertificate keys permutation inverse offsets) (b : Fin nBuckets) (p : Fin n) :
    offsets.start b ≤ p.1 ∧ p.1 < offsets.finish b ↔ keys[permutation[p]]'(h.permutation_lt p) = b.1 := by
  obtain ⟨hbeforeStart, hatStart, hatEnd, hafterEnd⟩ := h.boundaries b
  have hsf := Lemmas.Offsets.start_le_finish offsets b
  have hfn := Lemmas.Offsets.finish_le offsets b
  have hp : keys[permutation[p]]'(h.permutation_lt p) = h.keyOf p.1 := (h.keyOf_of_lt p.2).symm
  rw [hp]
  constructor
  · rintro ⟨hstart, hend⟩
    have hlower : b.1 ≤ h.keyOf p := by
      have := hatStart (by omega)
      rw [← h.keyOf_of_lt] at this
      exact this.trans (h.keyOf_le_keyOf hstart p.2)
    have hupper : h.keyOf p ≤ b.1 := by
      have := hatEnd (by omega)
      rw [← h.keyOf_of_lt] at this
      exact (h.keyOf_le_keyOf (q := offsets.finish b - 1) (by omega) (by omega)).trans this
    omega
  · intro hkey
    constructor
    · refine Nat.le_of_not_lt fun hnot => ?_
      have hle := h.keyOf_le_keyOf (p := p) (q := offsets.start b - 1) (by omega) (by omega)
      have hlt := hbeforeStart (by omega)
      rw [← h.keyOf_of_lt] at hlt
      omega
    · refine Nat.lt_of_not_le fun hnot => ?_
      have hle := h.keyOf_le_keyOf (p := offsets.finish b) (q := p) hnot p.2
      have hlt := hafterEnd (by omega)
      rw [← h.keyOf_of_lt] at hlt
      omega

/-- The linear-time checks establish the certificate. -/
theorem toCertificate (h : LinearCertificate keys permutation inverse offsets) :
    Certificate keys permutation inverse offsets :=
  { h.toTables with
    stableSortOf :=
      { injective := fun p q e => Fin.ext (h.toTables.injective_permutation (Fin.mk.inj e))
        monotone := fun p q hpq => by
          have := h.keyOf_le_keyOf (Fin.le_def.mp hpq) q.2
          rwa [h.keyOf_of_lt p.2, h.keyOf_of_lt q.2] at this
        stable := fun p q hpq hk => by
          have := h.sourceOf_lt_sourceOf (Fin.lt_def.mp hpq) q.2
            (by rw [h.keyOf_of_lt p.2, h.keyOf_of_lt q.2]; exact hk)
          simp only [sourceOf, p.2, q.2, ↓reduceDIte] at this
          exact Fin.mk_lt_mk.mpr this }
    span_iff := h.span_iff }

end LinearCertificate

/-! ### The tables of the counting sort -/

section CountingSort

open NumLean.Tensor.Internal

variable (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)

/-- The offsets of the counting sort `bucketTables` are valid offsets of the `n` positions. -/
theorem offsetsValid_bucketTables : (bucketTables nBuckets keys h).2.2.OffsetsValid n := by
  rw [snd_snd_bucketTables]
  exact offsetsValid_countOffsets nBuckets keys h

/-- The last offset of the counting sort `bucketTables` is `n`. -/
theorem getElem_bucketTables_last : (bucketTables nBuckets keys h).2.2[nBuckets] = n := by
  rw [snd_snd_bucketTables]
  exact getElem_countOffsets_last nBuckets keys h

/-- The offsets of the counting sort `bucketTables`, as `Offsets`. -/
def bucketTablesOffsets : Offsets nBuckets n :=
  ⟨(bucketTables nBuckets keys h).2.2, offsetsValid_bucketTables nBuckets keys h,
    getElem_bucketTables_last nBuckets keys h⟩

/-- **The tables of the counting sort are certified.** The permutation, the inverse and the offsets of
`bucketTables` (the tables of `Tuple.sort` of the keys and the counts of `countOffsets`, `bucketTables_eq`) satisfy
`Certificate`. -/
theorem certificate_bucketTables :
    Certificate keys (bucketTables nBuckets keys h).1 (bucketTables nBuckets keys h).2.1
      (bucketTablesOffsets nBuckets keys h) := by
  let key : Fin n → Nat := fun i => keys[i]
  have hperm : ∀ p : Fin n, (bucketTables nBuckets keys h).1[p] < n := fun p => by
    rw [getElem_bucketTables_fst]; exact (Tuple.sort key p).2
  have hinv : ∀ k : Fin n, (bucketTables nBuckets keys h).2.1[k] < n := fun k => by
    rw [getElem_bucketTables_snd_fst]; exact ((Tuple.sort key).symm k).2
  -- the permutation is `Tuple.sort` of the keys
  have hσ : (fun p : Fin n => (⟨(bucketTables nBuckets keys h).1[p], hperm p⟩ : Fin n)) = Tuple.sort key :=
    funext fun p => Fin.ext (getElem_bucketTables_fst nBuckets keys h p)
  have hsort : StableSortOf key fun p : Fin n => (⟨(bucketTables nBuckets keys h).1[p], hperm p⟩ : Fin n) := by
    rw [hσ]; exact Lemmas.StableSortOf.sort key
  refine { keys_lt := h, permutation_lt := hperm, inverse_lt := hinv,
           inverse_permutation := fun p => ?_, permutation_inverse := fun k => ?_,
           stableSortOf := hsort, span_iff := fun b p => ?_ }
  · have e : (⟨(bucketTables nBuckets keys h).1[p], hperm p⟩ : Fin n) = Tuple.sort key p :=
      congrFun hσ p
    change (bucketTables nBuckets keys h).2.1[(⟨_, hperm p⟩ : Fin n)] = p.1
    rw [e, getElem_bucketTables_snd_fst, Equiv.symm_apply_apply]
  · have e : (⟨(bucketTables nBuckets keys h).2.1[k], hinv k⟩ : Fin n) = (Tuple.sort key).symm k :=
      Fin.ext (getElem_bucketTables_snd_fst nBuckets keys h k)
    change (bucketTables nBuckets keys h).1[(⟨_, hinv k⟩ : Fin n)] = k.1
    rw [e, getElem_bucketTables_fst, Equiv.apply_symm_apply]
  · have := countOffsets_le_and_lt_iff_of_sort h hsort b p
    rw [← snd_snd_bucketTables nBuckets keys h] at this
    exact this

end CountingSort

end Bucketed

end Tensor
end NumLean
