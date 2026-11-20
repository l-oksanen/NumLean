module

public import NumLean.Tensor.Indirect
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.ViewLemmas
public import NumLean.Tensor.LookupLemmas
public import NumLean.Scalar.Integers
public import NumLean.Storage.IndexArrayLemmas
public import NumLean.Storage.Internal.IndexArray.Raw
public import Mathlib.Data.Fin.Tuple.Sort

/-!
# Lemmas of indirect access

The theorems about `Tensor/Indirect.lean`, in the namespace `NumLean.Tensor.Lemmas`:

* `getElem_gather`: entry `i` of `gather xs map` is `xs[map.get i]`;
* `getElem_gatherAt`, `gatherAt?_eq_some`, `gatherAt?_eq_none` (the checked form), `IndexArray.Lemmas.getElem_gather`, `IndexArray.Lemmas.Bounded.gather`: the gathers through and of an
  index array; `getNat!_data_eq`: the entry of a `UInt64` tensor as a word of its data;
* `offsetsValid_iff`, `offsetsValid?_eq_true`, and the segment lemmas of `Ragged` (`start_le_finish`,
  `finish_le_nValues`, `start_add_segmentLength`, `segment_data`, `segment_layout`,
  `segment_layout_apply`, …);
* `Bucketed.mk?_eq_some`, `mk?_eq_none`, `sourceMap_get`, `getElem_gather`, and
  `bucket?_eq_none_of_key_out_of_range`;
* `IndexArray.Lemmas.offsetsValid_ofBuffer_iff`: `OffsetsValid` of a wrapped 64-bit buffer;
* `StableSortOf.eq_sort`, `StableSortOf.comp`; `getElem_countOffsets`, `offsetsValid_countOffsets`,
  `getElem_countOffsets_last`, `lt_countOffsets_iff`, `countOffsets_le_and_lt_iff`.
-/

@[expose] public section

open NumLean.Tensor.Lemmas

namespace NumLean.Tensor.Lemmas

/-! ## Gathering entries through a lookup map -/

section Gather

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

@[simp]
theorem getElem_gather {m n : Nat} (xs : Tensor X (Fin n)) (map : LookupMap m n) (i : Fin m) :
    (gather xs map)[i] = xs[map.get i] := by
  apply HasFlatRepr.ext (Ks := Ks)
  intro component hcomponent
  rw [getComp_getElem_eq_get, getComp_getElem_eq_get]
  have h := TensorType.getElem_copyGather (Ks := Ks) (width := nX) xs.flat map i
    ⟨component, hcomponent⟩
  have hk : (map.get i : Nat) * nX + component < ArrayType.size xs.data := by
    rw [xs.size_data]
    exact Nat.mul_add_lt_mul_of_lt_of_lt_right (map.get i).2 hcomponent
  rw [← get_data_eq_getElem_flat xs _ hk] at h
  exact (get_data_eq_getElem_flat _ _ _).trans h

end Gather

/-! ## Gathering through an index array -/

section GatherAt

/-- The entry `i` of a `UInt64` tensor is the word `i` of its data, read by `Buffer.getNat!` as `LookupMap`
and `Bucketed` read their tables. -/
theorem getNat!_data_eq {n : Nat} (t : Tensor UInt64 (Fin n)) (i : Fin n) :
    t.data.getNat! i = t[i].toNat := by
  rw [getElem_eq_get]
  simp only [Tensor.get, HasFlatRepr.get]
  have : i.1 < t.data.size := by have := t.size_data; simp [ArrayType.size] at this; omega
  rw [Buffer.Lemmas.getNat!_eq, Buffer.Lemmas.get!_eq_getD, Buffer.Lemmas.getD_of_lt _ _ this]
  congr 1
  simp [ArrayType.get, Tensor.offset]
  rfl

variable {X : Type} {Ks : Type} {K : Type} {nX n m : Nat} [HasDefaultFlatRepr X Ks] [ArrayType Ks K]
  [HasFlatRepr X Ks nX]

@[simp] theorem getElem_gatherAt [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : idx.Bounded n) (k : Fin m) :
    (xs.gatherAt idx h)[k] = xs[(⟨idx[k], h k⟩ : Fin n)] := by
  unfold gatherAt
  exact Internal.getElem_gatherAt xs idx h k

/-- `gatherAt?` is `some (gatherAt xs idx h)` when the entries of `idx` are below `n`. -/
theorem gatherAt?_eq_some [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : idx.Bounded n) : xs.gatherAt? idx = some (xs.gatherAt idx h) := by
  simp [gatherAt?, h]

/-- `gatherAt?` is `none` when some entry of `idx` is not below `n`. -/
theorem gatherAt?_eq_none [HasDefaultFlatRepr K Ks] [TensorType Ks] (xs : Tensor X (Fin n))
    (idx : IndexArray m) (h : ¬ idx.Bounded n) : xs.gatherAt? idx = none := by
  simp [gatherAt?, h]

/-- Entry `i` of `gather` is the entry of `x` at the position that `map` holds at `i`. -/
@[simp] theorem _root_.NumLean.IndexArray.Lemmas.getElem_gather (x : IndexArray n) (map : Tensor.LookupMap m n)
    (i : Fin m) : (x.gather map)[i] = x[map.get i] := by
  unfold IndexArray.gather
  exact IndexArray.Internal.getElem_gather x map i

/-- A bound of `x` is a bound of its gather. -/
theorem _root_.NumLean.IndexArray.Lemmas.Bounded.gather {b : Nat} {x : IndexArray n} (h : x.Bounded b)
    (map : Tensor.LookupMap m n) : (x.gather map).Bounded b := fun i => by
  rw [IndexArray.Lemmas.getElem_gather]
  exact h _

end GatherAt

/-! ## Ragged tensors -/

section Ragged

theorem offsetsValid?_eq_true (nValues : Nat) (offsets : Buffer UInt64) :
    offsetsValid? nValues offsets = true ↔ OffsetsValid nValues offsets := by
  simp [offsetsValid?]

namespace Ragged

open NumLean.Tensor.Ragged

variable {X : Type u} {nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

@[simp]
theorem mk?_eq_some (values : Tensor X (Fin nValues)) (offsets : Buffer UInt64)
    (h : OffsetsValid nValues offsets) :
    mk? values offsets = some { values, offsets, valid := h } := by
  simp only [mk?, dite_eq_left h]

@[simp]
theorem mk?_eq_none (values : Tensor X (Fin nValues)) (offsets : Buffer UInt64)
    (h : ¬ OffsetsValid nValues offsets) : mk? values offsets = none := by
  simp only [mk?, dite_eq_right h]

end Ragged

namespace Ragged

open NumLean.Tensor.Ragged

variable {X : Type u} {nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

@[simp]
theorem start_eq_offset (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i = xs.offsets.getNat! i.1 := rfl

@[simp]
theorem finish_eq_offset (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.finish i = xs.offsets.getNat! (i.1 + 1) := rfl

theorem offsets_nonempty (xs : Ragged X nValues) : 0 < xs.offsets.size :=
  xs.valid.size_pos

theorem offset_zero (xs : Ragged X nValues) : xs.offsets.getNat! 0 = 0 :=
  xs.valid.getNat!_zero

theorem start_le_finish (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i ≤ xs.finish i :=
  xs.valid.getNat!_le_getNat! i

theorem finish_le_nValues (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.finish i ≤ nValues :=
  xs.valid.getNat!_le ⟨i.1 + 1, by have := i.2; change i.1 < xs.offsets.size - 1 at this; omega⟩

theorem start_add_segmentLength (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i + xs.segmentLength i = xs.finish i :=
  Nat.add_sub_of_le (start_le_finish xs i)

@[simp]
theorem segment_data (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    (xs.segment i).data = xs.values := rfl

/-- The layout of a segment is precisely its CSR half-open interval. -/
theorem segment_layout (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    (xs.segment i).layout =
      Layout.contiguous1D (xs.start i) (start_add_segmentLength_le xs i) := rfl

/-- Evaluating a segment layout selects the corresponding packed payload index. -/
theorem segment_layout_apply (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.segmentLength i)) :
    (xs.segment i).layout h(j.1) = h((xs.segmentIndex i j).1) := by
  simp [Ragged.segment, Ragged.segmentIndex, FinHTupleMap.Lemmas.eval_contiguous1D]

end Ragged

end Ragged

/-! ## Stable bucketing of packed keys -/

section Bucket

namespace Bucketed

open NumLean.Tensor.Bucketed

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

@[simp]
theorem sourceMap_get (bucketed : Bucketed nBuckets n) (i : Fin n) :
    (bucketed.sourceMap.get i).1 = sourceAt bucketed.permutation i := rfl

variable {X : Type} {Ks : Type} {K : Type} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]
  [HasDefaultFlatRepr K Ks] [TensorType Ks]

/-- Reading a gathered bucket position reads its packed permutation source. -/
theorem getElem_gather (bucketed : Bucketed nBuckets n) (xs : Tensor X (Fin n)) (i : Fin n) :
    (bucketed.gather xs)[i] = xs[bucketed.sourceMap.get i] :=
  Tensor.Lemmas.getElem_gather xs bucketed.sourceMap i

end Bucketed

/-- A source key outside the requested bucket range makes `bucket?` reject the input. -/
theorem bucket?_eq_none_of_key_out_of_range (nBuckets : Nat) (keys : Buffer UInt64)
    (i : Fin keys.size) (h : nBuckets ≤ keys.getNat! i) :
    bucket? nBuckets keys = none := by
  unfold bucket?
  split
  · next hRange =>
    exact False.elim ((Nat.not_lt_of_ge h) (hRange i))
  · rfl

/-- `OffsetsValid` of a wrapped 64-bit buffer is `Tensor.OffsetsValid` of the buffer. -/
theorem _root_.NumLean.IndexArray.Lemmas.offsetsValid_ofBuffer_iff {n : Nat} (b : Buffer UInt64) (h : b.size = n)
    (nValues : Nat) :
    (IndexArray.ofBuffer b h).OffsetsValid nValues ↔ Tensor.OffsetsValid nValues b := by
  subst h
  have e (i : Nat) (hi : i < b.size) : b.getNat! i = (IndexArray.ofBuffer b rfl)[i] :=
    IndexArray.Lemmas.getNat!_eq_getElem b rfl ⟨i, hi⟩
  constructor
  · intro v
    refine ⟨v.size_pos, ?_, fun i => ?_, fun i => ?_⟩
    · rw [e 0 v.size_pos]; exact v.getElem_zero
    · rw [e i (by omega), e (i + 1) (by omega)]
      exact v.getElem_le_getElem_succ i (by omega)
    · rw [e i i.2]; exact v.getElem_le i
  · intro v
    refine ⟨v.size_pos, ?_, fun i hi => ?_, fun i => ?_⟩
    · have := v.getNat!_zero
      rwa [e 0 v.size_pos] at this
    · have := v.getNat!_le_getNat! ⟨i, by omega⟩
      rwa [e i (by omega), e (i + 1) (by omega)] at this
    · have := v.getNat!_le i
      rwa [e i i.2] at this

/-! ### The specification of a sort permutation -/

namespace StableSortOf

variable {n : Nat} {key key' : Fin n → Nat} {σ : Fin n → Fin n}

theorem surjective (h : StableSortOf key σ) : Function.Surjective σ :=
  Finite.injective_iff_surjective.1 h.injective

theorem bijective (h : StableSortOf key σ) : Function.Bijective σ :=
  ⟨h.injective, surjective h⟩

theorem congr (h : StableSortOf key σ) (hk : ∀ i, key i = key' i) : StableSortOf key' σ where
  injective := h.injective
  monotone p q hpq := by simpa [← hk] using h.monotone p q hpq
  stable p q hpq he := h.stable p q hpq (by simpa [hk] using he)

/-- A stable sort permutation is Mathlib's `Tuple.sort`. -/
theorem eq_sort (h : StableSortOf key σ) (p : Fin n) : σ p = Tuple.sort key p := by
  have h' := (Tuple.eq_sort_iff (f := key) (σ := Equiv.ofBijective σ (bijective h))).2
    ⟨fun p q hpq => h.monotone p q hpq, fun p q hpq he => by
      rcases hpq.eq_or_lt with rfl | hlt
      · exact le_rfl
      · exact (h.stable p q hlt he).le⟩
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

/-! ### The counting step on an index array -/

section CountOffsets

variable {n : Nat}

variable (nBuckets : Nat) (keys : IndexArray n) (h : keys.Bounded nBuckets)

/-- Entry `s` of `countOffsets` is the number of positions with a key below `s`. -/
theorem getElem_countOffsets (s : Fin (nBuckets + 1)) :
    (countOffsets nBuckets keys h)[s] = (Finset.univ.filter fun k : Fin n => keys[k] < s.1).card := by
  unfold countOffsets
  exact Internal.getElem_countOffsets nBuckets keys h s

/-- The counts are valid offsets into `n` values: `0` first, non-decreasing, at most `n`. -/
theorem offsetsValid_countOffsets : (countOffsets nBuckets keys h).OffsetsValid n := by
  unfold countOffsets
  exact Internal.offsetsValid_countOffsets nBuckets keys h

/-- Every key is below `nBuckets`, so the last count is `n`. -/
theorem getElem_countOffsets_last : (countOffsets nBuckets keys h)[nBuckets] = n := by
  unfold countOffsets
  exact Internal.getElem_countOffsets_last nBuckets keys h

variable {nBuckets keys}

/-- For non-decreasing keys the positions with a key below `s` are the first `countOffsets[s]`. -/
theorem lt_countOffsets_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin (nBuckets + 1))
    (k : Fin n) : k.1 < (countOffsets nBuckets keys h)[s] ↔ keys[k] < s.1 := by
  unfold countOffsets
  exact Internal.lt_countOffsets_iff h hm s k

/-- For non-decreasing keys the bucket `s` is the positions with the key `s`. -/
theorem countOffsets_le_and_lt_iff (hm : Monotone fun k : Fin n => keys[k]) (s : Fin nBuckets)
    (k : Fin n) :
    (countOffsets nBuckets keys h)[s.castSucc] ≤ k.1 ∧ k.1 < (countOffsets nBuckets keys h)[s.succ] ↔
      keys[k] = s.1 := by
  unfold countOffsets
  exact Internal.countOffsets_le_and_lt_iff h hm s k

end CountOffsets

end Bucket

end NumLean.Tensor.Lemmas
