module

public import NumLean.Tensor.Indirect
public import NumLean.Tensor.BasicLemmas
public import NumLean.Tensor.ViewLemmas
public import NumLean.Tensor.LookupLemmas

/-!
# Lemmas of indirect access

The theorems about `Tensor/Indirect.lean`, in the namespace `NumLean.Tensor.Lemmas`:

* `getElem_gather`: entry `i` of `gather xs map` is `xs[map.get i]`;
* `offsetsValid_iff`, `offsetsValid?_eq_true`, and the segment lemmas of `Ragged` (`start_le_finish`,
  `finish_le_nValues`, `start_add_segmentLength`, `segment_data`, `segment_layout`,
  `segment_layout_apply`, …);
* `Bucketed.mk?_eq_some`, `mk?_eq_none`, `sourceMap_get`, `getElem_gather`, and
  `bucket?_eq_none_of_key_out_of_range`.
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

end Bucket

end NumLean.Tensor.Lemmas
