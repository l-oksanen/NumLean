module

public import NumLean.Storage.Buffer
public import NumLean.Storage.BufferLemmas
public import NumLean.Storage.Internal.IndexArray.Raw
public import NumLean.Tensor.View

/-!
# Ragged tensors

`Ragged X nValues` is packed CSR data: the `values` of a vector tensor and a `Buffer UInt64` of
`offsets` that `OffsetsValid` checks at run time (`mk?`). Segment `i` is the run of values from
`start i` to `finish i`; `segment` reads it as a view of the values, and the segment lemmas (`start_le_finish`,
`segmentLength`, …) are stated next to the definitions. `Tensor.Bucketed.toRagged`
(`Tensor/Bucket.lean`) produces ragged tensors.
-/

@[expose] public section

namespace NumLean
namespace Tensor

/-- The runtime-checkable CSR conditions for a packed ragged tensor.

The offsets are a packed `Buffer UInt64`: this is the representation used by native
kernels, rather than a boxed `Array Nat`. A nonempty boundary array contains one more entry than
there are segments. -/
@[mk_iff]
structure OffsetsValid (nValues : Nat) (offsets : Buffer UInt64) : Prop where
  size_pos : 0 < offsets.size
  getNat!_zero : offsets.getNat! 0 = 0
  getNat!_le_getNat! : ∀ i : Fin (offsets.size - 1), offsets.getNat! i ≤ offsets.getNat! (i + 1)
  getNat!_le : ∀ i : Fin offsets.size, offsets.getNat! i ≤ nValues

/-- The decision procedure of the instance of the same name, as a `def` (see
`LookupMap.decideValid`). -/
def decideOffsetsValid (nValues : Nat) (offsets : Buffer UInt64) :
    Decidable (OffsetsValid nValues offsets) :=
  haveI := Nat.decideForallFin (offsets.size - 1) fun i =>
    offsets.getNat! i ≤ offsets.getNat! (i + 1)
  haveI := Nat.decideForallFin offsets.size fun i => offsets.getNat! i ≤ nValues
  decidable_of_iff' _ (offsetsValid_iff nValues offsets)

instance offsetsValidDecidable (nValues : Nat) (offsets : Buffer UInt64) :
    Decidable (OffsetsValid nValues offsets) :=
  decideOffsetsValid nValues offsets

/-- Runtime validator for native CSR boundaries. -/
def offsetsValid? (nValues : Nat) (offsets : Buffer UInt64) : Bool :=
  decide (OffsetsValid nValues offsets)

theorem offsetsValid?_eq_true (nValues : Nat) (offsets : Buffer UInt64) :
    offsetsValid? nValues offsets = true ↔ OffsetsValid nValues offsets := by
  simp [offsetsValid?]

/-- Packed CSR ragged data. `values` and `offsets` retain their native packed representations;
only segment metadata is computed when a segment view is requested. -/
structure Ragged (X : Type u) (nValues : Nat)
    {Ks : Type v} {K : Type w} {nX : Nat}
    [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX] where
  values : Tensor X (Fin nValues)
  offsets : Buffer UInt64
  valid : OffsetsValid nValues offsets

namespace Ragged

variable {X : Type u} {nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- Check native CSR offsets before constructing a ragged tensor. -/
def mk? (values : Tensor X (Fin nValues)) (offsets : Buffer UInt64) : Option (Ragged X nValues) :=
  if h : OffsetsValid nValues offsets then
    some { values, offsets, valid := h }
  else
    none

@[simp]
theorem mk?_eq_some (values : Tensor X (Fin nValues)) (offsets : Buffer UInt64)
    (h : OffsetsValid nValues offsets) :
    mk? values offsets = some { values, offsets, valid := h } := by
  simp only [mk?, dite_eq_left h]

@[simp]
theorem mk?_eq_none (values : Tensor X (Fin nValues)) (offsets : Buffer UInt64)
    (h : ¬ OffsetsValid nValues offsets) : mk? values offsets = none := by
  simp only [mk?, dite_eq_right h]

/-- The number of CSR segments, one fewer than the number of boundaries. -/
def segmentCount (xs : Ragged X nValues) : Nat := xs.offsets.size - 1

end Ragged

namespace Ragged

variable {X : Type u} {nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The first packed value index in a segment. -/
def start (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  xs.offsets.getNat! i.1

/-- The exclusive packed value index after a segment. -/
def finish (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  xs.offsets.getNat! (i.1 + 1)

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

/-- The number of packed values in a segment. -/
def segmentLength (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  xs.finish i - xs.start i

theorem start_add_segmentLength (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i + xs.segmentLength i = xs.finish i :=
  Nat.add_sub_of_le (xs.start_le_finish i)

/-- The segment interval fits entirely in the packed value payload. -/
theorem start_add_segmentLength_le (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i + xs.segmentLength i ≤ nValues :=
  (xs.start_add_segmentLength i).symm ▸ xs.finish_le_nValues i

/-- The payload index selected by a segment-relative index. -/
def segmentIndex (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.segmentLength i)) : Fin nValues :=
  ⟨xs.start i + j.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (xs.start_add_segmentLength_le i)⟩

/-- A zero-copy contiguous view of one CSR segment. -/
def segment (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    Tensor.View X (Fin (xs.segmentLength i)) (Fin nValues) where
  data := xs.values
  layout := Layout.contiguous1D (xs.start i) (xs.start_add_segmentLength_le i)

@[simp]
theorem segment_data (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    (xs.segment i).data = xs.values := rfl

/-- The layout of a segment is precisely its CSR half-open interval. -/
theorem segment_layout (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    (xs.segment i).layout =
      Layout.contiguous1D (xs.start i) (xs.start_add_segmentLength_le i) := rfl

/-- Evaluating a segment layout selects the corresponding packed payload index. -/
theorem segment_layout_apply (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.segmentLength i)) :
    (xs.segment i).layout h(j.1) = h((xs.segmentIndex i j).1) := by
  simp [segment, segmentIndex, FinHTupleMap.eval_contiguous1D]

end Ragged
end Tensor

namespace IndexArray

variable {n : Nat}

/-- `OffsetsValid` of a wrapped 64-bit buffer is NumLean's `Tensor.OffsetsValid` of the buffer. -/
theorem offsetsValid_ofBuffer64_iff (b : Buffer UInt64) (h : b.size = n) (nValues : Nat) :
    (ofBuffer64 b h).OffsetsValid nValues ↔ Tensor.OffsetsValid nValues b := by
  subst h
  have e (i : Nat) (hi : i < b.size) : b.getNat! i = (ofBuffer64 b rfl)[i] := getNat!_eq_getElem b rfl ⟨i, hi⟩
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

end IndexArray

end NumLean
