module

public import NumLean.Data.Buffer.Basic
public import NumLean.Data.Tensor.View

@[expose] public section

namespace NumLean
namespace Tensor

/-- The runtime-checkable CSR conditions for a packed ragged tensor.

The offsets are a packed `Buffer UInt64`: this is the representation used by native
kernels, rather than a boxed `Array Nat`. A nonempty boundary array contains one more entry than
there are segments. -/
def OffsetsValid (nValues : Nat) (offsets : Buffer UInt64) : Prop :=
  0 < offsets.size ∧
  offsets.get! 0 = 0 ∧
  (∀ i : Fin (offsets.size - 1),
    (offsets.get! i.1).toNat ≤ (offsets.get! (i.1 + 1)).toNat) ∧
  (∀ i : Fin offsets.size, (offsets.get! i.1).toNat ≤ nValues)

/-- The compiler does not specialise the body of an `instance` declaration, which would leave the
`Buffer.get!` of the checker generic (a boxed `UInt64` and a call per element), so the decision
procedure is a `def` and the instance only names it. -/
def decideOffsetsValid (nValues : Nat) (offsets : Buffer UInt64) :
    Decidable (OffsetsValid nValues offsets) := by
  unfold OffsetsValid
  infer_instance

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

/-- Boundary `i` as a `Nat`. A function of its own, not inlined: inside the definitions of `Ragged`,
which are generic in the element type and its instances, the compiler does not specialise
`Buffer.get!`, and the read would be a generic call that boxes the `UInt64`. -/
@[noinline] def offsetNat (offsets : Buffer UInt64) (i : Nat) : Nat := (offsets.get! i).toNat

@[simp] theorem offsetNat_eq (offsets : Buffer UInt64) (i : Nat) :
    offsetNat offsets i = (offsets.get! i).toNat := rfl

namespace Ragged

variable {X : Type u} {nValues : Nat} {Ks : Type v} {K : Type w} {nX : Nat}
  [HasDefaultFlatRepr X Ks] [ArrayType Ks K] [HasFlatRepr X Ks nX]

/-- The first packed value index in a segment. -/
def start (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  offsetNat xs.offsets i.1

/-- The exclusive packed value index after a segment. -/
def finish (xs : Ragged X nValues) (i : Fin xs.segmentCount) : Nat :=
  offsetNat xs.offsets (i.1 + 1)

@[simp]
theorem start_eq_offset (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i = (xs.offsets.get! i.1).toNat := rfl

@[simp]
theorem finish_eq_offset (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.finish i = (xs.offsets.get! (i.1 + 1)).toNat := rfl

theorem offsets_nonempty (xs : Ragged X nValues) : 0 < xs.offsets.size :=
  xs.valid.1

theorem offset_zero (xs : Ragged X nValues) : xs.offsets.get! 0 = 0 :=
  xs.valid.2.1

theorem start_le_end (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i ≤ xs.finish i := by
  exact xs.valid.2.2.1 i

theorem end_le_values (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.finish i ≤ nValues := by
  have hi : i.1 + 1 < xs.offsets.size := by
    have hi' := i.2
    change i.1 < xs.offsets.size - 1 at hi'
    omega
  exact xs.valid.2.2.2 ⟨i.1 + 1, hi⟩

/-- The segment interval fits entirely in the packed value payload. -/
theorem start_add_length_le_values (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    xs.start i + (xs.finish i - xs.start i) ≤ nValues := by
  rw [Nat.add_sub_of_le (xs.start_le_end i)]
  exact xs.end_le_values i

/-- The payload index selected by a segment-relative index. -/
def segmentIndex (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.finish i - xs.start i)) : Fin nValues :=
  ⟨xs.start i + j.1,
    Nat.lt_of_lt_of_le (Nat.add_lt_add_left j.2 _) (xs.start_add_length_le_values i)⟩

theorem segmentIndex_in_range (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.finish i - xs.start i)) :
    xs.start i ≤ (xs.segmentIndex i j).1 ∧ (xs.segmentIndex i j).1 < xs.finish i := by
  constructor
  · simp [segmentIndex]
  · change xs.start i + j.1 < xs.finish i
    calc
      xs.start i + j.1 < xs.start i + (xs.finish i - xs.start i) :=
        Nat.add_lt_add_left j.2 _
      _ = xs.finish i := Nat.add_sub_of_le (xs.start_le_end i)

/-- A zero-copy contiguous view of one CSR segment. -/
def segment (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    Tensor.View X (Fin (xs.finish i - xs.start i)) (Fin nValues) where
  data := xs.values
  layout := Layout.contiguous1D (xs.start i) (xs.start_add_length_le_values i)

@[simp]
theorem segment_data (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    (xs.segment i).data = xs.values := rfl

/-- The layout of a segment is precisely its CSR half-open interval. -/
theorem segment_layout (xs : Ragged X nValues) (i : Fin xs.segmentCount) :
    (xs.segment i).layout =
      Layout.contiguous1D (xs.start i) (xs.start_add_length_le_values i) := rfl

/-- Evaluating a segment layout selects the corresponding packed payload index. -/
theorem segment_layout_apply (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.finish i - xs.start i)) :
    (xs.segment i).layout h(j.1) = h((xs.segmentIndex i j).1) := by
  simp [segment, segmentIndex, FinHTupleMap.eval_contiguous1D]

/-- Reading through a segment-relative index reads the original packed tensor. -/
theorem segment_access (xs : Ragged X nValues) (i : Fin xs.segmentCount)
    (j : Fin (xs.finish i - xs.start i)) :
    (xs.segment i).data[xs.segmentIndex i j] = xs.values[xs.segmentIndex i j] := by
  rfl

end Ragged
end Tensor
end NumLean
